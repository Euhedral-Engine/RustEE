//! A frame still queued in a clone when the shard closes it is dropped: never executed, never finished, and not kept
//! by anything, though something else still holds the clone. The clone's worker never starts, so a frame pushed to it
//! stays queued and the test, not the scheduler, decides when the shard closes it.

use super::*;
use crate::config::FragmentConfig;
use crate::control_plane::testing::{PATIENCE, SINGLE_CORE, pinned_turn, wait_until};
use crate::flow_control::UpstreamRegistry;
use crate::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_hardware_utils::topology::Topology;
use std::sync::Mutex;
use std::time::Duration;

/// A real fragment that is never started, and that the test keeps alive after the shard is done with it.
struct Held {
    inner: Arc<dyn CloneableObject>,
    closed: Arc<AtomicBool>,
    kept: Arc<Mutex<Vec<Arc<dyn CloneableObject>>>>,
    template: bool,
}

impl CloneableObject for Held {
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        let clone: Arc<dyn CloneableObject> = Arc::new(Self {
            inner: FragmentConfig::default().clone_object(config),
            closed: self.closed.clone(),
            kept: self.kept.clone(),
            template: false,
        });
        self.kept.lock().unwrap().push(clone.clone());
        clone
    }

    fn input_edge(self: Arc<Self>, edge: Arc<LatticeEdge>) {
        self.inner.clone().input_edge(edge);
    }

    fn is_drained(&self) -> bool {
        self.inner.is_drained()
    }

    fn set_drain_mode(&self, drain: bool) {
        self.inner.set_drain_mode(drain);
    }

    fn reset(&self, deadline: Instant) -> u64 {
        self.inner.reset(deadline)
    }

    fn core(&self) -> Option<usize> {
        self.inner.core()
    }

    fn liveness_registry(&self) -> Option<Arc<crate::config::CloneLivenessRegistry>> {
        self.inner.liveness_registry()
    }

    fn close(&self) {
        self.inner.close();
        if !self.template {
            self.closed.store(true, Ordering::Release);
        }
    }
}

fn topology(version: u64, cores: &[(usize, usize)]) -> EffectiveSocketTopology {
    let span = cores.iter().map(|&(core, _)| core + 1).max().unwrap_or(0);
    let mut effective_core_to_cpu = vec![None; span];
    for &(core, cpu) in cores {
        effective_core_to_cpu[core] = Some(CpuSet::range(cpu, cpu + 1));
    }
    EffectiveSocketTopology {
        version,
        socket_id: 0,
        effective_cores: cores.iter().map(|&(core, _)| core).collect(),
        effective_cpus: cores.iter().map(|&(_, cpu)| cpu).collect(),
        effective_core_to_cpu,
    }
}

/// Counts what happens to it.
#[derive(Default)]
struct Events {
    executed: AtomicUsize,
    finished: AtomicUsize,
    dropped: AtomicUsize,
}

struct Probe {
    events: Arc<Events>,
}

impl Frame for Probe {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.events.executed.fetch_add(1, Ordering::AcqRel);
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.events.finished.fetch_add(1, Ordering::AcqRel);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.events.finished.fetch_add(1, Ordering::AcqRel);
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        self.events.dropped.fetch_add(1, Ordering::AcqRel);
    }
}

mod tests {
    use super::*;

    /// A started shard with a clone on the host's single core.
    struct Fixture {
        shard: Arc<ControlPlaneShard>,
        closed: Arc<AtomicBool>,
        core: usize,
        cpu: usize,
        events: Arc<Events>,
        _kept: Arc<Mutex<Vec<Arc<dyn CloneableObject>>>>,
        _directory: Arc<CacheDirectory>,
    }

    impl Fixture {
        fn start(timeout: Duration) -> Option<Self> {
            let (core, cpu) = (*SINGLE_CORE)?;
            let registry = UpstreamRegistry::new();
            let directory = CacheDirectory::new(registry.clone(), Topology::system().clone());
            let closed = Arc::new(AtomicBool::new(false));
            let kept = Arc::default();
            let template = Arc::new(Held {
                inner: Arc::new(FragmentConfig::default()),
                closed: closed.clone(),
                kept: Arc::clone(&kept),
                template: true,
            });
            let shard = ControlPlaneShard::new(&directory, 0, "shard", template, timeout, core + 1);
            let upstream = LatticeEdge::new(&registry, Default::default());
            shard.start(None, &topology(1, &[(core, cpu)]), upstream);
            wait_until("the priming", || !shard.is_rebalancing());
            Some(Self {
                shard,
                closed,
                core,
                cpu,
                events: Arc::default(),
                _kept: kept,
                _directory: directory,
            })
        }

        fn queue(&self, handle: &Arc<dyn LatticeNode>) {
            let mut frame = FrameBox::new(
                FrameHeader::new(1),
                Probe {
                    events: self.events.clone(),
                },
            );
            frame.header_mut().set_routing_hash(0);
            handle.push(frame);
        }

        /// The frame was dropped once and nothing else happened to it, though the test still holds
        /// every clone.
        fn assert_dropped(&self) {
            wait_until("the clone to close", || self.closed.load(Ordering::Acquire));
            wait_until("the queued frame to be dropped", || {
                self.events.dropped.load(Ordering::Acquire) >= 1
            });
            self.shard.close();
            assert_eq!(
                self.events.dropped.load(Ordering::Acquire),
                1,
                "dropped once"
            );
            assert_eq!(
                self.events.executed.load(Ordering::Acquire),
                0,
                "never executed"
            );
            assert_eq!(
                self.events.finished.load(Ordering::Acquire),
                0,
                "never finished"
            );
        }
    }

    #[test]
    fn a_frame_routed_through_the_old_generation_to_a_removed_core_is_dropped() {
        let _turn = pinned_turn();
        let Some(fixture) = Fixture::start(PATIENCE) else {
            return;
        };
        let Fixture {
            shard,
            closed,
            core,
            ..
        } = &fixture;

        // A reader inside the distributor's `with_view` holds the generation that routes to the core.
        let distributor = shard.state.lock().distributor.clone().unwrap();
        let held = distributor.hold_routing();

        shard.update(None, &topology(2, &[]));
        wait_until("the drain", || !shard.is_rebalancing());
        assert!(!closed.load(Ordering::Acquire));

        // The reader routes through the generation it holds, after the drain was checked.
        let handle = held
            .downstream(*core)
            .expect("the held generation routes to the core")
            .clone();
        fixture.queue(&handle);
        drop(handle);
        drop(held);
        fixture.assert_dropped();
    }

    #[test]
    fn a_frame_left_in_a_kept_core_that_misses_the_drain_deadline_is_dropped() {
        let _turn = pinned_turn();
        let Some(fixture) = Fixture::start(Duration::from_millis(100)) else {
            return;
        };
        let Fixture {
            shard, core, cpu, ..
        } = &fixture;

        let handle: Arc<dyn LatticeNode> = shard.state.lock().core_handles[*core].clone().unwrap();
        fixture.queue(&handle);

        // The queued frame keeps the clone from draining: at the deadline the core is restarted and the old
        // clone is closed with the frame still in it.
        shard.update(None, &topology(2, &[(*core, *cpu)]));
        fixture.assert_dropped();
    }
}
