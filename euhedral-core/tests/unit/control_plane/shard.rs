//! A frame still queued in a clone when the shard closes it is dropped: never executed, never finished, and not kept
//! by anything, though something else still holds the clone. A worker held at a gate, or one that never starts,
//! leaves the frame queued, so the test, not the scheduler, decides when the shard closes the clone.

use super::*;
use crate::config::FragmentConfig;
use crate::control_plane::testing::{PATIENCE, SINGLE_CORE, pinned_turn, wait_until};
use crate::flow_control::UpstreamRegistry;
use crate::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use crate::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_hardware_utils::topology::Topology;
use std::sync::{Condvar, Mutex};
use std::time::Duration;

/// Records the ids that reach it and holds the pusher of `A` until opened, for at most [`PATIENCE`].
#[derive(Default)]
struct Gate {
    open: Mutex<bool>,
    opened: Condvar,
    holding: AtomicBool,
    /// Set when the hold outlasted [`PATIENCE`] and the pusher was released without the gate opening.
    timed_out: AtomicBool,
    /// How many frames other than `A` reached the gate.
    others: AtomicUsize,
}

impl Gate {
    fn open(&self) {
        *self.open.lock().unwrap() = true;
        self.opened.notify_all();
    }
}

impl LatticeTerminal for Gate {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Gate {
    fn push(&self, frame: FrameBox) {
        if frame.header().id_hash() == A {
            let deadline = Instant::now() + PATIENCE;
            let mut open = self.open.lock().unwrap();
            self.holding.store(true, Ordering::Release);
            while !*open {
                let Some(left) = deadline.checked_duration_since(Instant::now()) else {
                    self.timed_out.store(true, Ordering::Release);
                    break;
                };
                open = self.opened.wait_timeout(open, left).unwrap().0;
            }
        } else {
            self.others.fetch_add(1, Ordering::AcqRel);
        }
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// What the clones of a test share.
#[derive(Default)]
struct Shared {
    gate: Arc<Gate>,
    closed: AtomicBool,
    /// Runs once, when a clone first reports itself drained.
    on_drained: Mutex<Option<Box<dyn FnOnce() + Send>>>,
    /// Every clone made, so that nothing frees a clone's queues but the shard's own close.
    kept: Mutex<Vec<Arc<dyn CloneableObject>>>,
    /// How many clears ran while a worker of some clone was still running.
    cleared_with_running_workers: AtomicUsize,
}

impl Shared {
    fn a_worker_runs(&self) -> bool {
        self.kept.lock().unwrap().iter().any(|clone| {
            clone
                .liveness_registry()
                .is_some_and(|registry| registry.workers().iter().any(|worker| worker.running))
        })
    }
}

/// A real fragment whose clones report to `shared`. Its worker runs only if `workers` is set; a clone's
/// close opens the gate that holds the worker.
struct Held {
    inner: Arc<dyn CloneableObject>,
    shared: Arc<Shared>,
    workers: bool,
    template: bool,
}

impl CloneableObject for Held {
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        let inner = FragmentConfig::default().clone_object(config);
        inner
            .output()
            .expect("a fragment has an output")
            .add_downstream(self.shared.gate.clone());
        let clone: Arc<dyn CloneableObject> = Arc::new(Self {
            inner,
            shared: self.shared.clone(),
            workers: self.workers,
            template: false,
        });
        self.shared.kept.lock().unwrap().push(clone.clone());
        clone
    }

    fn start(&self) {
        if self.workers {
            self.inner.start();
        }
    }

    fn is_started(&self) -> bool {
        !self.workers || self.inner.is_started()
    }

    fn ready(&self) -> bool {
        !self.workers || self.inner.ready()
    }

    fn input_edge(self: Arc<Self>, edge: Arc<LatticeEdge>) {
        self.inner.clone().input_edge(edge);
    }

    fn is_drained(&self) -> bool {
        let drained = self.inner.is_drained();
        if drained && let Some(hook) = self.shared.on_drained.lock().unwrap().take() {
            hook();
        }
        drained
    }

    fn set_drain_mode(&self, drain: bool) {
        self.inner.set_drain_mode(drain);
    }

    fn reset(&self, deadline: Instant) -> u64 {
        if !self.template && self.shared.a_worker_runs() {
            self.shared
                .cleared_with_running_workers
                .fetch_add(1, Ordering::AcqRel);
        }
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
            self.shared.closed.store(true, Ordering::Release);
            self.shared.gate.open();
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

const A: u64 = 1;
const B: u64 = 2;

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
        shared: Arc<Shared>,
        core: usize,
        cpu: usize,
        events: Arc<Events>,
        _directory: Arc<CacheDirectory>,
    }

    impl Fixture {
        fn start(timeout: Duration, workers: bool) -> Option<Self> {
            let (core, cpu) = (*SINGLE_CORE)?;
            let registry = UpstreamRegistry::new();
            let directory = CacheDirectory::new(registry.clone(), Topology::system().clone());
            let shared = Arc::<Shared>::default();
            let template = Arc::new(Held {
                inner: Arc::new(FragmentConfig::default()),
                shared: shared.clone(),
                workers,
                template: true,
            });
            let shard = ControlPlaneShard::new(&directory, 0, "shard", template, timeout, core + 1);
            let upstream = LatticeEdge::new(&registry, Default::default());
            shard.start(None, &topology(1, &[(core, cpu)]), upstream);
            wait_until("the priming", || !shard.is_rebalancing());
            Some(Self {
                shard,
                shared,
                core,
                cpu,
                events: Arc::default(),
                _directory: directory,
            })
        }

        fn closed(&self) -> bool {
            self.shared.closed.load(Ordering::Acquire)
        }

        fn queue_b(&self, handle: &Arc<dyn LatticeNode>) {
            let mut frame = FrameBox::new(
                FrameHeader::new(B),
                Probe {
                    events: self.events.clone(),
                },
            );
            frame.header_mut().set_routing_hash(0);
            handle.push(frame);
        }

        /// Pushes `A`, which stops the worker at the gate, then queues `B` behind it.
        fn hold_the_worker_and_queue_b(&self, handle: &Arc<dyn LatticeNode>) {
            let mut held = FrameBox::new(
                FrameHeader::new(A),
                Probe {
                    events: Arc::default(),
                },
            );
            held.header_mut().set_routing_hash(u64::MAX);
            handle.push(held);
            wait_until("the worker to hold A", || {
                self.shared.gate.holding.load(Ordering::Acquire)
            });
            self.queue_b(handle);
        }

        /// Fails if the gate gave up waiting: then nothing opened it, so the pusher of `A` was released by the timeout.
        fn assert_gate_opened(&self) {
            assert!(
                !self.shared.gate.timed_out.load(Ordering::Acquire),
                "the gate was never opened: the clone never closed, so the worker held at A gave up after {PATIENCE:?}"
            );
        }

        /// `B` was dropped once and nothing else happened to it, though the test still holds every clone.
        fn assert_b_dropped(&self) {
            wait_until("the clone to close", || self.closed());
            wait_until("the queued frame to be dropped", || {
                self.events.dropped.load(Ordering::Acquire) >= 1
                    || self.shared.gate.timed_out.load(Ordering::Acquire)
            });
            self.assert_gate_opened();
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
        let Some(fixture) = Fixture::start(PATIENCE, true) else {
            return;
        };
        let Fixture { shard, core, .. } = &fixture;

        // A reader inside the distributor's `with_view` holds the generation that routes to the core.
        let distributor = shard.state.lock().distributor.clone().unwrap();
        let held = distributor.hold_routing();

        shard.update(None, &topology(2, &[]));
        wait_until("the drain", || !shard.is_rebalancing());
        assert!(!fixture.closed());

        // The reader routes through the generation it holds, after the drain was checked.
        let handle = held
            .downstream(*core)
            .expect("the held generation routes to the core")
            .clone();
        fixture.hold_the_worker_and_queue_b(&handle);
        drop(handle);
        drop(held);
        fixture.assert_b_dropped();
    }

    #[test]
    fn a_clone_whose_worker_is_still_running_when_it_closes_drops_its_queued_frames() {
        let _turn = pinned_turn();
        let Some(fixture) = Fixture::start(PATIENCE, true) else {
            return;
        };
        let Fixture { shard, core, .. } = &fixture;

        let clone = shard.state.lock().clones[*core].clone().unwrap();
        let handle: Arc<dyn LatticeNode> = shard.state.lock().core_handles[*core].clone().unwrap();
        fixture.hold_the_worker_and_queue_b(&handle);

        // The drain wait is long over when the clone is closed, and the worker is still in `A`: the close
        // lets it go, and the frames are dropped once it has stopped.
        close_clone("shard", &clone, Instant::now() + PATIENCE);
        assert!(fixture.closed());
        fixture.assert_gate_opened();
        assert_eq!(
            fixture.events.dropped.load(Ordering::Acquire),
            1,
            "dropped once"
        );
        assert_eq!(
            fixture.events.executed.load(Ordering::Acquire),
            0,
            "never executed"
        );
        assert_eq!(
            fixture.events.finished.load(Ordering::Acquire),
            0,
            "never finished"
        );
    }

    #[test]
    fn a_kept_core_that_read_drained_stays_in_service_with_a_frame_queued_after_the_read() {
        let _turn = pinned_turn();
        let Some(fixture) = Fixture::start(PATIENCE, false) else {
            return;
        };
        let Fixture {
            shard, core, cpu, ..
        } = &fixture;

        let handle: Arc<dyn LatticeNode> = shard.state.lock().core_handles[*core].clone().unwrap();
        let (probe, queued) = (fixture.events.clone(), handle.clone());
        *fixture.shared.on_drained.lock().unwrap() = Some(Box::new(move || {
            let mut frame = FrameBox::new(FrameHeader::new(B), Probe { events: probe });
            frame.header_mut().set_routing_hash(0);
            queued.push(frame);
        }));

        shard.update(None, &topology(2, &[(*core, *cpu)]));
        wait_until("the drain", || !shard.is_rebalancing());
        assert!(!fixture.closed(), "the clone that read drained was closed");
        assert_eq!(
            fixture.events.dropped.load(Ordering::Acquire),
            0,
            "the frame was dropped"
        );

        // Closing the shard later is what drops the frame.
        shard.close();
        fixture.assert_b_dropped();
    }

    #[test]
    fn the_shard_clears_no_clone_while_a_worker_of_another_runs() {
        let _turn = pinned_turn();
        let allowed = euhedral_hardware_utils::affinity::base_mask();
        let cores: Vec<(usize, usize)> = Topology::system()
            .core_infos()
            .iter()
            .rev()
            .filter_map(|core| {
                Some((
                    core.core,
                    core.cpus.iter().find(|&cpu| allowed.contains(cpu))?,
                ))
            })
            .take(2)
            .collect();
        let [first, second] = cores[..] else {
            return;
        };
        let registry = UpstreamRegistry::new();
        let directory = CacheDirectory::new(registry.clone(), Topology::system().clone());
        let shared = Arc::<Shared>::default();
        let template = Arc::new(Held {
            inner: Arc::new(FragmentConfig::default()),
            shared: shared.clone(),
            workers: true,
            template: true,
        });
        let span = first.0.max(second.0) + 1;
        let shard = ControlPlaneShard::new(&directory, 0, "shard", template, PATIENCE, span);
        let upstream = LatticeEdge::new(&registry, Default::default());
        shard.start(None, &topology(1, &[first, second]), upstream);
        wait_until("the priming", || !shard.is_rebalancing());
        wait_until("both workers to run", || {
            shared.kept.lock().unwrap().iter().all(|clone| {
                clone
                    .liveness_registry()
                    .is_some_and(|registry| registry.workers().iter().any(|worker| worker.running))
            })
        });

        shard.close();
        assert_eq!(
            shared.cleared_with_running_workers.load(Ordering::Acquire),
            0,
            "a clone was cleared while a worker was still running"
        );
    }
}
