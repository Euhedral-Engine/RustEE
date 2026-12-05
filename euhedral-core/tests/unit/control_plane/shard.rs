//! A frame a reader routes to a removed core through a routing generation it still holds is run or finished, never
//! left queued in the closed clone. The reader is a hold on the old generation; the worker is held at a gate so the
//! test, not the scheduler, decides when it takes a frame.

use super::*;
use crate::config::FragmentConfig;
use crate::control_plane::testing::{PATIENCE, SINGLE_CORE, pinned_turn, wait_until};
use crate::flow_control::UpstreamRegistry;
use crate::flow_control::testing::{Fate, Fates, Tracked};
use crate::frames::{Failure, FrameBox};
use crate::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_hardware_utils::topology::Topology;
use std::sync::Condvar;
use std::sync::Mutex;

const A: u64 = 1;
const B: u64 = 2;

/// Records the ids that reach it and holds the pusher of `A` until opened.
#[derive(Default)]
struct Gate {
    open: Mutex<bool>,
    opened: Condvar,
    holding: AtomicBool,
    received: Mutex<Vec<u64>>,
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
        let id = frame.header().id_hash();
        if id == A {
            let mut open = self.open.lock().unwrap();
            self.holding.store(true, Ordering::Release);
            while !*open {
                open = self.opened.wait(open).unwrap();
            }
        }
        self.received.lock().unwrap().push(id);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// What lets the held worker go: a poll of the drain, once armed, or the close.
struct Release {
    gate: Arc<Gate>,
    armed: AtomicBool,
    closed: AtomicBool,
}

/// A real fragment whose clones report to `release`.
struct Held {
    inner: Arc<dyn CloneableObject>,
    release: Arc<Release>,
}

impl CloneableObject for Held {
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        let inner = FragmentConfig::default().clone_object(config);
        inner
            .output()
            .expect("a fragment has an output")
            .add_downstream(self.release.gate.clone());
        Arc::new(Self {
            inner,
            release: self.release.clone(),
        })
    }

    fn start(&self) {
        self.inner.start();
    }

    fn is_started(&self) -> bool {
        self.inner.is_started()
    }

    fn ready(&self) -> bool {
        self.inner.ready()
    }

    fn input_edge(self: Arc<Self>, edge: Arc<LatticeEdge>) {
        self.inner.clone().input_edge(edge);
    }

    fn is_drained(&self) -> bool {
        if self.release.armed.load(Ordering::Acquire) {
            self.release.gate.open();
        }
        self.inner.is_drained()
    }

    fn set_drain_mode(&self, drain: bool) {
        self.inner.set_drain_mode(drain);
    }

    fn core(&self) -> Option<usize> {
        self.inner.core()
    }

    fn liveness_registry(&self) -> Option<Arc<crate::config::CloneLivenessRegistry>> {
        self.inner.liveness_registry()
    }

    fn close(&self) {
        self.inner.close();
        self.release.closed.store(true, Ordering::Release);
        self.release.gate.open();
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

fn tracked(id: u64, routing_hash: u64, fates: &Fates) -> FrameBox {
    let mut frame = Tracked::new(id, fates);
    frame.header_mut().set_routing_hash(routing_hash);
    frame
}

mod tests {
    use super::*;

    #[test]
    #[ignore = "euhedral/RustEE#1470: demonstrates the bug; un-ignore with the fix"]
    fn a_frame_routed_through_the_old_generation_to_a_removed_core_is_not_lost() {
        let Some((core, cpu)) = *SINGLE_CORE else {
            return;
        };
        let _turn = pinned_turn();
        let registry = UpstreamRegistry::new();
        let directory = CacheDirectory::new(registry.clone(), Topology::system().clone());
        let release = Arc::new(Release {
            gate: Arc::new(Gate::default()),
            armed: AtomicBool::new(false),
            closed: AtomicBool::new(false),
        });
        let template = Arc::new(Held {
            inner: Arc::new(FragmentConfig::default()),
            release: release.clone(),
        });
        let shard = ControlPlaneShard::new(&directory, 0, "shard", template, PATIENCE, core + 1);
        let upstream = LatticeEdge::new(&registry, Default::default());
        shard.start(None, &topology(1, &[(core, cpu)]), upstream);
        wait_until("the priming", || !shard.is_rebalancing());

        // R: a reader inside the distributor's `with_view`, holding the generation that routes to the core.
        let distributor = shard.state.lock().distributor.clone().unwrap();
        let held = distributor.hold_routing();

        shard.update(None, &topology(2, &[]));
        wait_until("the drain", || !shard.is_rebalancing());
        assert!(!release.closed.load(Ordering::Acquire));

        // R routes through the generation it holds: the worker takes `A` and stops at the gate, `B` queues behind
        // it in an earlier partition, and the drain was checked before either.
        let fates = Fates::default();
        let handle = held
            .downstream(core)
            .expect("the held generation routes to the core")
            .clone();
        handle.push(tracked(A, u64::MAX, &fates));
        wait_until("the worker to hold A", || {
            release.gate.holding.load(Ordering::Acquire)
        });
        handle.push(tracked(B, 0, &fates));

        release.armed.store(true, Ordering::Release);
        drop(held);
        wait_until("the clone to close", || {
            release.closed.load(Ordering::Acquire)
        });
        let clone = shard.state.lock().clones.get(core).cloned().flatten();
        assert!(clone.is_none(), "the removed core has no clone");

        shard.close();
        let delivered = release.gate.received.lock().unwrap().contains(&B);
        let finished = fates
            .lock()
            .unwrap()
            .iter()
            .any(|(id, fate)| *id == B && matches!(fate, Fate::Finished | Fate::Failed(_)));
        assert!(
            delivered || finished,
            "the frame routed to the removed core was left queued in its closed clone"
        );
    }
}
