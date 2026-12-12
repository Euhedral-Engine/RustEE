//! A stepped frame advanced into the pool goes through the router: the partition its new hash picks gets it.

#![cfg(target_os = "linux")]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "the test waits on a channel under a hang deadline"
)]

use std::sync::mpsc::{Sender, channel};
use std::sync::{Arc, OnceLock, Weak};
use std::time::{Duration, Instant};

use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{
    FrameBox, FrameError, FrameHeader, NextStep, StepFrame, Stepper, TypedFrame,
};
use euhedral_core::generics::{FrameSink, LatticeSource};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor, FrameFactory};
use euhedral_hardware_utils::affinity;

use super::{Deferrable, Wait, WorkPool, WorkPoolSpec};
use crate::Clock;

const HANG: Duration = Duration::from_secs(30);

/// Partition 2 of 4 by the high half of the hash times 4. Partitions 1 and 3 are never attached, so a hash that
/// picks either of them leaves the frame where no test looks for it.
const TARGET: u64 = (2 << 62) | 1;

/// Steps once on a worker, advances to [`TARGET`], and finishes on its second step.
#[derive(Debug)]
struct Hop {
    steps: u32,
    relay: Arc<Relay>,
}

/// No frame here parks, so the parker has no value.
enum Never {}

impl Stepper for Hop {
    type Terminal = ();
    type Parker = Never;
    type AfterRecycle = ();

    fn execute_step(&mut self) -> Result<(), FrameError> {
        self.steps += 1;
        Ok(())
    }

    fn next_step(&mut self, _header: &FrameHeader) -> NextStep<Self> {
        if self.steps == 1 {
            NextStep::Advance {
                routing_hash: TARGET,
                placement: None,
            }
        } else {
            NextStep::Finish(())
        }
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        self.relay.clone()
    }

    fn park(_frame: TypedFrame<StepFrame<Self>>, parker: Never) {
        match parker {}
    }

    fn abandoned(&mut self, _alive: bool) {}

    fn failed(&mut self, _error: FrameError) {}

    fn take_terminal(&mut self, _terminal: ()) {}

    fn after_recycle(_after: ()) {}

    fn reset(&mut self, _header: &mut FrameHeader) {
        self.steps = 0;
    }
}

impl Deferrable for StepFrame<Hop> {
    fn wait(&self) -> Option<Wait> {
        None
    }

    fn is_ready(&self, _now: Instant) -> bool {
        true
    }
}

type Pool = WorkPool<(), StepFrame<Hop>>;

/// Passes a stepped frame's advance to the pool and reports each offer it takes. It holds the pool weakly, so the
/// frames the pool keeps do not keep the pool alive.
#[derive(Debug)]
struct Relay {
    pool: OnceLock<Weak<Pool>>,
    offered: Sender<()>,
}

impl FrameSink for Relay {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let Some(pool) = self.pool.get().and_then(Weak::upgrade) else {
            return Err(frame);
        };
        let result = FrameSink::offer(pool.as_ref(), frame);
        if result.is_ok() {
            let _ = self.offered.send(());
        }
        result
    }
}

fn start_lattice() -> Arc<ControlPlaneLattice> {
    let allowed = affinity::base_mask();
    let cpu = allowed
        .iter()
        .next()
        .expect("this process may run on some CPU");
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    config.name = "work-pool-router-test".into();
    config.shard_name = "work-pool-router-test".into();
    config.allowed_cpus = std::iter::once(cpu).collect();
    config.shutdown_timeout = Duration::from_secs(5);
    config.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(config).unwrap();
    lattice.start().unwrap();
    lattice
}

#[test]
fn a_stepped_frame_advanced_into_the_pool_is_queued_on_the_partition_its_new_hash_picks() {
    let (offered, offers) = channel();
    let relay = Arc::new(Relay {
        pool: OnceLock::new(),
        offered,
    });
    let make = relay.clone();
    let spec = WorkPoolSpec::<(), StepFrame<Hop>>::new(4, 0, Clock::wall(), move |recycler| {
        let relay = make.clone();
        FrameFactory::without_origin(
            move |id, ()| {
                let hop = Hop {
                    steps: 0,
                    relay: relay.clone(),
                };
                StepFrame::new(FrameHeader::new(id), hop, recycler.clone())
            },
            |(), _frame: &mut TypedFrame<StepFrame<Hop>>| {},
        )
    });
    let pool = Arc::new(WorkPool::unattached(spec).unwrap());
    assert!(relay.pool.set(Arc::downgrade(&pool)).is_ok());
    let lattice = start_lattice();
    lattice.add_upstream(pool.sources()[0].clone()).unwrap();

    let mut start = pool.take_frame(());
    *start.header_mut() = FrameHeader::new(0);
    pool.offer_by_hash(start).unwrap();
    assert!(
        offers.recv_timeout(HANG).is_ok(),
        "the stepped frame was never advanced into the pool"
    );

    let sources = pool.sources();
    let (mut two, mut others) = (Vec::new(), Vec::new());
    sources[2].pull(&mut |frame| two.push(frame), &mut |_| false, u64::MAX);
    for source in [&sources[1], &sources[3]] {
        source.pull(&mut |frame| others.push(frame), &mut |_| false, u64::MAX);
    }
    assert!(
        others.is_empty(),
        "a frame went to a partition its hash does not pick"
    );
    assert_eq!(
        two.len(),
        1,
        "the advanced frame is not on the partition its hash picks"
    );
    let advanced = two[0].downcast_ref::<StepFrame<Hop>>().unwrap();
    assert_eq!(
        advanced.stepper().steps,
        1,
        "the frame is the one that stepped once"
    );

    pool.complete();
    lattice.close().wait();
}
