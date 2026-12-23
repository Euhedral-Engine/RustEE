// verus: proven
//! Stores operation receipts that hold no thread-local permissions.

use super::ProtocolKey;
use super::progress::Runs;
use super::registration::{DrainRelease, FireTrace, RecheckTrace};
use crate::sync::claim_cell::{FailedRead, RecordedSite, ReleasedMessage};
use euhedral_weak_memory::atomic_weak::full_fence::Event;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub tracked struct TraceReceipt {
    pub ghost id: nat,
    pub tracked site: RecordedSite,
    pub tracked fire: Option<FireTrace>,
    pub tracked recheck: Option<RecheckTrace>,
}

impl TraceReceipt {
    pub open spec fn first_fire(&self) -> bool {
        self.fire.is_some() && self.fire.unwrap().first
    }

    pub open spec fn valid(self, key: ProtocolKey, registry: InstanceId, operation: nat) -> bool {
        &&& self.id == operation
        &&& self.site.instance_id() == registry
        &&& self.site.element() == (operation, if self.recheck.is_some() {
            Some(self.recheck.unwrap().unlocked.element())
        } else {
            None
        })
        &&& self.fire.is_some() ==> self.fire.unwrap().valid(key)
        &&& self.recheck.is_some() ==> {
            &&& self.recheck.unwrap().valid(key)
            &&& self.recheck.unwrap().unlocked.element().owner.operation == operation
        }
    }
}

pub ghost struct FireFacts {
    pub publication: Event,
    pub first: bool,
    pub claim: Option<Event>,
}

pub ghost struct RecheckFacts {
    pub unlock: Event,
    pub fence: Event,
    pub read: Event,
    pub fired: bool,
    pub retry: Option<Event>,
}

type SavedDrain = (Ghost<Event>, ReleasedMessage);
type SavedFire = (Ghost<FireFacts>, (Option<FailedRead>, Option<SavedDrain>));
type SavedRecheck = (Ghost<RecheckFacts>, (ReleasedMessage, (Option<FailedRead>, Option<SavedDrain>)));
pub type SavedCall = (((Ghost<nat>, RecordedSite), Option<SavedFire>), Option<SavedRecheck>);
pub type TraceJournal = Map<nat, SavedCall>;

pub open spec fn saved_drain_contents(saved: Option<SavedDrain>) -> Option<DrainRelease> {
    if saved.is_some() {
        let drain = saved.unwrap();
        Some(DrainRelease { write: drain.0@, message: drain.1 })
    } else {
        None
    }
}

pub open spec fn saved_contents(saved: SavedCall) -> TraceReceipt {
    let fire = if saved.0.1.is_some() {
        let (facts, (failed, drained)) = saved.0.1.unwrap();
        Some(FireTrace {
            publication: facts@.publication, first: facts@.first, claim: facts@.claim,
            failed, drained: saved_drain_contents(drained),
        })
    } else {
        None
    };
    let recheck = if saved.1.is_some() {
        let (facts, (unlocked, (failed, drained))) = saved.1.unwrap();
        Some(RecheckTrace {
            unlock: facts@.unlock, unlocked, fence: facts@.fence,
            read: facts@.read, fired: facts@.fired, retry: facts@.retry,
            failed, drained: saved_drain_contents(drained),
        })
    } else {
        None
    };
    TraceReceipt { id: saved.0.0.0@, site: saved.0.0.1, fire, recheck }
}

proof fn save_drain(tracked drain: Option<DrainRelease>) -> (tracked saved: Option<SavedDrain>)
    ensures saved_drain_contents(saved) == drain,
{
    if drain.is_some() {
        let tracked value = drain.tracked_unwrap();
        Some((Ghost(value.write), value.message))
    } else {
        None
    }
}

proof fn copy_drain(tracked saved: &Option<SavedDrain>) -> (tracked drain: Option<DrainRelease>)
    ensures drain == saved_drain_contents(*saved),
{
    if saved.is_some() {
        let tracked value = saved.tracked_borrow();
        Some(DrainRelease { write: value.0@, message: value.1 })
    } else {
        None
    }
}

pub(super) proof fn save_call(tracked call: TraceReceipt) -> (tracked saved: SavedCall)
    ensures saved_contents(saved) == call,
{
    let tracked fire = if call.fire.is_some() {
        let tracked fire = call.fire.tracked_unwrap();
        let facts = FireFacts { publication: fire.publication, first: fire.first, claim: fire.claim };
        Some((Ghost(facts), (fire.failed, save_drain(fire.drained))))
    } else {
        None
    };
    let tracked recheck = if call.recheck.is_some() {
        let tracked call = call.recheck.tracked_unwrap();
        let facts = RecheckFacts { unlock: call.unlock, fence: call.fence, read: call.read, fired: call.fired, retry: call.retry };
        Some((Ghost(facts), (call.unlocked, (call.failed, save_drain(call.drained)))))
    } else {
        None
    };
    (((Ghost(call.id), call.site), fire), recheck)
}

pub(super) proof fn copy_call(tracked saved: &SavedCall) -> (tracked call: TraceReceipt)
    ensures call == saved_contents(*saved),
{
    let tracked fire = if saved.0.1.is_some() {
        let tracked saved = saved.0.1.tracked_borrow();
        let facts = saved.0@;
        Some(FireTrace {
            publication: facts.publication, first: facts.first, claim: facts.claim,
            failed: saved.1.0, drained: copy_drain(&saved.1.1),
        })
    } else {
        None
    };
    let tracked recheck = if saved.1.is_some() {
        let tracked saved = saved.1.tracked_borrow();
        let facts = saved.0@;
        Some(RecheckTrace {
            unlock: facts.unlock, unlocked: saved.1.0, fence: facts.fence, read: facts.read,
            fired: facts.fired, retry: facts.retry, failed: saved.1.1.0, drained: copy_drain(&saved.1.1.1),
        })
    } else {
        None
    };
    TraceReceipt { id: saved.0.0.0@, site: saved.0.0.1, fire, recheck }
}

pub(super) tracked struct CompletedCalls {
    pub ghost issued: nat,
    pub ghost active: Set<nat>,
    pub ghost completed: Set<nat>,
    pub ghost callbacks: Set<nat>,
    pub ghost outcomes: Map<nat, bool>,
    pub ghost matched_operation: bool,
    pub ghost first_operation: Option<nat>,
    pub tracked fired: Option<FireTrace>,
    pub tracked registrar: Option<RecheckTrace>,
    pub tracked run: Option<Runs>,
}

} // verus!
