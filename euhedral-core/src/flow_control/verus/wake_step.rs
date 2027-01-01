// verus: proven
use euhedral_data_structures::sync::MailboxObservation;
use euhedral_weak_memory::atomic_weak::full_fence::Event;
use vstd::prelude::*;

verus! {

pub(in crate::flow_control) ghost enum DrainStep<T> {
    ClaimedElsewhere(Event),
    Released {
        previous_snapshot: T,
        snapshot: T,
        incoming: Option<T>,
        old_epoch: u64,
        served: u64,
        observed: u64,
        notified: bool,
        release: Event,
        fence: Event,
        recheck: Option<(Event, MailboxObservation)>,
    },
}

} // verus!
