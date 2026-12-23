// verus: proven
//! Each load opens the live protocol separately. A contender can win between any two loads.

use super::QueueWord;
use crate::queues::chunk::SlotStorage;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::observations::{self, TailRead};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::shared::{Shared, Window, Witness, observer};
#[cfg(verus_keep_ghost)]
use super::super::verus::{TicketEvidence, TicketObservation, ticket_observation};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::Life;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::tickets::TicketInstance;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, load_acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, ticket_observation};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared tail keeps the physical slot rights"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(instance): Tracked<TicketInstance>,
            Tracked(witness): Tracked<&Witness<T, S>>, Tracked(reads): Tracked<&TicketInstance>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(window): Ghost<Window<T, S>>
            -> receipt: Tracked<TailRead>
        requires
            self.loc() == window.words.tail(), instance == window.instance, *reads == window.reads,
            shared.constant() == window.context(observer(*witness)),
            old(view)@.contains(window.base), old(view)@.contains(window.key.initial),
        ensures
            window.tail_read(receipt@), receipt@.1@.0.observation().ticket == value,
            receipt@.1@.0.observation().seen == final(view)@, final(view)@.contains(old(view)@),
            witness.is_some() ==> {
                let cursor = witness.unwrap()@.1;
                let observation = receipt@.1@.0.observation();
                &&& receipt@.1@.0.recorded(cursor.0, final(view)@)
                &&& receipt@.1@.1 == cursor.1.0@.positions()[observation.stamp]
                &&& load_acquire(cursor.0, old(view)@, final(view)@, value, observation.stamp, observation.message)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_tail<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked receipt; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked (life, ((cursor, auth), (words, mut entries))) = Life::open_shared(key, state, instance);
                let ghost history = cursor.1.0@;
                proof {
                    if witness.is_some() { auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    cursor.0.get_timestamp_monotonic(before, window.base);
                }
                let (loaded, Ghost(read)) = self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&cursor.0));
                value = loaded;
                proof {
                    let evidence = TicketEvidence { observation: TicketObservation {
                        word: self.loc(), ticket: value, stamp: read.timestamp, message: read.message_view, seen: view@,
                    } };
                    history.positions_cover(cursor.0);
                    assert(cursor.0.hist().contains_timestamp(read.timestamp));
                    assert(history.positions().contains_key(read.timestamp));
                    assert(window.first_stamp <= read.timestamp);
                    assert(evidence.recorded(cursor.0, view@));
                    ThreadView::contains_trans(view@, before, window.key.initial);
                    ThreadView::contains_trans(view@, before, window.base);
                    receipt = observations::register(&mut entries, reads, cursor.0, history, evidence);
                    state = life.share(key, ((cursor, auth), (words, entries)));
                }
            });
        }};
        proof_with! { |= Tracked(receipt) }
        value
    }

    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared epoch keeps the physical slot rights"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(instance): Tracked<TicketInstance>,
            Tracked(witness): Tracked<&Witness<T, S>>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<Window<T, S>> -> receipt: Ghost<TicketEvidence>
        requires
            self.loc() == window.words.epoch(), instance == window.instance,
            shared.constant() == window.context(observer(*witness)), window.active(),
            old(view)@.contains(window.base),
        ensures
            receipt@.observation().ticket == value, receipt@.observation().seen == final(view)@,
            receipt@.observation().stamp == window.epochs.tip(),
            receipt@.recorded(window.epoch, final(view)@), represents(value, window.limit),
            load_acquire(window.epoch, old(view)@, final(view)@, value, receipt@.observation().stamp,
                receipt@.observation().message),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_epoch<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let ghost receipt; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked (life, (claims, (words, entries))) = Life::open_shared(key, state, instance);
                let (loaded, Ghost(read)) = self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&words.0));
                value = loaded;
                proof {
                    receipt = TicketEvidence { observation: TicketObservation {
                        word: self.loc(), ticket: value, stamp: read.timestamp, message: read.message_view, seen: view@,
                    } };
                    window.epoch.get_timestamp_monotonic(before, window.base);
                    window.epochs.positions_cover(window.epoch);
                    assert(window.epoch.hist().contains_timestamp(read.timestamp));
                    assert(read.timestamp == window.epochs.tip());
                    state = life.share(key, (claims, (words, entries)));
                }
            });
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }
}
