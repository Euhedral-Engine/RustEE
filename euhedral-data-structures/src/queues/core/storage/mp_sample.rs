// verus: proven
//! Sampling and claiming ordinary producer credit. A peer can win between any two loads.

use super::ProducerState;
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::queue_utils::{INCREMENT, RESIZING, mp_min_count, mp_room};
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::distinct_tickets_differ_in_position;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::shared::{
    Batch, Sample, Shared, Window, Witness, observer,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::Life;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::tickets::TicketInstance;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::exact_ticket_distance;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::same_position_before_recurrence;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, UpdateData, group_view_history, load_acquire, load_relaxed, update_fail,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ProducerState<Chunk<T, S>> {
    #[inline(always)]
    #[verus_spec(pointer =>
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(instance): Tracked<TicketInstance>,
            Tracked(witness): Tracked<&Witness<T, S>>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<Window<T, S>> -> receipt: Ghost<LoadData>
        requires
            self.tail_chunk_loc() == window.chunk.loc(), instance == window.instance,
            shared.constant() == window.context(observer(*witness)), window.active(),
            old(view)@.contains(window.base),
        ensures
            pointer == window.pointer, receipt@.timestamp == window.generation,
            load_relaxed(window.chunk, old(view)@, final(view)@, pointer,
                receipt@.timestamp, receipt@.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    fn mp_read_chunk(&self) -> *mut Chunk<T, S> {
        let pointer;
        proof_decl! { let ghost receipt; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked (life, (claims, (words, entries))) = Life::open_shared(key, state, instance);
                let (loaded, Ghost(read)) = self.tail_chunk.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(&words.1));
                pointer = loaded;
                proof {
                    receipt = read;
                    window.chunk.get_timestamp_monotonic(before, window.base);
                    assert(window.chunk.hist().contains_timestamp(read.timestamp));
                    assert(read.timestamp == window.generation);
                    state = life.share(key, (claims, (words, entries)));
                }
            });
        }};
        proof_with! { |= Ghost(receipt) }
        pointer
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(instance): Tracked<&TicketInstance>,
            Tracked(witness): Tracked<&Witness<T, S>>, Tracked(reads): Tracked<&TicketInstance>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(window): Ghost<Window<T, S>>
            -> sample: Tracked<Option<Sample>>
        requires
            shared.constant() == window.context(observer(*witness)), window.active(),
            *instance == window.instance, *reads == window.reads,
            self.tail_counter().loc() == window.words.tail(), self.epoch_counter().loc() == window.words.epoch(),
            self.tail_chunk_loc() == window.chunk.loc(),
            old(view)@.contains(window.base), old(view)@.contains(window.key.initial),
        ensures
            sample@.is_some(), window.ready(sample@.unwrap(), final(view)@), final(view)@.contains(old(view)@),
            result == Some((sample@.unwrap().0.1@.0.observation().ticket, sample@.unwrap().1@.observation().ticket, window.pointer)),
            witness.is_some() ==> {
                let cursor = witness.unwrap()@.1;
                let observed = sample@.unwrap().0.1@.0;
                &&& observed.recorded(cursor.0, final(view)@)
                &&& load_acquire(cursor.0, old(view)@, observed.observation().seen, observed.observation().ticket,
                    observed.observation().stamp, observed.observation().message)
                &&& sample@.unwrap().0.1@.1 == cursor.1.0@.positions()[observed.observation().stamp]
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_sample(&self) -> Option<(i64, i64, *mut Chunk<T, S>)> {
        proof_decl! { let tracked read; let ghost credit; let ghost cursor; }
        let tail = {
            proof_with! { Tracked(shared), Tracked(instance.clone()), Tracked(witness), Tracked(reads),
            Tracked(&mut *view), Ghost(window) => Tracked(read) }
            self.tail_word().mp_read_tail::<T, S>()
        };
        if tail & RESIZING != 0 {
            return {
                proof_with! { |= Tracked(None) }
                None
            };
        }
        proof_decl! { let ghost tail_seen = view@; }
        let epoch = {
            proof_with! { Tracked(shared), Tracked(instance.clone()), Tracked(witness),
            Tracked(&mut *view), Ghost(window) => Ghost(credit) }
            self.epoch_word().mp_read_epoch::<T, S>()
        };
        proof_decl! {
            let ghost sampled = view@;
            ThreadView::contains_trans(sampled, tail_seen, window.base);
            ThreadView::contains_trans(sampled, tail_seen, window.key.initial);
        }
        let chunk = {
            proof_with! { Tracked(shared), Tracked(instance.clone()), Tracked(witness),
            Tracked(&mut *view), Ghost(window) => Ghost(cursor) }
            self.producer_cursor().mp_read_chunk()
        };
        proof_decl! {
            let ghost position = read.1@.1;
            if tail == epoch {
                same_position_before_recurrence(tail, position, window.limit);
            } else {
                distinct_tickets_differ_in_position(tail, epoch, position, window.limit, window.words.window() as int);
            }
            ThreadView::contains_trans(view@, sampled, tail_seen);
            ThreadView::contains_trans(view@, tail_seen, old(view)@);
            window.epoch.get_timestamp_monotonic(view@, sampled);
            if witness.is_some() {
                witness.unwrap()@.1.0.get_timestamp_monotonic(view@, tail_seen);
            }
        }
        proof_with! { |= Tracked(Some((read, Ghost(credit), Ghost(cursor)))) }
        Some((tail, epoch, chunk))
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(instance): Tracked<TicketInstance>,
            Tracked(witness): Tracked<&mut Witness<T, S>>, Tracked(reads): Tracked<&TicketInstance>,
            Tracked(sample): Tracked<Sample>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<Window<T, S>>
            -> receipt: (Tracked<Option<Batch<T, S>>>, Ghost<Option<UpdateData>>)
        requires
            shared.constant() == window.context(observer(*old(witness))),
            self.tail_counter().loc() == window.words.tail(), instance == window.instance,
            *reads == window.reads, window.ready(sample, old(view)@),
            chunk == window.pointer, tail == sample.0.1@.0.observation().ticket,
            limit == sample.1@.observation().ticket, limit != tail,
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
        ensures
            observer(*final(witness)) == observer(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            receipt.0@.is_some() == result.is_some(),
            receipt.1@.is_some(),
            receipt.1@.unwrap().success_order == Ordering::AcqRel,
            receipt.1@.unwrap().failure_order == Some(Ordering::Relaxed),
            receipt.1@.unwrap().weak == Some(false),
            match result {
                Some((pointer, start, count)) => {
                    &&& pointer == chunk && start == tail
                    &&& window.won(sample, tail, count, wanted, receipt.1@.unwrap(), receipt.0@.unwrap(),
                        *old(witness), *final(witness), old(view)@, final(view)@)
                },
                None => {
                    &&& *old(witness) == *final(witness)
                    &&& old(witness).is_some() ==> exists |other: i64| other != tail &&
                        #[trigger] update_fail(old(witness).unwrap()@.1.0, final(witness).unwrap()@.1.0,
                            old(view)@, final(view)@, other, Ordering::Relaxed, receipt.1@.unwrap())
                },
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_try_claim<const SINGLE: bool>(
        &self,
        tail: i64,
        limit: i64,
        chunk: *mut Chunk<T, S>,
        wanted: i64,
    ) -> Option<(*mut Chunk<T, S>, i64, i64)> {
        let count = if SINGLE {
            INCREMENT
        } else {
            let room = mp_room(limit, tail);
            proof_decl! {
                exact_ticket_distance(tail, limit, sample.0.1@.1, window.limit);
                assert(room > 0);
            }
            if room <= 0 {
                return {
                    proof_with! { |= (Tracked(None), Ghost(None)) }
                    None
                };
            }
            mp_min_count(wanted, room)
        };
        proof_decl! { let tracked grant; let ghost event; }
        let claim = {
            proof_with! { Tracked(shared), Tracked(instance), Tracked(&mut *witness), Tracked(reads),
            Tracked(sample), Tracked(&mut *view), Ghost(window), Ghost(wanted)
            => (Tracked(grant), Ghost(event)) }
            self.tail_word()
                .mp_claim_shared::<T, S, SINGLE>(tail, count)
        };
        proof_with! { |= (Tracked(grant), Ghost(Some(event))) }
        match claim {
            Ok(_) => Some((chunk, tail, count)),
            Err(_) => None,
        }
    }
}
