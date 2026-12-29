// verus: proven
//! The chunked ring-buffer queue behind every queue flavour (`BaseConcurrentQueue` upstream).
//!
//! Elements live in power-of-two ring chunks. Counters advance by [`INCREMENT`] per element and wrap
//! onto a chunk through `chunk_mask`. At `epoch`, an unbounded producer that sees no usable slot
//! can publish a `LINK` to the next chunk. The consumer follows that link.
//!
//! The queue handles enforce exclusive access to each single-producer (`sp_*`) and
//! single-consumer (`sc_*`) role. The sole consumer holds its cursor through callbacks and
//! the last use of borrowed items. No second consumer operation may enter on the same queue
//! during that time, even on the same thread. A handoff must make the outgoing consumer's
//! accesses, including slot clears, happen before the next consumer uses the cursor.

use super::chunk::{Chunk, ChunkPool, SlotStorage, TaggedSlot};
use super::consumer_claim::{self, ConsumerLock, QueueClaim};
#[cfg(verus_keep_ghost)]
use super::consumer_claim::{
    Checkout, ConsumerRight, FlagRefused, FlagReleased, McIdle, belongs_to, claim_namespace,
};
use super::core_config::Config;
use super::role_access::RoleFlags;
use super::sp_access::QueueWord;
#[cfg(verus_keep_ghost)]
use super::verus::chunk_history::CountSamples;
#[cfg(verus_keep_ghost)]
use super::verus::chunk_window::IdleRights;
use crate::atomics::CachePadded;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use std::sync::atomic::Ordering;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

pub(super) mod assembly;
pub(super) mod consumer_lock;
mod indexing;
pub(super) mod initial_chunk;
mod mp_reserve;
mod sc_consume;
mod storage;
pub(super) mod trusted_drop;
pub(crate) use assembly::Core;
pub(super) use storage::{ConsumerState, ProducerState};

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<IdleRights>
            -> sampled: Ghost<CountSamples>
        requires
            self.recycler_invariant().constant().observes_idle(idle, old(view)@),
        ensures
            count <= self.pool_limit(),
            count <= self.growing_recycler().max_spec(),
            self.bounded_capacity().is_some() ==> count == 0,
            count == sampled@.count(self.pool_limit()),
            idle matches Some((head, tail)) ==> count == tail@.position - head@.position,
            sampled@.valid(
                self.pool_limit(),
                self.recycler_invariant().constant().head,
                self.recycler_invariant().constant().tail,
            ),
            final(view)@.contains(old(view)@),
        opens_invariants [self.recycler_namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn pooled_chunks(&self) -> usize {
        proof_decl! {
            let tracked ring = self.borrow_recycler_ring();
            let ghost sampled;
        }
        let count = {
            proof_with! { Tracked(ring), Tracked(view), Tracked(idle) => Ghost(sampled) }
            self.pool_ref().len()
        };
        proof_with! { |= Ghost(sampled) }
        count
    }

    #[verus_spec(count =>
        ensures true,
        no_unwind
    )]
    pub(in crate::queues) fn chunks_allocated(&self) -> usize {
        self.chunks_allocated_ref().load(Ordering::Relaxed)
    }

    #[inline]
    #[verus_spec(batch =>
        ensures
            batch == self.batch_limit(),
            batch > 0,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn max_consume_batch(&self) -> u64 {
        self.config_ref().max_consume_batch()
    }

    /// Sets the batch cap while the queue is still unshared.
    #[verus_spec(
        requires batch > 0,
        ensures
            *final(self) == (*old(self)).with_batch_limit(batch),
            final(self).batch_limit() == batch,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn set_max_consume_batch(&mut self, batch: u64) {
        self.set_batch_config(batch);
    }

    // ----- Consumer lock (multiple consumers) -----

    /// Becomes the active consumer unless another one is, advancing `view` via the Acquire CAS.
    #[inline(always)]
    #[verus_spec(acquired =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>,
            Tracked(prev_release): Tracked<Option<&FlagReleased>>
            -> out: (Tracked<Option<ConsumerRight>>, Tracked<Option<FlagRefused>>, Tracked<Option<Checkout>>)
        requires
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> self.mc_lock_spec().reader_role()
                && token.valid(self.mc_lock_spec().checkout_id(), self.mc_lock_spec().release_history()),
            prev_release matches Some(rel) ==> {
                &&& rel.flag() == self.claim_flag()
                &&& rel.history() == self.claim_history()
                &&& rel.monotonic()
                &&& old(view)@.contains(rel.store().message_view)
            },
        ensures
            out.2@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& acquired
                &&& out.2@.unwrap().id() == self.mc_lock_spec().checkout_id()
                &&& out.2@.unwrap()@.is_none()
                &&& out.0@.unwrap().2 matches Some(lease)
                &&& lease.physical()@.published == token.published()
            },
            final(view)@.contains(old(view)@),
            acquired == out.0@.is_some(),
            acquired ==> (out.0@ matches Some(right) && {
                &&& belongs_to(right, self.claim_flag())
                &&& right.1@ == final(view)@
                &&& (right.2 matches Some(lease) ==> right.0@.5 == Some(lease.physical()@.published))
                &&& (forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) ==> {
                    &&& right.2 matches Some(lease)
                    &&& lease.physical().id() == id
                    &&& lease.head() == self.head_counter().loc()
                })
                &&& (self.has_mc_consumer_protocol() ==> (
                    prev_release matches Some(rel) ==> (
                        rel.spsc_progress() matches Some((prev_pub, _, _)) ==> (
                            right.2 matches Some(lease)
                                ==> prev_pub <= lease.physical()@.published
                        )
                    )
                ))
            }),
            acquired == out.1@.is_none(),
            !acquired ==> (out.1@ matches Some(refusal)
                && refusal.flag() == self.claim_flag() && refusal.cell() == self.claim_cell()
                && refusal.attempted(old(view)@, final(view)@)),
        opens_invariants [claim_namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn try_acquire_consumer_lock_at(&self) -> bool {
        proof_decl! {
            let tracked (local, receipt) = self.borrow_mc_lock_parts();
            let tracked shared = if local.is_some() { local } else { extra };
            let tracked right;
            let tracked refused;
            let tracked exclusive;
        }
        let acquired = {
            proof_with! { Tracked(view), Tracked(shared), Tracked(receipt), Tracked(idle), Tracked(prev_release) => (Tracked(right), Tracked(refused), Tracked(exclusive)) }
            consumer_claim::try_acquire_claim_at(self.mc_lock_ref())
        };
        proof_with! { |= (Tracked(right), Tracked(refused), Tracked(exclusive)) }
        acquired
    }

    /// Creates an unwind guard for an already-acquired multi-consumer lock.
    #[inline(always)]
    #[verus_spec(guard =>
        ensures
            !guard.active(),
            guard.id() == self.claim_flag(),
            guard.checkout_id() == self.mc_lock_spec().checkout_id(),
            guard.reader_role() == self.mc_lock_spec().reader_role(),
            guard.flag_cell() == self.claim_cell(),
            guard.namespace() == claim_namespace(),
            guard.release_history() == self.claim_history(),
            guard.release_history() == self.mc_lock_spec().release_history(),
            self.has_mc_consumer_protocol() ==> guard.monotonic_reader(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn consumer_lock_guard(&self) -> ConsumerLock<'_> {
        proof_decl! {
            let tracked (_shared, _receipt) = self.borrow_mc_lock_parts();
        }
        consumer_claim::guard_acquired_claim(self.mc_lock_ref())
    }

    /// Becomes the active consumer unless another one is, without waiting.
    #[inline]
    #[allow(
        dead_code,
        reason = "used by with_consumer_lock and verified consumer lock clients"
    )]
    #[verus_spec(guard =>
        with -> refused: Tracked<Option<FlagRefused>>
        requires self.shared_consumption(),
        ensures
            guard is Some ==> {
                let lock = guard.unwrap();
                &&& lock.active()
                &&& lock.id() == self.claim_flag()
                &&& lock.flag_cell() == self.claim_cell()
                &&& lock.namespace() == claim_namespace()
                &&& lock.held_right() matches Some(right) && {
                    &&& belongs_to(right, self.claim_flag())
                    &&& (forall |id: Loc| #[trigger] self.mc_reader_enrolled(id) ==> {
                        &&& right.2 matches Some(lease)
                        &&& lease.physical().id() == id
                        &&& lease.head() == self.head_counter().loc()
                    })
                }
            },
            guard is None ==> (refused@ matches Some(refusal)
                && refusal.flag() == self.claim_flag() && refusal.cell() == self.claim_cell()),
        opens_invariants [claim_namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn try_lock_consumers(&self) -> Option<ConsumerLock<'_>> {
        proof_decl! {
            let tracked (shared, receipt) = self.borrow_mc_lock_parts();
            let tracked refused;
        }
        let guard = {
            proof_with! { Tracked(shared), Tracked(receipt) => Tracked(refused) }
            consumer_claim::try_lock_claim(self.mc_lock_ref())
        };
        proof_with! { |= Tracked(refused) }
        guard
    }

    /// Runs the operation while the consumer guard is live, including during unwinding.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "verified consumer lock wrapper retained alongside direct try_acquire_consumer_lock_at"
    )]
    #[verus_spec(result =>
        with -> outcome: (Ghost<bool>, Tracked<Option<FlagReleased>>, Tracked<Option<FlagRefused>>)
        requires self.shared_consumption(), use_lock.requires(()),
        ensures
            outcome.0@ ==> {
                &&& call_ensures(use_lock, (), result)
                &&& outcome.1@ matches Some(rel)
                    && rel.flag() == self.claim_flag()
                    && rel.cell() == self.claim_cell()
                &&& outcome.2@.is_none()
            },
            !outcome.0@ ==> {
                &&& result == unavailable
                &&& outcome.1@.is_none()
                &&& outcome.2@ matches Some(refusal)
                    && refusal.flag() == self.claim_flag()
                    && refusal.cell() == self.claim_cell()
            },
        opens_invariants any
    )]
    pub(in crate::queues) fn with_consumer_lock<R>(
        &self,
        unavailable: R,
        use_lock: impl FnOnce() -> R,
    ) -> R {
        proof_decl! {
            let tracked refused;
            let tracked mut released_out = None;
            let tracked mut refused_out = None;
            let ghost mut ran = false;
        }
        let guard = {
            proof_with! { => Tracked(refused) }
            self.try_lock_consumers()
        };
        #[allow(
            clippy::unnecessary_unwrap,
            reason = "moving the guard out with `if let` leaves a resolved-value assumption in the proof log"
        )]
        let result = if guard.is_some() {
            let lock = guard.unwrap();
            let value = use_lock();
            let _released = consumer_lock::finish_consumer_lock(lock);
            proof_decl! {
                ran = true;
                released_out = Some(_released.get());
            }
            value
        } else {
            proof_decl! {
                refused_out = refused;
            }
            unavailable
        };
        proof_with! { |= (Ghost(ran), Tracked(released_out), Tracked(refused_out)) }
        result
    }
}

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/core/pending.rs"]
mod pending;

#[cfg(test)]
#[path = "../../tests/unit/queues/core.rs"]
mod tests;
