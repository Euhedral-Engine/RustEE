// verus: proven
//! Per-partition live multi-producer sessions, cycle budgets, initial sole observers, and
//! consumer cycle-floor authorities for [`PartitionedQueue`].

use super::{Multi, PartitionedQueue, Producer, Queue, Role, SlotStorage};
use crate::queues::core::assembly::activation::GrowingStart;
use crate::queues::queue::role_types::{
    MP_TICKET_PERIOD, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpLiveSession,
};
use crate::queues::queue_utils::MAX_SIZE;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
/// Per-partition live multi-producer sessions, observers, and cycle budgets for a
/// [`PartitionedQueue`] or [`PartitionedProducer`](super::PartitionedProducer).
pub tracked struct PartitionedMpAccess<T, S: SlotStorage<T>> {
    pub tracked sessions: Map<int, MpLiveSession<T, S>>,
    pub tracked observers: Map<int, MpCycleObserver>,
    pub tracked budgets: Map<int, MpCycleBudget>,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
/// Per-partition exclusive consumer cycle-floor authorities paired with [`PartitionedMpAccess`].
pub tracked struct PartitionedMpHeads<T, S: SlotStorage<T>> {
    pub tracked heads: Map<int, MpConsumerHead<T, S>>,
}

impl<T, S: SlotStorage<T>> PartitionedMpAccess<T, S> {
    /// Minimum initial cycle-budget floor guaranteed for every partition after startup.
    pub open spec fn initial_budget_floor() -> nat {
        (MP_TICKET_PERIOD - 1 - 2 * MAX_SIZE) as nat
    }

    /// Whether every configured partition queue `0..queues.len()` has an active unbounded
    /// live session, observer, and cycle budget ready at `view`.
    pub open spec fn ready_for_queues<C: Role>(
        &self,
        queues: Seq<Queue<T, Multi, C, S>>,
        view: ThreadView,
    ) -> bool {
        forall|i: int|
            #![trigger self.sessions.contains_key(i)]
            #![trigger self.observers.contains_key(i)]
            #![trigger self.budgets.contains_key(i)]
            #![trigger self.sessions[i]]
            #![trigger queues[i]]
            0 <= i < queues.len() ==> {
                &&& self.sessions.contains_key(i)
                &&& self.observers.contains_key(i)
                &&& self.budgets.contains_key(i)
                &&& self.sessions[i].matches_queue(&queues[i])
                &&& !self.sessions[i].is_bounded()
                &&& self.sessions[i].owns_budget(&self.budgets[i])
                &&& self.sessions[i].observer_ready(&self.observers[i], view)
            }
    }

    /// Whether every partition producer `0..producers.len()` has an active unbounded
    /// live session, observer, and cycle budget ready at `view`.
    pub open spec fn ready_for(
        &self,
        producers: Seq<Producer<T, Multi, S>>,
        view: ThreadView,
    ) -> bool {
        forall|i: int|
            #![trigger self.sessions.contains_key(i)]
            #![trigger self.observers.contains_key(i)]
            #![trigger self.budgets.contains_key(i)]
            #![trigger self.sessions[i]]
            #![trigger producers[i]]
            0 <= i < producers.len() ==> {
                &&& self.sessions.contains_key(i)
                &&& self.observers.contains_key(i)
                &&& self.budgets.contains_key(i)
                &&& self.sessions[i].matches_producer(&producers[i])
                &&& !self.sessions[i].is_bounded()
                &&& self.sessions[i].owns_budget(&self.budgets[i])
                &&& self.sessions[i].observer_ready(&self.observers[i], view)
            }
    }

    /// Whether partition `partition` holds at least `amount` counter units of cycle budget.
    pub open spec fn has_budget(&self, partition: int, amount: nat) -> bool {
        self.budgets.contains_key(partition) && self.budgets[partition].remaining() >= amount
    }

    /// Whether every partition in `0..len` holds at least `amount` counter units of cycle budget.
    pub open spec fn has_budget_all(&self, len: int, amount: nat) -> bool {
        forall|i: int|
            #![trigger self.budgets.contains_key(i)]
            #![trigger self.budgets[i]]
            #![trigger self.has_budget(i, amount)]
            0 <= i < len ==> self.has_budget(i, amount)
    }

    /// Transfers queue-rooted session readiness onto a checked-out partition producer list.
    pub proof fn bind_producers<C: Role>(
        &self,
        queues: Seq<Queue<T, Multi, C, S>>,
        producers: Seq<Producer<T, Multi, S>>,
        view: ThreadView,
    )
        requires
            self.ready_for_queues(queues, view),
            producers.len() == queues.len(),
            forall|i: int| 0 <= i < queues.len() ==> queues[i].issued_producer(#[trigger] &producers[i]),
        ensures
            self.ready_for(producers, view),
    {
        assert forall|i: int|
            #![trigger self.sessions.contains_key(i)]
            #![trigger self.observers.contains_key(i)]
            #![trigger self.budgets.contains_key(i)]
            #![trigger self.sessions[i]]
            #![trigger producers[i]]
            0 <= i < producers.len() implies {
                &&& self.sessions.contains_key(i)
                &&& self.observers.contains_key(i)
                &&& self.budgets.contains_key(i)
                &&& self.sessions[i].matches_producer(&producers[i])
                &&& !self.sessions[i].is_bounded()
                &&& self.sessions[i].owns_budget(&self.budgets[i])
                &&& self.sessions[i].observer_ready(&self.observers[i], view)
            } by {
            assert(self.sessions.contains_key(i));
            self.sessions[i].bind_producer(&queues[i], &producers[i]);
        };
    }

    /// Transfers readiness across a cloned `PartitionedProducer<T, Multi, S>`.
    pub proof fn bind_cloned_producers(
        &self,
        origin: Seq<Producer<T, Multi, S>>,
        cloned: Seq<Producer<T, Multi, S>>,
        view: ThreadView,
    )
        requires
            self.ready_for(origin, view),
            cloned.len() == origin.len(),
            forall|i: int| 0 <= i < origin.len() ==>
                (#[trigger] origin[i]).shares_producer(&cloned[i]),
        ensures
            self.ready_for(cloned, view),
    {
        assert forall|i: int|
            #![trigger self.sessions.contains_key(i)]
            #![trigger self.observers.contains_key(i)]
            #![trigger self.budgets.contains_key(i)]
            #![trigger self.sessions[i]]
            #![trigger cloned[i]]
            0 <= i < cloned.len() implies {
                &&& self.sessions.contains_key(i)
                &&& self.observers.contains_key(i)
                &&& self.budgets.contains_key(i)
                &&& self.sessions[i].matches_producer(&cloned[i])
                &&& !self.sessions[i].is_bounded()
                &&& self.sessions[i].owns_budget(&self.budgets[i])
                &&& self.sessions[i].observer_ready(&self.observers[i], view)
            } by {
            assert(self.sessions.contains_key(i));
            self.sessions[i].bind_cloned_producer(&origin[i], &cloned[i]);
        };
    }

    /// Preserves observer readiness under any later thread view.
    pub proof fn ready_later(
        &self,
        producers: Seq<Producer<T, Multi, S>>,
        before: ThreadView,
        after: ThreadView,
    )
        requires
            self.ready_for(producers, before),
            after.contains(before),
        ensures
            self.ready_for(producers, after),
    {
        assert forall|i: int|
            #![trigger self.sessions.contains_key(i)]
            #![trigger self.observers.contains_key(i)]
            #![trigger self.budgets.contains_key(i)]
            #![trigger self.sessions[i]]
            #![trigger producers[i]]
            0 <= i < producers.len() implies {
                &&& self.sessions.contains_key(i)
                &&& self.observers.contains_key(i)
                &&& self.budgets.contains_key(i)
                &&& self.sessions[i].matches_producer(&producers[i])
                &&& !self.sessions[i].is_bounded()
                &&& self.sessions[i].owns_budget(&self.budgets[i])
                &&& self.sessions[i].observer_ready(&self.observers[i], after)
            } by {
            assert(self.sessions.contains_key(i));
            self.sessions[i].observer_ready_monotonic(&self.observers[i], before, after);
        };
    }

    pub(super) proof fn preserve_after_partition_offer(
        &self,
        prior: &Self,
        producers: Seq<Producer<T, Multi, S>>,
        partition: int,
        before_view: ThreadView,
        after_view: ThreadView,
    )
        requires
            0 <= partition < producers.len(),
            prior.ready_for(producers, before_view),
            self.sessions == prior.sessions,
            self.observers == prior.observers,
            after_view.contains(before_view),
            self.budgets.contains_key(partition),
            self.sessions[partition].owns_budget(&self.budgets[partition]),
            forall|i: int| i != partition ==>
                (#[trigger] self.budgets.contains_key(i) == prior.budgets.contains_key(i))
                && (prior.budgets.contains_key(i) ==> self.budgets[i] == prior.budgets[i]),
        ensures
            self.ready_for(producers, after_view),
    {
        assert forall|i: int|
            #![trigger self.sessions.contains_key(i)]
            #![trigger self.observers.contains_key(i)]
            #![trigger self.budgets.contains_key(i)]
            #![trigger self.sessions[i]]
            #![trigger producers[i]]
            0 <= i < producers.len() implies {
                &&& self.sessions.contains_key(i)
                &&& self.observers.contains_key(i)
                &&& self.budgets.contains_key(i)
                &&& self.sessions[i].matches_producer(&producers[i])
                &&& !self.sessions[i].is_bounded()
                &&& self.sessions[i].owns_budget(&self.budgets[i])
                &&& self.sessions[i].observer_ready(&self.observers[i], after_view)
            } by {
            assert(prior.sessions.contains_key(i));
            self.sessions[i].observer_ready_monotonic(&self.observers[i], before_view, after_view);
            if i != partition {
                assert(self.budgets.contains_key(i));
                assert(self.budgets[i] == prior.budgets[i]);
            }
        };
    }
}

impl<T, S: SlotStorage<T>> PartitionedMpHeads<T, S> {
    /// Whether every partition head `0..queues.len()` matches `access` at `view`.
    pub open spec fn ready_for_queues<C: Role>(
        &self,
        queues: Seq<Queue<T, Multi, C, S>>,
        access: &PartitionedMpAccess<T, S>,
        view: ThreadView,
    ) -> bool {
        forall|i: int|
            #![trigger self.heads.contains_key(i)]
            #![trigger self.heads[i]]
            #![trigger access.sessions[i]]
            #![trigger queues[i]]
            0 <= i < queues.len() ==> {
                &&& self.heads.contains_key(i)
                &&& access.sessions.contains_key(i)
                &&& access.sessions[i].consumer_head_ready(&self.heads[i], view)
                &&& self.heads[i].cycle_floor() == 0
            }
    }
}

proof fn activate_mp_prefix<T, C: Role, S: SlotStorage<T>>(
    queues: Seq<Queue<T, Multi, C, S>>,
    max_pooled: usize,
    tracked births: &mut Map<int, GrowingStart<T, S>>,
    count: int,
) -> (tracked out: (PartitionedMpAccess<T, S>, PartitionedMpHeads<T, S>, ViewSeen))
    requires
        0 <= count <= queues.len(),
        forall|i: int| 0 <= i < count ==> {
            &&& (#[trigger] old(births).contains_key(i))
            &&& queues[i].starts_growing(max_pooled, old(births)[i])
        },
    ensures
        forall|i: int|
            #![trigger out.0.sessions.contains_key(i)]
            #![trigger out.0.observers.contains_key(i)]
            #![trigger out.0.budgets.contains_key(i)]
            #![trigger out.1.heads.contains_key(i)]
            #![trigger out.0.sessions[i]]
            #![trigger out.0.budgets[i]]
            #![trigger out.1.heads[i]]
            #![trigger queues[i]]
            0 <= i < count ==> {
                &&& out.0.sessions.contains_key(i)
                &&& out.0.observers.contains_key(i)
                &&& out.0.budgets.contains_key(i)
                &&& out.1.heads.contains_key(i)
                &&& out.0.sessions[i].matches_queue(&queues[i])
                &&& !out.0.sessions[i].is_bounded()
                &&& out.0.sessions[i].window() == 2 * (queues[i].configured_ring_slots() as int - 1)
                &&& out.0.sessions[i].window() <= 2 * MAX_SIZE
                &&& out.0.sessions[i].owns_budget(&out.0.budgets[i])
                &&& out.0.budgets[i].remaining() == (MP_TICKET_PERIOD - 1 - out.0.sessions[i].window()) as nat
                &&& out.0.budgets[i].remaining() >= PartitionedMpAccess::<T, S>::initial_budget_floor()
                &&& out.0.sessions[i].observer_ready(&out.0.observers[i], out.2@)
                &&& out.0.observers[i].is_initial()
                &&& out.0.observers[i].is_sole()
                &&& out.0.observers[i].floor() == 0
                &&& out.0.sessions[i].consumer_head_ready(&out.1.heads[i], out.2@)
                &&& out.1.heads[i].cycle_floor() == 0
            },
    decreases count,
{
    if count == 0 {
        (
            PartitionedMpAccess {
                sessions: Map::tracked_empty(),
                observers: Map::tracked_empty(),
                budgets: Map::tracked_empty(),
            },
            PartitionedMpHeads {
                heads: Map::tracked_empty(),
            },
            ViewSeen::new(),
        )
    } else {
        let last = count - 1;
        assert(old(births).contains_key(last));
        let tracked birth = births.tracked_remove(last);
        assert forall|i: int| 0 <= i < last implies {
            &&& (#[trigger] births.contains_key(i))
            &&& queues[i].starts_growing(max_pooled, births[i])
        } by {
            assert(old(births).contains_key(i));
        };
        let tracked (mut access, mut heads, prior_view_tok) =
            activate_mp_prefix(queues, max_pooled, births, last);
        let ghost prior_access = access;
        let ghost prior_heads = heads;
        queues[last].bind_growing(max_pooled, birth);
        let tracked (session, budget, observer, head, seen) =
            queues[last].start_live_mp_growing(max_pooled, birth);
        let ghost prev_view = prior_view_tok@;
        let ghost new_seen = seen@;
        let tracked joined = prior_view_tok.join(seen);
        ThreadView::join_contains(prev_view, new_seen);
        assert forall|i: int| 0 <= i < last implies {
            &&& access.sessions.contains_key(i)
            &&& access.observers.contains_key(i)
            &&& access.budgets.contains_key(i)
            &&& heads.heads.contains_key(i)
            &&& (#[trigger] access.sessions[i]).observer_ready(&access.observers[i], joined@)
            &&& access.sessions[i].consumer_head_ready(&heads.heads[i], joined@)
        } by {
            assert(prior_access.sessions.contains_key(i));
            access.sessions[i].observer_ready_monotonic(&access.observers[i], prev_view, joined@);
            access.sessions[i].consumer_head_ready_monotonic(&heads.heads[i], prev_view, joined@);
        };
        let ghost mid_access = access;
        session.observer_ready_monotonic(&observer, new_seen, joined@);
        session.consumer_head_ready_monotonic(&head, new_seen, joined@);
        assert(MP_TICKET_PERIOD - 1 - 2 * MAX_SIZE >= 0) by (compute);
        assert(session.window() <= 2 * MAX_SIZE) by {
            assert(queues[last].configured_ring_slots() <= MAX_SIZE);
        };
        assert(budget.remaining() >= PartitionedMpAccess::<T, S>::initial_budget_floor());
        access.sessions.tracked_insert(last, session);
        access.observers.tracked_insert(last, observer);
        access.budgets.tracked_insert(last, budget);
        heads.heads.tracked_insert(last, head);
        assert forall|i: int|
            #![trigger access.sessions.contains_key(i)]
            #![trigger access.observers.contains_key(i)]
            #![trigger access.budgets.contains_key(i)]
            #![trigger heads.heads.contains_key(i)]
            #![trigger access.sessions[i]]
            #![trigger access.budgets[i]]
            #![trigger heads.heads[i]]
            #![trigger queues[i]]
            0 <= i < count implies {
                &&& access.sessions.contains_key(i)
                &&& access.observers.contains_key(i)
                &&& access.budgets.contains_key(i)
                &&& heads.heads.contains_key(i)
                &&& access.sessions[i].matches_queue(&queues[i])
                &&& !access.sessions[i].is_bounded()
                &&& access.sessions[i].window() == 2 * (queues[i].configured_ring_slots() as int - 1)
                &&& access.sessions[i].window() <= 2 * MAX_SIZE
                &&& access.sessions[i].owns_budget(&access.budgets[i])
                &&& access.budgets[i].remaining() == (MP_TICKET_PERIOD - 1 - access.sessions[i].window()) as nat
                &&& access.budgets[i].remaining() >= PartitionedMpAccess::<T, S>::initial_budget_floor()
                &&& access.sessions[i].observer_ready(&access.observers[i], joined@)
                &&& access.observers[i].is_initial()
                &&& access.observers[i].is_sole()
                &&& access.observers[i].floor() == 0
                &&& access.sessions[i].consumer_head_ready(&heads.heads[i], joined@)
                &&& heads.heads[i].cycle_floor() == 0
            } by {
            if i < last {
                assert(prior_access.sessions.contains_key(i));
                assert(mid_access.sessions[i] == prior_access.sessions[i]);
                assert(mid_access.sessions[i].observer_ready(&mid_access.observers[i], joined@));
                assert(mid_access.sessions[i].consumer_head_ready(&prior_heads.heads[i], joined@));
                assert(access.sessions[i] == prior_access.sessions[i]);
                assert(access.observers[i] == prior_access.observers[i]);
                assert(access.budgets[i] == prior_access.budgets[i]);
                assert(heads.heads[i] == prior_heads.heads[i]);
            }
        };
        (access, heads, joined)
    }
}

impl<T, C: Role, S: SlotStorage<T>> PartitionedQueue<T, Multi, C, S> {
    /// Activates per-partition live multi-producer sessions, cycle budgets, initial sole
    /// observers, and consumer cycle-floor authorities from the constructor's growing startup map.
    pub proof fn start_live_mp(
        &self,
        max_pooled: usize,
        tracked mut births: Map<int, GrowingStart<T, S>>,
    ) -> (tracked out: (PartitionedMpAccess<T, S>, PartitionedMpHeads<T, S>, ViewSeen))
        requires
            forall|i: int| 0 <= i < self.configured().len() ==> {
                &&& #[trigger] births.contains_key(i)
                &&& self.configured()[i].starts_growing(max_pooled, births[i])
            },
        ensures
            out.0.ready_for_queues(self.configured(), out.2@),
            out.1.ready_for_queues(self.configured(), &out.0, out.2@),
            out.0.has_budget_all(
                self.configured().len() as int,
                PartitionedMpAccess::<T, S>::initial_budget_floor(),
            ),
            forall|i: int| 0 <= i < self.configured().len() ==> {
                &&& out.0.sessions.contains_key(i)
                &&& out.0.observers.contains_key(i)
                &&& out.0.budgets.contains_key(i)
                &&& (#[trigger] out.0.budgets[i]).remaining()
                    == (MP_TICKET_PERIOD - 1 - out.0.sessions[i].window()) as nat
                &&& out.0.budgets[i].remaining() >= 2
                &&& out.0.sessions[i].tail_ceiling(&out.1.heads[i], &out.0.budgets[i]) == 0
                &&& out.0.observers[i].is_initial()
                &&& out.0.observers[i].is_sole()
                &&& out.0.observers[i].floor() == 0
            },
    {
        let ghost n = self.configured().len() as int;
        assert(PartitionedMpAccess::<T, S>::initial_budget_floor() >= 2) by (compute);
        let tracked (mp, heads, view) = activate_mp_prefix(self.configured(), max_pooled, &mut births, n);
        assert(MP_TICKET_PERIOD - 1 - 2 * MAX_SIZE >= 0) by (compute);
        assert forall|i: int| #![trigger mp.budgets[i]] 0 <= i < n implies
            mp.sessions[i].tail_ceiling(&heads.heads[i], &mp.budgets[i]) == 0 by {
            assert(mp.sessions[i].window() <= 2 * MAX_SIZE);
        };
        (mp, heads, view)
    }
}

} // verus!
