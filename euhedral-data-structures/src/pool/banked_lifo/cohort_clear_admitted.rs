// verus: proven
//! Clearing a closed cohort with an actor from its live admission.

#[cfg(verus_keep_ghost)]
use super::custody::DebtSettlementReceipt;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{MemberId, MemberKey, RecordSupport};
#[cfg(verus_keep_ghost)]
use super::trusted::cohort_actors::CohortActorEffect;
#[cfg(verus_keep_ghost)]
use super::trusted::debt_calls::DebtCommitted;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::EpochReset;
#[cfg(verus_keep_ghost)]
use super::trusted::pending::{BackedDrain, BackedPop};
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::ClearedRoot;
#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::{HeadActors, actors_accounted};
#[cfg(verus_keep_ghost)]
use super::trusted::tagged_actors::SlotActors;
#[cfg(verus_keep_ghost)]
use super::trusted::tags::MarkObservation;
#[cfg(verus_keep_ghost)]
use super::trusted::{ActorPhase, BankedReady, CohortRoots};
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(stamp): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(admission): Tracked<BackedPop>, Tracked(rights): Tracked<SlotActors>,
            Tracked(commit): Tracked<Option<&DebtCommitted>>, Ghost(link_ns): Ghost<int>
            -> outcome: Tracked<(BackedPop, SlotActors, CohortRoots::adopted, ClearedRoot, Ghost<EpochReset>,
                DebtSettlementReceipt)>
        requires
            self.clear_input(head, expected, id, ready, stamp, observed,
                RecordSupport { raw: None, member: Some(admission.1) }, commit, rights.0, 1, link_ns, old(view)@),
            admission.0.epoch() == observed.value().closure.unwrap().epoch.identity,
            admission.0.instance() == observed.value().closure.unwrap().epoch.pending,
            admission.1.key() == (MemberKey {
                epoch: admission.0.epoch(), pending: admission.0.instance(), member: MemberId::Pop(admission.0.id()),
            }),
            rights.0.value().enrolled_as(admission.1.key()),
            rights.1.instance_id() == rights.0.instance_id() && rights.1.key() == rights.0.key()
                && rights.1.value().is_none(),
        ensures
            outcome@.0.0 == admission.0,
            outcome@.1.0.value() == ActorPhase::for_member(admission.1.key()),
            outcome@.1.0.instance_id() == rights.0.instance_id(), outcome@.1.0.key() == rights.0.key(),
            outcome@.1.1 == rights.1,
            self.clear_output(head, expected, id, observed, RecordSupport { raw: None, member: Some(admission.1) },
                commit, rights.0, 1, old(view)@, final(view)@,
                (RecordSupport { raw: None, member: Some(outcome@.0.1) },
                    outcome@.2, outcome@.3, outcome@.4, outcome@.5, outcome@.1.0)),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the refreshed admission and actor rights"
    )]
    pub(super) fn clear_admitted_pop(&self, head: &LifoHead, expected: u64, id: usize) {
        proof_decl! {
            let tracked (ticket, member) = admission;
            let tracked (actor, idle) = rights;
            let tracked support = RecordSupport { raw: None, member: Some(member) };
            let tracked cleared;
        }
        proof_with! { Tracked(view), Tracked(ready), Tracked(stamp), Tracked(observed), Tracked(support),
        Tracked(commit), Ghost(1u64), Ghost(link_ns), Tracked(actor), Tracked(None) => Tracked(cleared) }
        self.clear(head, expected, id);
        proof_decl! {
            let tracked (support, adopted, root, reset, settlement, actor) = cleared;
            let tracked member = support.member.tracked_unwrap();
            let tracked outcome = ((ticket, member), (actor, idle), adopted, root, reset, settlement);
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(stamp): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(drain): Tracked<BackedDrain>, Tracked(roster): Tracked<HeadActors>,
            Tracked(commit): Tracked<Option<&DebtCommitted>>, Ghost(link_ns): Ghost<int>
            -> outcome: Tracked<(BackedDrain, HeadActors, CohortRoots::adopted, ClearedRoot, Ghost<EpochReset>,
                DebtSettlementReceipt, Ghost<nat>)>
        requires
            drain.0.cut() > 0 && roster.dom().len() == drain.0.cut(),
            CohortActorEffect::drain_grant(self.slot_actor_id(), self.capacity(), head.fast.tagged.actor_registration().1,
                drain.1.key(), roster, if observed.value().identity.is_some() {
                    Some((observed.value().identity.unwrap(), id, (observed.key(), observed.value().view)))
                } else { None }),
            drain.0.epoch() == observed.value().closure.unwrap().epoch.identity,
            drain.0.instance() == observed.value().closure.unwrap().epoch.pending,
            drain.0.cut() == observed.value().closure.unwrap().cut,
            drain.1.key() == (MemberKey {
                epoch: drain.0.epoch(), pending: drain.0.instance(), member: MemberId::Drain,
            }),
            self.clear_input(head, expected, id, ready, stamp, observed,
                RecordSupport { raw: None, member: Some(drain.1) }, commit,
                roster[roster.dom().choose()].0, drain.0.cut() as u64, link_ns, old(view)@),
        ensures
            outcome@.0.0 == drain.0,
            outcome@.1.dom() == roster.dom(),
            actors_accounted(self.slot_actor_id(), self.capacity(), ActorPhase::for_member(drain.1.key()), outcome@.1),
            outcome@.1.remove(outcome@.6@) == roster.remove(outcome@.6@),
            outcome@.1[outcome@.6@].1 == roster[outcome@.6@].1,
            outcome@.6@ == roster.dom().choose() && roster.dom().contains(outcome@.6@),
            self.clear_output(head, expected, id, observed, RecordSupport { raw: None, member: Some(drain.1) },
                commit, roster[outcome@.6@].0, drain.0.cut() as u64, old(view)@, final(view)@,
                (RecordSupport { raw: None, member: Some(outcome@.0.1) },
                    outcome@.2, outcome@.3, outcome@.4, outcome@.5, outcome@.1[outcome@.6@].0)),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the refreshed drain membership and restored roster"
    )]
    pub(super) fn clear_admitted_drain(&self, head: &LifoHead, expected: u64, id: usize) {
        proof_decl! {
            let tracked (entitlement, member) = drain;
            let ghost amount = entitlement.cut() as u64;
            let ghost key = roster.dom().choose();
            let ghost initial = roster;
            let tracked mut roster = roster;
            let tracked (actor, idle) = roster.tracked_remove(key);
            let tracked support = RecordSupport { raw: None, member: Some(member) };
            let tracked cleared;
        }
        proof_with! { Tracked(view), Tracked(ready), Tracked(stamp), Tracked(observed), Tracked(support),
        Tracked(commit), Ghost(amount), Ghost(link_ns), Tracked(actor), Tracked(None) => Tracked(cleared) }
        self.clear(head, expected, id);
        proof_decl! {
            let tracked (support, adopted, root, reset, settlement, actor) = cleared;
            let tracked member = support.member.tracked_unwrap();
            roster.tracked_insert(key, (actor, idle));
            assert(roster.dom() =~= initial.dom());
            assert(roster.remove(key) =~= initial.remove(key));
            assert(actors_accounted(self.slot_actor_id(), self.capacity(), ActorPhase::for_member(member.key()), roster)) by {
                assert forall|id: nat| #[trigger] roster.dom().contains(id) implies
                    roster[id].0.value() == ActorPhase::for_member(member.key()) by {
                    assert(initial.dom().contains(id));
                    if id != key { assert(initial[id] == roster[id]); }
                }
            }
            let tracked outcome = ((entitlement, member), roster, adopted, root, reset, settlement, Ghost(key));
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }
}
