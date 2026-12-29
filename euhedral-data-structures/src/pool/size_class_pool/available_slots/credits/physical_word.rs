// verus: proven
//! Physical bit transitions backed by slot-ownership tokens.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::bits::take_low_bit;
#[cfg(verus_keep_ghost)]
use super::history::{changes, extend_read_log, newer_failure, read_log, record_read};
#[cfg(verus_keep_ghost)]
use super::model::{WordStamps, bit_of, covers, is_free, word_of};
#[cfg(verus_keep_ghost)]
use super::reads::ReadHistory;
use super::trusted::{
    Availability, LinkDirectory, LinkOwner, RawActorRight, ReadLog, Seen, SlotActor,
    SlotActorCatalog, SlotCustody, SlotStorage, ValueOwner, ViewSeen,
};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::{ActorPhase, owns_write};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{contiguous, last_is_unique, last_of};
use euhedral_weak_memory::thread_view::ThreadView;

verus! {

broadcast use group_view_history;

type ReturnStamps = Availability::stamps;
type WordState = (AtomicPointsTo<u64>, (Availability::words, (ReturnStamps, (ReadLog, SlotStorage::ready))));
type Key = (CellId, InstanceId, nat, nat, InstanceId, Seq<CellId>, InstanceId, (LinkDirectory, InstanceId));

#[allow(dead_code, reason = "sampling evidence is used only in proofs")]
pub ghost struct CurrentWord {
    pub index: nat,
    pub bits: u64,
    pub time: nat,
    pub point: AtomicPointsTo<u64>,
}
type WordInvariant = ObjectiveInvariant<Key, WordState, WordPred>;
type WordClaim = (
    Result<u32, u64>,
    Tracked<Result<SlotCheckout, Availability::reserved>>,
    Tracked<Option<Seen<u64>>>,
);


pub type SlotPublication = Availability::publications;

#[allow(dead_code, reason = "the slot lease is used only in proofs")]
pub(in crate::pool::size_class_pool) tracked struct SlotClaim {
    tracked token: Availability::owned,
    ghost released_at: nat,
    ghost released_view: ThreadView,
}

#[allow(dead_code, reason = "slot and value ownership are used only in proofs")]
pub tracked struct SlotLease {
    pub(in crate::pool::size_class_pool) tracked claim: SlotClaim,
    pub(in crate::pool::size_class_pool) tracked word: ValueOwner,
}

#[allow(dead_code, reason = "slot actors are used only in proofs")]
pub tracked struct SlotActors {
    pub tracked actor: SlotActor,
    pub tracked raw: RawActorRight,
}

impl SlotActors {
    pub open spec fn matches(self, catalog: InstanceId, phase: ActorPhase) -> bool {
        &&& self.actor.instance_id() == catalog
        &&& self.actor.value() == phase
        &&& self.raw.instance_id() == catalog
        &&& self.raw.key() == self.actor.key()
        &&& self.raw.value().is_none()
    }
}

#[allow(dead_code, reason = "slot checkout custody is used only in proofs")]
pub tracked struct SlotCheckout {
    pub tracked lease: SlotLease,
    pub tracked link: LinkOwner,
    pub tracked actors: SlotActors,
}

impl SlotLease {
    pub closed spec fn instance_id(self) -> InstanceId {
        self.claim.token.instance_id()
    }

    pub closed spec fn element(self) -> nat {
        self.claim.token.key()
    }

    pub closed spec fn released_at(self) -> nat {
        self.claim.released_at
    }

    pub closed spec fn released_view(self) -> ThreadView {
        self.claim.released_view
    }

    pub(in crate::pool::size_class_pool) open spec fn value_owner(self) -> ValueOwner {
        self.word
    }

    pub closed spec fn valid_publication(self) -> bool {
        self.claim.token.value().is_some() ==>
            self.claim.token.value() == Some((self.released_at(), self.released_view()))
    }

    pub(in crate::pool::size_class_pool) proof fn preserves_claim(self, other: SlotLease)
        requires self.claim == other.claim,
        ensures
            self.instance_id() == other.instance_id(),
            self.element() == other.element(),
            self.released_view() == other.released_view(),
            self.valid_publication() == other.valid_publication(),
    {
    }

    pub proof fn covers_return(
        tracked &self,
        tracked instance: &Availability::Instance,
        tracked publication: &SlotPublication,
    )
        requires
            self.valid_publication(),
            self.instance_id() == instance.id(),
            publication.instance_id() == instance.id(),
            publication.element().0 == self.element(),
        ensures
            self.released_at() >= publication.element().1.0,
            self.released_view().contains(publication.element().1.1),
    {
        instance.owned_view_covers_publication(
            self.element(), self.claim.token.value(), publication.element().1, &self.claim.token, publication,
        );
    }
}

pub(in crate::pool::size_class_pool) struct PhysicalWord {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    instance: Tracked<Availability::Instance>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    invariant: Tracked<WordInvariant>,
    #[allow(dead_code, reason = "slot custody is used only in proofs")]
    slot_storage: Tracked<SlotStorage::Instance>,
    #[allow(dead_code, reason = "the actor catalog is read only in proofs")]
    catalog: Tracked<SlotActorCatalog>,
}

struct WordPred;

impl InvariantPredicate<Key, WordState> for WordPred {
    closed spec fn inv(key: Key, state: WordState) -> bool {
        &&& state.0.loc() == key.0
        &&& state.1.0.instance_id() == key.1
        &&& state.1.0.key() == key.2
        &&& contiguous(state.0.hist(), key.3, last_of(state.0, key.3))
        &&& state.0.hist().value(last_of(state.0, key.3)) == state.1.0.value().0
        &&& changes(state.0.hist(), |v: u64| v, last_of(state.0, key.3)).len() == state.1.0.value().1
        &&& chained_views(state.0.hist())
        &&& state.1.1.0.instance_id() == key.1
        &&& state.1.1.0.key() == key.2
        &&& known_returns(state.0.hist(), key.3, state.1.1.0.value())
        &&& state.1.1.1.0.0.id() == key.4
        &&& read_log(state.0.hist(), state.1.1.1.0, |v: u64| v)
        &&& state.1.1.1.1.instance_id() == key.6
        &&& free_owners(key, state.1.0.value().0, state.0.hist(), state.1.1.0.value(), state.1.1.1.1.value())
    }
}

spec fn free_owners(
    key: Key, bits: u64, history: AtomicHistory<u64>, stamps: WordStamps, owners: Map<nat, SlotCustody>,
) -> bool {
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx)
        <==> idx < key.5.len() && word_of(idx) == key.2 && is_free(bits, bit_of(idx))
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx) ==> {
        owners[idx].ready(key.5[idx as int], key.7.0, key.7.1, idx,
            history.thread_view(stamp_time(stamps, bit_of(idx), key.3)))
    }
}

proof fn transfer_owner(
    key: Key, history: AtomicHistory<u64>, stamps: WordStamps, owners: Map<nat, SlotCustody>,
    idx: nat, bits: u64, after: u64, returned: Option<SlotCustody>, time: nat, view: ThreadView,
)
    requires
        idx < key.5.len(), word_of(idx) == key.2,
        free_owners(key, bits, history, stamps, owners),
        !history.contains_timestamp(time),
        known_returns(history, key.3, stamps),
        is_free(bits, bit_of(idx)) == returned.is_none(),
        after == if returned.is_some() { bits | (1u64 << bit_of(idx)) } else { bits & !(1u64 << bit_of(idx)) },
        returned.is_some() ==> returned.unwrap().ready(key.5[idx as int], key.7.0, key.7.1, idx, view),
    ensures
        free_owners(
            key, after, history.insert(time, after, view),
            if returned.is_some() { stamps.insert(bit_of(idx), (time, view)) } else { stamps },
            if returned.is_some() { owners.insert(idx, returned.unwrap()) } else { owners.remove(idx) },
        ),
{
    let new_history = history.insert(time, after, view);
    let new_owners = if returned.is_some() { owners.insert(idx, returned.unwrap()) } else { owners.remove(idx) };
    let new_stamps = if returned.is_some() { stamps.insert(bit_of(idx), (time, view)) } else { stamps };
    assert forall|other: nat| #[trigger] new_owners.dom().contains(other)
        <==> other < key.5.len() && word_of(other) == key.2 && is_free(after, bit_of(other)) by {
        assert(other == word_of(other) * 64 + bit_of(other));
        assert(idx == word_of(idx) * 64 + bit_of(idx));
        if word_of(other) == key.2 {
            let bit = bit_of(other);
            let changed = bit_of(idx);
            let replacing = returned.is_some();
            assert(is_free(after, bit) == if bit == changed { replacing } else { is_free(bits, bit) }) by (bit_vector)
                requires bit < 64, changed < 64,
                    after == if replacing { bits | (1u64 << changed) } else { bits & !(1u64 << changed) };
            assert((bit == changed) == (other == idx));
        }
        assert(new_owners.dom().contains(other) == if other == idx { returned.is_some() } else { owners.dom().contains(other) });
    }
    assert forall|other: nat| #[trigger] new_owners.dom().contains(other) implies {
        new_owners[other].ready(key.5[other as int], key.7.0, key.7.1, other,
            new_history.thread_view(stamp_time(new_stamps, bit_of(other), key.3)))
    } by {
        let bit = bit_of(other);
        if other == idx {
            assert(returned.is_some());
            assert(new_owners[other] == returned.unwrap());
            assert(stamp_time(new_stamps, bit, key.3) == time);
            assert(new_history.get(time) == Some((after, view)));
        } else {
            assert(word_of(other) == key.2);
            assert(other == word_of(other) * 64 + bit);
            assert(idx == word_of(idx) * 64 + bit_of(idx));
            assert(bit != bit_of(idx));
            let at = stamp_time(stamps, bit, key.3);
            assert(stamp_time(new_stamps, bit, key.3) == at);
            assert(latest_return(history, key.3, bit, at));
            assert(history.get(at).is_some());
            assert(new_history.get(at) == history.get(at));
            assert(owners.dom().contains(other));
            assert(new_owners[other] == owners[other]);
        }
    }
}

pub open spec fn rise(h: AtomicHistory<u64>, at: nat, bit: u64) -> bool {
    &&& at > 0
    &&& h.contains_timestamp(at)
    &&& h.contains_timestamp((at - 1) as nat)
    &&& is_free(h.value(at), bit)
    &&& !is_free(h.value((at - 1) as nat), bit)
}

closed spec fn latest_return(h: AtomicHistory<u64>, first: nat, bit: u64, stamp: nat) -> bool {
    &&& h.contains_timestamp(stamp)
    &&& (stamp == first || rise(h, stamp, bit))
    &&& forall|later: nat| #[trigger] rise(h, later, bit) ==> later <= stamp
}

spec fn stamp_time(stamps: WordStamps, bit: u64, first: nat) -> nat {
    if stamps.dom().contains(bit) { stamps[bit].0 } else { first }
}

closed spec fn known_returns(h: AtomicHistory<u64>, first: nat, stamps: WordStamps) -> bool {
    &&& forall|bit: u64| bit < 64 ==> #[trigger] latest_return(h, first, bit, stamp_time(stamps, bit, first))
    &&& forall|bit: u64| #[trigger] stamps.dom().contains(bit) ==>
        h.contains_timestamp(stamps[bit].0) && stamps[bit].1 == h.thread_view(stamps[bit].0)
}

proof fn extend_returns(
    old: AtomicHistory<u64>, new: AtomicHistory<u64>, first: nat, last: nat,
    stamps: WordStamps, before: u64, after: u64, view: ThreadView, changed: Option<u64>,
)
    requires
        known_returns(old, first, stamps),
        old.is_max_timestamp(last), old.value(last) == before,
        new == old.insert(last + 1, after, view),
        forall|bit: u64| bit < 64 ==> (#[trigger] is_free(after, bit) && !is_free(before, bit))
            == (changed == Some(bit)),
    ensures known_returns(new, first, if changed is Some { stamps.insert(changed->0, (last + 1, view)) } else { stamps }),
{
    let next = last + 1;
    let updated = if changed is Some { stamps.insert(changed->0, (next, view)) } else { stamps };
    assert(new.contains_timestamp(last));
    assert(new.contains_timestamp(next));
    assert(new.value(last) == before);
    assert(new.value(next) == after);
    assert forall|bit: u64| bit < 64 implies #[trigger] latest_return(new, first, bit, stamp_time(updated, bit, first)) by {
        let stamp = stamp_time(updated, bit, first);
        let previous = stamp_time(stamps, bit, first);
        assert(latest_return(old, first, bit, previous));
        if changed == Some(bit) {
            assert(stamp == next);
            assert(is_free(after, bit));
            assert(!is_free(before, bit));
            assert(next > 0 && (next - 1) as nat == last);
            assert(rise(new, next, bit));
        } else {
            assert(stamp == previous);
            assert(old.contains_timestamp(stamp));
            assert(stamp <= last);
            if stamp != first {
                assert(rise(old, stamp, bit));
                assert(rise(new, stamp, bit));
            }
        }
        assert forall|at: nat| #[trigger] rise(new, at, bit) implies at <= stamp by {
            if at == next {
                assert(changed == Some(bit));
            } else {
                assert(old.contains_timestamp(at));
                assert(at <= last);
                assert(rise(old, at, bit));
            }
        }
    }
    assert forall|bit: u64| #[trigger] updated.dom().contains(bit) implies
        new.contains_timestamp(updated[bit].0)
            && updated[bit].1 == new.thread_view(updated[bit].0) by {
        if changed != Some(bit) {
            assert(stamps.dom().contains(bit));
            assert(updated[bit] == stamps[bit]);
            assert(old.contains_timestamp(updated[bit].0));
            assert(updated[bit].0 != next);
        }
    }
}

pub open spec fn chained_views(history: AtomicHistory<u64>) -> bool {
    forall|earlier: nat, later: nat|
        #[trigger] history.get(earlier).is_some() && #[trigger] history.get(later).is_some()
            && earlier <= later
        ==> history.thread_view(later).contains(history.thread_view(earlier))
}

proof fn advance(
    old: AtomicPointsTo<u64>,
    new: AtomicPointsTo<u64>,
    first: nat,
    last: nat,
    before: u64,
    after: u64,
    up: UpdateData,
)
    requires
        contiguous(old.hist(), first, last),
        chained_views(old.hist()),
        up.store_message_view.contains(up.load_message_view),
        up.load_message_view == old.hist().thread_view(up.load_timestamp),
        old.hist().contains_timestamp(up.load_timestamp),
        old.hist().value(up.load_timestamp) == before,
        store_insert_history(old, new, after, up.load_timestamp + 1, up.store_message_view),
    ensures
        up.load_timestamp == last,
        old.hist().value(last) == before,
        new.loc() == old.loc(),
        contiguous(new.hist(), first, last + 1),
        new.hist().value(last + 1) == after,
        chained_views(new.hist()),
{
    crate::pool::trusted::history::advance(old, new, first, last, before, after, up);
    assert forall|earlier: nat, later: nat|
        #[trigger] new.hist().get(earlier).is_some() && #[trigger] new.hist().get(later).is_some()
            && earlier <= later
        implies new.hist().thread_view(later).contains(new.hist().thread_view(earlier)) by {
        if later == last + 1 {
            if earlier == later {
                ThreadView::contains_refl(new.hist().thread_view(later));
            } else {
                assert(new.hist().get(earlier) == old.hist().get(earlier));
                assert(old.hist().get(last).is_some());
                assert(old.hist().thread_view(last).contains(old.hist().thread_view(earlier)));
                ThreadView::contains_trans(new.hist().thread_view(later),
                    old.hist().thread_view(last), old.hist().thread_view(earlier));
            }
        } else {
            assert(new.hist().get(earlier) == old.hist().get(earlier));
            assert(new.hist().get(later) == old.hist().get(later));
        }
    }

}

impl PhysicalWord {
    pub closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().1 == self.instance@.id()
        &&& self.invariant@.constant().6 == self.slot_storage@.id()
        &&& self.value_locations().len() == self.slots()
        &&& self.slot_actor_id() == self.catalog@.id()
        &&& self.catalog@.capacity() == self.slots()
    }

    pub closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub closed spec fn identity(&self) -> InstanceId {
        self.instance@.id()
    }

    pub closed spec fn word_index(&self) -> nat {
        self.invariant@.constant().2
    }

    pub closed spec fn value_locations(&self) -> Seq<CellId> {
        self.invariant@.constant().5
    }

    pub closed spec fn link_directory(&self) -> LinkDirectory {
        self.invariant@.constant().7.0
    }

    pub closed spec fn slot_actor_id(&self) -> InstanceId {
        self.invariant@.constant().7.1
    }

    pub closed spec fn slots(&self) -> nat {
        self.instance@.capacity()
    }

    pub open spec fn knows(&self, seen: Seen<u64>, bits: u64, view: ThreadView) -> bool {
        &&& seen.applies(self.location(), self.read_id(), view) && seen.value() == bits
        &&& seen.sample().is_some() ==> seen.covered(self.identity(), self.slots())
            && seen.count() <= seen.measured().words[self.word_index()].1
    }

    proof fn sample_held(
        tracked &self, tracked word: &Availability::words, tracked held: &Availability::reserved,
        tracked earlier: Option<&Availability::snapshots>,
    ) -> (tracked stamp: Availability::snapshots)
        requires
            self.wf(), held.instance_id() == self.identity(), held.count() == 1,
            word.key() == self.word_index(), word.instance_id() == self.identity(),
            earlier.is_some() ==> earlier.unwrap().instance_id() == self.identity(),
        ensures
            stamp.instance_id() == self.identity(), stamp.element().active(self.slots()),
            stamp.element().words[self.word_index()] == word.value(),
            word.value().1 <= stamp.element().edits,
            earlier.is_some() ==> stamp.element().follows(earlier.unwrap().element()),
    {
        if earlier.is_some() {
            let tracked prior = earlier.tracked_unwrap();
            self.instance.borrow().sample_word(word.key(), word.value(), prior.element(), held, word, prior).2.get()
        } else {
            self.instance.borrow().first_sample(word.key(), word.value(), held, word).2.get()
        }
    }

    pub closed spec fn location(&self) -> CellId {
        self.atomic.loc()
    }

    pub closed spec fn read_id(&self) -> InstanceId {
        self.invariant@.constant().4
    }

    pub(in crate::pool::size_class_pool::available_slots) fn new(
        initial: u64,
        Ghost(ns): Ghost<int>,
        Tracked(owner): Tracked<Availability::Instance>,
        Tracked(word_token): Tracked<Availability::words>,
        Tracked(word_stamps): Tracked<ReturnStamps>,
        Ghost(layout): Ghost<(Seq<CellId>, LinkDirectory)>,
        Tracked(initial_custody): Tracked<(Map<nat, SlotCustody>, ViewSeen, SlotActorCatalog)>,
    ) -> (result: Self)
        requires
            word_token.instance_id() == owner.id(),
            word_token.value() == (initial, 0nat),
            word_stamps.instance_id() == owner.id(),
            word_stamps.key() == word_token.key(),
            word_stamps.value() == Map::empty(),
            layout.0.len() == owner.capacity(),
            initial_custody.2.capacity() == owner.capacity(),
            forall|idx: nat| word_of(idx) == word_token.key() ==> #[trigger] is_free(initial, bit_of(idx)) == (idx < layout.0.len()),
            forall|idx: nat| #[trigger] initial_custody.0.dom().contains(idx) <==> idx < layout.0.len() && word_of(idx) == word_token.key(),
            forall|idx: nat| #[trigger] initial_custody.0.dom().contains(idx) ==> initial_custody.0[idx].ready(layout.0[idx as int], layout.1, initial_custody.2.id(), idx, initial_custody.1@),
        ensures
            result.wf(),
            result.namespace() == ns,
            result.identity() == owner.id(),
            result.word_index() == word_token.key(),
            result.slots() == owner.capacity(),
            result.value_locations() == layout.0,
            result.link_directory() == layout.1,
            result.slot_actor_id() == initial_custody.2.id(),
    {
        let tracked (owners, initial_view, catalog) = initial_custody;
        let (atomic, Tracked(permission), Tracked(view), Ghost(first)) =
            PAtomicWeakU64::new_incl(initial, Tracked(initial_view));
        let tracked (Tracked(read_history), Tracked(entries), _) = ReadHistory::Instance::new();
        let tracked (Tracked(slot_storage), Tracked(ready)) = SlotStorage::Instance::initialize(owners, owners);
        let ghost key: Key = (atomic.loc(), owner.id(), word_token.key(), first, read_history.id(), layout.0, slot_storage.id(), (layout.1, catalog.id()));
        let ghost stamps = word_stamps.value();
        proof {
            assert forall|t: nat| #[trigger] permission.hist().contains_timestamp(t)
                <==> first <= t <= first by {}
            assert(permission.hist().get(first) == Some((initial, view@)));
            assert forall|bit: u64| bit < 64
                implies #[trigger] latest_return(permission.hist(), first, bit, stamp_time(stamps, bit, first)) by {
                assert(stamp_time(stamps, bit, first) == first);
                assert forall|at: nat| #[trigger] rise(permission.hist(), at, bit) implies at <= first by {
                    assert(permission.hist().contains_timestamp(at));
                }
            }
            last_is_unique(permission, first, first);
            super::history::initial(permission.hist(), |v: u64| v, first);
            assert forall|earlier: nat, later: nat|
                #[trigger] permission.hist().get(earlier).is_some()
                    && #[trigger] permission.hist().get(later).is_some() && earlier <= later
                implies permission.hist().thread_view(later).contains(
                    permission.hist().thread_view(earlier)) by {
                assert(earlier == first && later == first);
                ThreadView::contains_refl(permission.hist().thread_view(first));
            }
            assert forall|idx: nat| #[trigger] owners.dom().contains(idx) implies {
                owners[idx].ready(layout.0[idx as int], layout.1, catalog.id(), idx,
                    permission.hist().thread_view(stamp_time(stamps, bit_of(idx), first)))
            } by {
                assert(stamp_time(stamps, bit_of(idx), first) == first);
                assert(permission.hist().thread_view(first) == view@);
                owners[idx].seen_after(layout.0[idx as int], layout.1, catalog.id(), idx, initial_view@, view@);
            }
            assert(free_owners(key, initial, permission.hist(), stamps, owners));
        }
        let tracked invariant = WordInvariant::new(key, (permission, (word_token, (word_stamps, ((read_history, entries), ready)))), ns);
        Self { atomic, instance: Tracked(owner), invariant: Tracked(invariant), slot_storage: Tracked(slot_storage), catalog: Tracked(catalog) }
    }

    pub(in crate::pool::size_class_pool::available_slots) fn try_claim_with_tokens(
        &self,
        expected: u64,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(reservation): Tracked<Availability::reserved>,
        Tracked(seen): Tracked<Seen<u64>>,
    ) -> (result: WordClaim)
        requires
            self.wf(),
            expected != 0,
            self.knows(seen, expected, vs@),
            reservation.count() == 1,
            reservation.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            match result.0 {
                Ok(bit) => {
                    &&& bit < 64
                    &&& result.1@ is Ok
                    &&& result.1@->Ok_0.lease.element() == self.word_index() * 64 + bit
                    &&& result.1@->Ok_0.lease.element() < self.slots()
                    &&& result.1@->Ok_0.lease.instance_id() == self.identity()
                    &&& final(vs)@.contains(result.1@->Ok_0.lease.released_view())
                    &&& result.1@->Ok_0.lease.valid_publication()
                    &&& result.1@->Ok_0.lease.value_owner().valid(self.value_locations()[result.1@->Ok_0.lease.element() as int])
                    &&& result.1@->Ok_0.lease.value_owner().seen(final(vs)@)
                    &&& owns_write(self.link_directory(), result.1@->Ok_0.lease.element(),
                        result.1@->Ok_0.link, final(vs)@)
                    &&& result.1@->Ok_0.link.payload.is_none()
                    &&& result.1@->Ok_0.actors.matches(self.slot_actor_id(),
                        ActorPhase::Reserved(result.1@->Ok_0.lease.element() as u32))
                    &&& result.2@ is None
                },
                Err(actual) => {
                    &&& result.1@ == Err(reservation)
                    &&& result.2@ is Some
                    &&& result.2@->0.time() > seen.time()
                    &&& result.2@->0.count() > seen.count()
                    &&& result.2@->0.covered(self.identity(), self.slots())
                    &&& result.2@->0.follows(seen)
                    &&& self.knows(result.2@->0, actual, final(vs)@)
                },
            },
    {
        let (bit, next) = take_low_bit(expected);
        let tracked mut outcome = Err(reservation);
        let tracked mut failure = None;
        let ghost before_view = vs@;
        let result;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, (mut word_token, (word_stamps, (mut reads, mut owners)))) = state;
            let ghost stamps = word_stamps.value();
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (out, Ghost(step)) = self.atomic.compare_exchange(
                expected, next, Ordering::AcqRel, Ordering::Relaxed,
                Tracked(vs), Tracked(&mut pt),
            );
            result = match out { Ok(_) => Ok(bit), Err(actual) => Err(actual) };
            proof {
                if out.is_ok() {
                    advance(prior, pt, key.3, latest, expected, next, step);
                    assert(vs@.contains(step.load_message_view));
                    let idx = key.2 * 64 + bit as nat;
                    self.instance.borrow().free_bit_is_valid(key.2, expected, word_token.value().1, bit as u64, &word_token);
                    assert(word_of(idx) == key.2);
                    assert(bit_of(idx) == bit as u64);
                    assert(next == expected & !(1u64 << bit_of(idx)));
                    let tracked held = outcome.tracked_unwrap_err();
                    let tracked (Tracked(slot), Tracked(updated)) =
                        self.instance.borrow().claim(idx, expected, word_token.value().1, stamps, held, word_token, &word_stamps);
                    word_token = updated;
                    let released_at = stamp_time(stamps, bit as u64, key.3);
                    assert(latest_return(prior.hist(), key.3, bit as u64, released_at));
                    assert(prior.hist().contains_timestamp(released_at));
                    assert(released_at <= latest);
                    assert(prior.hist().get(released_at).is_some());
                    assert(prior.hist().get(latest).is_some());
                    let released_view = prior.hist().thread_view(released_at);
                    assert(prior.hist().thread_view(latest) == step.load_message_view);
                    assert(step.load_message_view.contains(released_view));
                    ThreadView::contains_trans(vs@, step.load_message_view, released_view);
                    let prior_owners = owners.value();
                    assert(idx < key.5.len());
                    assert(is_free(expected, bit_of(idx)));
                    assert(prior_owners.dom().contains(idx));
                    let tracked value = self.slot_storage.borrow().take(idx, &mut owners);
                    value.seen_after(key.5[idx as int], key.7.0, key.7.1, idx, released_view, vs@);
                    let tracked SlotCustody { word, link, actors } = value;
                    let tracked SlotActors { actor, raw } = actors;
                    let tracked actor = self.catalog.borrow().reserve(actor.key(), idx as u32, actor);
                    outcome = Ok(SlotCheckout {
                        lease: SlotLease { claim: SlotClaim { token: slot, released_at, released_view }, word },
                        link, actors: SlotActors { actor, raw },
                    });
                    let removed = bit as u64;
                    assert forall|b: u64| b < 64 && #[trigger] is_free(next, b)
                        implies is_free(expected, b) by {
                        assert(is_free(next, b) ==> is_free(expected, b)) by (bit_vector)
                            requires next == expected & !(1u64 << removed), removed < 64, b < 64;
                    }
                    extend_returns(prior.hist(), pt.hist(), key.3, latest, stamps,
                        expected, next, step.store_message_view, None);
                    extend_read_log(prior.hist(), pt.hist(), reads, |v: u64| v,
                        step.load_timestamp + 1, next, step.store_message_view);
                    last_is_unique(pt, key.3, step.load_timestamp + 1);
                    transfer_owner(key, prior.hist(), stamps, prior_owners, idx, expected, next,
                        None, step.load_timestamp + 1, step.store_message_view);
                } else {
                    let actual = out->Err_0;
                    newer_failure(prior, before_view, &reads, &seen, |v: u64| v,
                        actual, step.load_timestamp, key.3, latest);
                    super::history::through_latest(prior.hist(), |v: u64| v, step.load_timestamp, latest);
                    let tracked reservation = outcome.tracked_unwrap_err();
                    let tracked stamp = self.sample_held(&word_token, &reservation,
                        seen.predecessor());
                    let tracked observed = record_read(prior, &mut reads, |v: u64| v,
                        step.load_timestamp, actual);
                    let tracked observed = observed.annotate(stamp);
                    outcome = Err(reservation);
                    failure = Some(observed);
                    assert(self.knows(failure->0, actual, vs@));
                }
                state = (pt, (word_token, (word_stamps, (reads, owners))));
            }
        });
        (result, Tracked(outcome), Tracked(failure))
    }

    #[inline]
    pub(in crate::pool::size_class_pool::available_slots) fn read_with_view(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
    ) -> (out: (u64, Tracked<Seen<u64>>))
        requires self.wf(),
        ensures final(vs)@.contains(old(vs)@), self.knows(out.1@, out.0, final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let result;
        let tracked seen;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (pt, (word_token, (word_stamps, (mut reads, owners)))) = state;
            let (value, Ghost(ld)) = self.atomic.load(Ordering::Relaxed, Tracked(vs), Tracked(&pt));
            result = value;
            proof {
                seen = record_read(pt, &mut reads, |v: u64| v, ld.timestamp, value);
                assert(self.knows(seen, value, vs@));
                state = (pt, (word_token, (word_stamps, (reads, owners))));
            }
        });
        (result, Tracked(seen))
    }

    pub(in crate::pool::size_class_pool::available_slots) fn sample_with_tokens(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(held): Tracked<&Availability::reserved>,
        Tracked(earlier): Tracked<Option<&Availability::snapshots>>,
    ) -> (out: (u64, Tracked<Seen<u64>>, Ghost<CurrentWord>))
        requires
            self.wf(), held.instance_id() == self.identity(), held.count() == 1,
            earlier.is_some() ==> earlier.unwrap().instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            self.knows(out.1@, out.0, final(vs)@),
            out.1@.covered(self.identity(), self.slots()),
            out.1@.measured().words[self.word_index()] == (out.0, out.1@.count()),
            earlier.is_some() ==> out.1@.measured().follows(earlier.unwrap().element()),
            out.2@.index == self.word_index(),
            out.2@.bits == out.0,
            out.2@.time == out.1@.time(),
            out.2@.point.loc() == self.location(),
            out.2@.point.hist().is_max_timestamp(out.2@.time),
            out.2@.point.hist().value(out.2@.time) == out.0,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let result;
        let tracked seen;
        let ghost sample;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, (word_token, (word_stamps, (mut reads, owners)))) = state;
            let ghost stamps = word_stamps.value();
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (value, Ghost(step)) =
                self.atomic.fetch_or(0, Ordering::Relaxed, Tracked(vs), Tracked(&mut pt));
            result = value;
            proof {
                assert(value | 0u64 == value) by (bit_vector);
                advance(prior, pt, key.3, latest, value, value, step);
                sample = CurrentWord { index: key.2, bits: value, time: latest, point: prior };
                assert(prior.hist().is_max_timestamp(latest));
                let tracked recorded = record_read(prior, &mut reads, |v: u64| v, latest, value);
                seen = recorded.annotate(self.sample_held(&word_token, held, earlier));
                assert(self.knows(seen, value, vs@));
                extend_read_log(prior.hist(), pt.hist(), reads, |v: u64| v,
                    step.load_timestamp + 1, value, step.store_message_view);
                extend_returns(prior.hist(), pt.hist(), key.3, latest, stamps,
                    value, value, step.store_message_view, None);
                last_is_unique(pt, key.3, step.load_timestamp + 1);
                state = (pt, (word_token, (word_stamps, (reads, owners))));
            }
        });
        (result, Tracked(seen), Ghost(sample))
    }

    pub(in crate::pool::size_class_pool::available_slots) fn publish_return(
        &self,
        idx: u32,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(returning): Tracked<SlotCheckout>,
    ) -> (out: (Tracked<Availability::pending_credit_multiset>, Tracked<SlotPublication>))
        requires
            self.wf(),
            word_of(idx as nat) == self.word_index(),
            returning.lease.instance_id() == self.identity(),
            returning.lease.element() == idx as nat,
            vs@.contains(returning.lease.released_view()),
            idx < self.slots(),
            returning.lease.value_owner().valid(self.value_locations()[idx as int]),
            returning.lease.value_owner().seen(vs@),
            owns_write(self.link_directory(), idx as nat, returning.link, vs@),
            returning.link.payload.is_none(),
            returning.actors.matches(self.slot_actor_id(), ActorPhase::Returning(idx)),
        ensures
            final(vs)@.contains(old(vs)@),
            out.0@.instance_id() == self.identity(),
            out.0@.multiset() == Multiset::singleton(idx as nat),
            out.1@.instance_id() == self.identity(),
            out.1@.element().0 == idx,
            out.1@.element().1.1.contains(old(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked SlotCheckout { lease: slot, link, actors } = returning;
        let ghost owner_view = vs@;
        let bit = (idx & 63) as u64;
        proof {
            assert(idx & 63u32 == idx % 64u32) by (bit_vector);
            assert(bit == bit_of(idx as nat));
        }
        let mask = 1u64 << bit;
        let tracked returned;
        let tracked publication;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, (word_token, (word_stamps, (reads, mut owners)))) = state;
            let ghost stamps = word_stamps.value();
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (_value, Ghost(step)) =
                self.atomic.fetch_or(mask, Ordering::Release, Tracked(vs), Tracked(&mut pt));
            proof {
                advance(prior, pt, key.3, latest, _value, _value | mask, step);
                assert(step.store_message_view.contains(owner_view));
                let published = step.load_timestamp + 1;
                let message = (published, step.store_message_view);
                self.instance.borrow().owned_bit_is_clear(idx as nat, _value, word_token.value().1, slot.claim.token.value(), &slot.claim.token, &word_token);
                self.instance.borrow().owned_stamp(idx as nat, slot.claim.token.value(), stamps, &slot.claim.token, &word_stamps);
                if stamps.dom().contains(bit) {
                    let previous = stamps[bit];
                    assert(latest_return(prior.hist(), key.3, bit, stamp_time(stamps, bit, key.3)));
                    assert(prior.hist().contains_timestamp(previous.0));
                    assert(prior.hist().get(previous.0).is_some());
                    assert(prior.hist().get(latest).is_some());
                    assert(step.load_message_view.contains(previous.1));
                    ThreadView::contains_trans(step.store_message_view, step.load_message_view, previous.1);
                    assert(covers(Some(message), previous));
                }
                let tracked (Tracked(updated), Tracked(credit), Tracked(returned_stamps), Tracked(receipt)) =
                    self.instance.borrow().publish_return(idx as nat, _value, word_token.value().1, stamps, message,
                        slot.claim.token, word_token, word_stamps);
                returned = credit;
                publication = receipt;
                last_is_unique(pt, key.3, published);
                let after = _value | mask;
                assert forall|other: u64| other < 64 implies
                    (#[trigger] is_free(after, other) && !is_free(_value, other)) == (other == bit) by {
                    assert((is_free(after, other) && !is_free(_value, other)) == (other == bit)) by (bit_vector)
                        requires after == _value | (1u64 << bit), other < 64, bit < 64,
                            !is_free(_value, bit);
                }
                assert(rise(pt.hist(), published, bit));
                extend_returns(prior.hist(), pt.hist(), key.3, latest, stamps,
                    _value, after, step.store_message_view, Some(bit));
                extend_read_log(prior.hist(), pt.hist(), reads, |v: u64| v,
                    published, _value | mask, step.store_message_view);
                let tracked SlotActors { actor, raw } = actors;
                let tracked actor = self.catalog.borrow().recycle(actor.key(), idx, actor, &raw);
                let tracked custody = SlotCustody { word: slot.word, link, actors: SlotActors { actor, raw } };
                custody.seen_after(key.5[idx as int], key.7.0, key.7.1, idx as nat, owner_view, step.store_message_view);
                transfer_owner(key, prior.hist(), stamps, owners.value(), idx as nat, _value, after,
                    Some(custody), published, step.store_message_view);
                assert(!owners.value().dom().contains(idx as nat));
                self.slot_storage.borrow().put(idx as nat, custody, &mut owners, custody);
                state = (pt, (updated, (returned_stamps, (reads, owners))));
            }
        });
        (Tracked(returned), Tracked(publication))
    }

}

} // verus!
