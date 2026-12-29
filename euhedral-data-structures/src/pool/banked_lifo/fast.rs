// verus: proven
//! Transfers of the active bank's permit at the tagged head.

#[cfg(verus_keep_ghost)]
use super::banks::{selectors, turns};
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::MetadataKey;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

use super::gate::{BankGate, BankReader};
use super::tagged::TaggedHead;
#[cfg(verus_keep_ghost)]
use super::tagged::{bank_of, cohort_encoding, in_range, tag, valid_step};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{
    ChainEdit, ChainEditResult, LinkDirectory, OwnedChain, publication_in, top,
};
#[cfg(verus_keep_ghost)]
use super::trusted::gate_model::{Activation, BankSwitch, Closure, HeadLoss};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{DependentRead, MarkObservation, TaggedMutation};
#[cfg(verus_keep_ghost)]
use super::word::{CLOSED, END};
use super::word::{COHORT, FROZEN, advance_tag, cursor};

#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{EpochRegistration, pristine};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::PendingEpoch;
#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::{
    InitialHeadActors, RosterInvariant, RosterStartup, fresh_permits,
};
#[cfg(verus_keep_ghost)]
use super::trusted::tagged_actors::{TaggedActorEdit, TaggedActorEffect};
#[cfg(verus_keep_ghost)]
use super::trusted::{SlotActorCatalog, SlotActorPermits};

verus! {

broadcast use group_thread_view_axioms;

pub(super) struct FastHead {
    pub(super) tagged: TaggedHead,
    pub(super) banks: [BankGate; 2],
}

impl FastHead {
    pub(super) open spec fn uses_roster(&self, authority: RosterInvariant) -> bool {
        authority.constant() == (self.tagged.actor_registration().0, self.capacity())
            && authority.namespace() != self.tagged.namespace()
    }

    pub(super) open spec fn wf(&self) -> bool {
        &&& self.tagged.wf()
        &&& self.banks[0].wf()
        &&& self.banks[1].wf()
        &&& !self.banks[0].reserved() && !self.banks[1].reserved()
        &&& self.banks[0].catalog() == Some((self.tagged.actor_registration().0, self.capacity()))
        &&& self.banks[1].catalog() == Some((self.tagged.actor_registration().0, self.capacity()))
        &&& self.tagged.banks() == (self.banks[0].id(), self.banks[1].id())
        &&& forall|bank: int| 0 <= bank < 2 ==>
            (#[trigger] self.banks[bank].head_identity()) == (self.tagged.loc(), self.tagged.history_id(), bank as u32)
    }

    pub(super) open spec fn ready_for_pop(
        &self, reader: &BankReader<'_>, word: u64, stamp: MarkObservation,
    ) -> bool {
        &&& reader.wf()
        &&& tag(word) < FROZEN
        &&& in_range(word, self.capacity())
        &&& tag(word) & 1 == reader.bank_id()
        &&& reader.identity() == self.banks[reader.bank_id() as int].id()
        &&& reader.namespace() == self.banks[reader.bank_id() as int].namespace()
        &&& stamp.instance_id() == self.tagged.history_id()
        &&& stamp.element().1.word == word
        &&& publication_in(self.tagged.directory(), word as u32, stamp.element().1.successor)
        &&& stamp.element().1.generation == Some(reader.generation())
    }

    pub(super) open spec fn capacity(&self) -> u32 {
        self.tagged.capacity()
    }

    pub(super) closed spec fn namespaces(&self) -> Seq<int> {
        seq![self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace()]
    }

    pub(super) proof fn project_cohort_namespace(&self)
        ensures self.tagged.namespace() == self.namespaces()[0],
    {}
}

} // verus!

#[verus_verify]
impl FastHead {
    #[verus_spec(head =>
        with Ghost(registry): Ghost<(InstanceId, Map<nat, MetadataKey>)>, Ghost(capacity): Ghost<u32>, Ghost(ns): Ghost<(int, int, int)>,
            Ghost(directory): Ghost<LinkDirectory>, Ghost(inline): Ghost<EpochRegistration>, Ghost(backing): Ghost<InstanceId>, Ghost(debt): Ghost<InstanceId>, Ghost(epochs): Ghost<Map<nat, MetadataKey>>,
            Tracked(pending): Tracked<PendingEpoch>, Tracked(chain): Tracked<OwnedChain>, Tracked(initial_view): Tracked<ViewSeen>,
            Ghost(ordinal): Ghost<nat>, Tracked(catalog): Tracked<&SlotActorCatalog>,
            Tracked(rosters): Tracked<&mut RosterStartup>, Tracked(actors): Tracked<Option<SlotActorPermits>>,
            Ghost(attachment): Ghost<Option<InstanceId>>
            -> initialized: Tracked<(ViewSeen, Ghost<InitialHeadActors>)>
        requires
            slot < capacity || slot == END,
            cohort_encoding(capacity).wf(),
            chain.valid(directory, initial_view@),
            chain.attached(attachment, ordinal, initial_view@),
            forall|slot: nat| #[trigger] directory.dom().contains(slot) ==> slot < capacity,
            inline.registered(pending), pristine(pending), inline.identity.birth.is_none(), pending.covered(backing),
            inline.domain == (directory, capacity),
            top(chain.order) == slot,
            catalog.capacity() == capacity, old(rosters).catalog() == catalog.id(), old(rosters).unbound(),
            old(rosters).pending().contains(ordinal), actors.is_some() ==> fresh_permits(*catalog, actors.unwrap()),
            actors.is_some() ==> ordinal == 0,
            chain.order.len() == if actors.is_some() { capacity as nat } else { 0nat },
        ensures
            head.wf(), head.tagged.record_registry() == registry.0, head.tagged.registered_records() == registry.1,
            head.capacity() == capacity, head.tagged.backing_id() == backing, head.tagged.debt_id() == debt,
            head.tagged.registered_epochs() == epochs,
            head.namespaces() === seq![ns.0, ns.1, ns.2],
            head.tagged.directory() == directory, head.tagged.inline_registration() == inline,
            head.tagged.initial_chain() == chain,
            initialized@.0@.contains(initial_view@),
            final(rosters).unbound(), final(rosters).catalog() == catalog.id(),
            final(rosters).pending() == old(rosters).pending().remove(ordinal),
            final(rosters).access_state().order(ordinal) == chain.order,
            old(rosters).access_state().advanced(final(rosters).access_state(), ordinal,
                if actors.is_some() { catalog.capacity() as int } else { 0int }),
            initialized@.1@.bound(catalog.id(), ordinal, head.tagged.history_id(), chain.order.len()),
            head.tagged.actor_registration() == (catalog.id(), ordinal),
            head.tagged.attachment() == attachment,
            initialized@.1@.members() == if actors.is_some() { Set::<nat>::range(0, capacity as nat) } else { Set::<nat>::empty() },
    )]
    pub(super) fn new(slot: u32) -> Self {
        proof_decl! { let tracked started; }
        let atomic = {
            proof_with! { Ghost(capacity), Ghost(directory), Tracked(chain), Tracked(initial_view) => Tracked(started) }
            TaggedHead::start(slot)
        };
        proof_decl! {
            let tracked (head_init, initialized) = started;
            chain.preserve_attached(attachment, ordinal, initial_view@, head_init.point.hist().thread_view(head_init.time));
            let ghost identity = (atomic.0.loc(), head_init.identity());
            let tracked roster = rosters.install(catalog, ordinal, identity.1, actors, chain.order);
            range_set_properties(0nat, capacity as nat);
            let tracked initial_actors = InitialHeadActors::new(catalog, ordinal, identity.1, roster.0, roster.1, roster.2, roster.3);
            let ghost initial_roster = initial_actors;
            let tracked initial;
            let tracked unused;
        }
        let zero = {
            proof_with! { Ghost(ns.1), Ghost((identity.0, identity.1, 0u32)), Ghost(false), Ghost(Some((catalog.id(), capacity))) => Tracked(initial) }
            BankGate::new(false)
        };
        let one = {
            proof_with! { Ghost(ns.2), Ghost((identity.0, identity.1, 1u32)), Ghost(false), Ghost(Some((catalog.id(), capacity))) => Tracked(unused) }
            BankGate::new(true)
        };
        proof_decl! {
            let tracked activation = initial.0.tracked_unwrap();
            let tracked models = (zero.model(), one.model());
        }
        let tagged = {
            proof_with! { Ghost(registry), Ghost(ns.0), Ghost(capacity), Ghost(inline), Ghost(backing), Ghost(debt), Ghost(epochs), Tracked(pending), Tracked(head_init), Tracked(models), Tracked(activation), Ghost(catalog.id()), Ghost(ordinal), Tracked(initial_actors), Ghost(attachment) }
            TaggedHead::finish(atomic)
        };
        proof_with! { |= Tracked((initialized, Ghost(initial_roster))) }
        Self {
            tagged,
            banks: [zero, one],
        }
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(earlier): Tracked<&MarkObservation> -> stamp: Tracked<MarkObservation>
        requires
            self.wf(),
            self.tagged.selected(earlier.element().1.word, *earlier, old(vs)@),
            _reader.wf(),
            _reader.bank_id() < 2,
            _reader.identity() == self.banks[_reader.bank_id() as int].id(),
            _reader.head_identity() == self.banks[_reader.bank_id() as int].head_identity(),
            _reader.retired().is_some() ==> _reader.retired().unwrap().seen(old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            in_range(word, self.capacity()),
            self.tagged.observes(word, stamp@, final(vs)@),
            self.tagged.selected(word, stamp@, final(vs)@),
            earlier.element().0 <= stamp@.element().0,
            turns::follows(earlier.element().1, stamp@.element().1),
            word != earlier.element().1.word ==> earlier.element().0 < stamp@.element().0,
            tag(word) < FROZEN && tag(word) & 1 == _reader.bank_id() ==>
                stamp@.element().1.generation == Some(_reader.generation()),
        opens_invariants [self.tagged.namespace()]
        no_unwind
    )]
    pub(super) fn load_for_reader(&self, _reader: &BankReader<'_>) -> u64 {
        proof_decl! {
            let tracked guard = _reader.read_guard();
            let tracked receipt;
        }
        proof! {
            let bank = _reader.bank_id() as int;
            assert(self.banks[bank].head_identity() == (self.tagged.loc(), self.tagged.history_id(), guard.bank));
            assert(guard.lease.instance_id() == if guard.bank == 0 { self.tagged.banks().0 } else { self.tagged.banks().1 });
            assert(self.tagged.valid_guard(guard, vs@));
        }
        let word = {
            proof_with! { Tracked(vs), Tracked(Some(guard)), Tracked(Some(earlier)) => Tracked(receipt) }
            self.tagged.load()
        };
        proof_decl! { let tracked stamp = receipt.1; }
        proof_with! { |= Tracked(stamp) }
        word
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(earlier): Tracked<&MarkObservation>,
            Tracked(credit): Tracked<super::trusted::GateGrant> -> switch: Tracked<BankSwitch>
        requires self.wf(), tag(frozen) == FROZEN, in_range(frozen, self.capacity()),
            credit.instance_id() == self.tagged.actor_registration().0, credit.count() == 2,
            self.tagged.selected(frozen, *earlier, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            switch@.replaced(self.tagged.loc(), self.tagged.history_id(), frozen, old(vs)@, final(vs)@),
            self.switched(*earlier, switch@, final(vs)@),
            switch@.ordered(),
            switch@.published_generation(),
            switch@.won.is_some() ==> switch@.won.unwrap().published.element().1.word as u32 == frozen as u32,
            switch@.banked(self.banks[0].loc(), self.banks[1].loc(), old(vs)@, final(vs)@),
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the receipt is attached to the tail expression"
    )]
    pub(super) fn change_bank(&self, frozen: u64) {
        proof_decl! { let tracked mut second_fee = credit; let tracked first_fee = second_fee.split(1); }
        proof_decl! { let ghost invoked = vs@; let tracked first; let tracked second; let tracked fallback; }
        let claimed = {
            proof_with! { Tracked(&mut *vs), Tracked(earlier), Tracked(first_fee) => Tracked(first) }
            self.activate_bank(frozen, 0)
        };
        if claimed {
            return {
                proof_with! { |= Tracked(first) }
                ()
            };
        }
        proof_decl! { let ghost middle = vs@; self.tagged.carry_selection(frozen, *earlier, invoked, middle); }
        let claimed = {
            proof_with! { Tracked(&mut *vs), Tracked(earlier), Tracked(second_fee) => Tracked(second) }
            self.activate_bank(frozen, 1)
        };
        if claimed {
            proof! {
                ThreadView::contains_refl(invoked);
                ThreadView::contains_refl(vs@);
                second.extend_head(self.tagged.loc(), self.tagged.history_id(), frozen, middle, vs@, invoked, vs@);
                second.extend_gate(self.banks[1].loc(), middle, vs@, invoked, vs@);
                first.refused.unwrap().extend(self.banks[0].loc(), invoked, middle, invoked, vs@);
            }
            proof_decl! {
                let tracked joined = BankSwitch {
                    reached: second.reached, won: second.won, lost: second.lost, closed: second.closed, refused: second.refused,
                    reopening: second.reopening, earlier_refusal: first.refused,
                };
            }
            return {
                proof_with! { |= Tracked(joined) }
                ()
            };
        }
        proof_decl! { let ghost last = vs@; self.tagged.carry_selection(frozen, *earlier, middle, last); }
        proof_with! { Tracked(&mut *vs), Tracked(earlier) => Tracked(fallback) }
        self.use_fallback(frozen);
        proof! {
            ThreadView::contains_refl(invoked);
            ThreadView::contains_refl(vs@);
            ThreadView::contains_trans(vs@, last, middle);
            fallback.extend_head(self.tagged.loc(), self.tagged.history_id(), frozen, last, vs@, invoked, vs@);
            second.refused.unwrap().extend(self.banks[1].loc(), middle, last, invoked, vs@);
            first.refused.unwrap().extend(self.banks[0].loc(), invoked, middle, invoked, vs@);
        }
        proof_decl! {
            let tracked joined = BankSwitch {
                reached: fallback.reached, won: fallback.won, lost: fallback.lost, closed: fallback.closed, refused: second.refused,
                reopening: None, earlier_refusal: first.refused,
            };
        }
        proof_with! { |= Tracked(joined) }
        ()
    }

    #[inline]
    #[verus_spec(claimed =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(earlier): Tracked<&MarkObservation>,
            Tracked(credit): Tracked<super::trusted::GateGrant> -> switch: Tracked<BankSwitch>
        requires self.wf(), bank < 2, tag(frozen) == FROZEN, in_range(frozen, self.capacity()),
            credit.instance_id() == self.tagged.actor_registration().0, credit.count() == 1,
            self.tagged.selected(frozen, *earlier, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            claimed == switch@.refused.is_none(),
            claimed == switch@.reopening.is_some(),
            switch@.earlier_refusal.is_none(),
            switch@.at_gate(self.banks[bank as int].loc(), old(vs)@, final(vs)@),
            switch@.ordered(),
            switch@.published_generation(),
            claimed ==> switch@.replaced(self.tagged.loc(), self.tagged.history_id(), frozen, old(vs)@, final(vs)@),
            claimed ==> self.switched(*earlier, switch@, final(vs)@),
            claimed ==> switch@.won.is_some() ==> {
                let word = switch@.won.unwrap().published.element().1.word;
                word as u32 == frozen as u32 && tag(word) == bank as u32
            },
            claimed ==> (switch@.closed.is_some() <==> switch@.lost.is_some()),
            switch@.refused.is_some() ==> switch@.refused.unwrap().word != CLOSED,
            !claimed ==> switch@.won.is_none() && switch@.lost.is_none() && switch@.closed.is_none(),
        opens_invariants [self.tagged.namespace(), self.banks[bank as int].namespace()]
        no_unwind
    )]
    fn activate_bank(&self, frozen: u64, bank: usize) -> bool {
        let gate = &self.banks[bank];
        proof_decl! { let tracked outcome; let ghost invoked = vs@; }
        let opened = {
            proof_with! { Tracked(&mut *vs), Tracked(credit) => Tracked(outcome) }
            gate.try_reopen()
        };
        let Ok(_) = opened else {
            proof_decl! {
                let tracked (_reopened, refusal) = outcome;
                let tracked switch = BankSwitch {
                    reached: None, won: None, lost: None, closed: None, refused: refusal, reopening: None, earlier_refusal: None,
                };
            }
            return {
                proof_with! { |= Tracked(switch) }
                false
            };
        };
        let proposed = cursor(frozen as u32, bank as u32);
        proof_decl! {
            let tracked (reopened, _refusal) = outcome;
            let tracked opened = reopened.tracked_unwrap();
            let ghost opening = opened.step;
            let tracked permit = Some(opened.activation);
            let ghost reopened_view = vs@;
            self.tagged.carry_selection(frozen, *earlier, invoked, reopened_view);
        }
        proof! {
            let proposed_tag = tag(proposed);
            assert(proposed_tag & 1 == proposed_tag) by (bit_vector)
                requires proposed_tag <= 1,;
            assert(bank_of(self.tagged.banks(), proposed) == gate.id());
            assert(valid_step(self.tagged.banks(), frozen, proposed, permit));
        }
        proof_decl! { let tracked receipt; }
        let result = {
            proof_with! { Tracked(&mut *vs), Tracked(permit), Tracked(None), Tracked(ChainEdit::Preserve), Tracked(TaggedActorEdit::unchanged()), Tracked(earlier) => Tracked(receipt) }
            self.tagged.replace(frozen, proposed)
        };
        proof_decl! {
            let ghost seen = receipt.0@;
            let ghost replaced_view = vs@;
        }
        let Err(_) = result else {
            proof! {
                let slot = frozen as u32;
                let bank_tag = bank as u32;
                assert(proposed == (((bank_tag as u64) << 32) | slot as u64));
                assert(proposed as u32 == slot) by (bit_vector)
                    requires proposed == (((bank_tag as u64) << 32) | slot as u64),;
                assert(((proposed >> 32) as u32) == bank_tag) by (bit_vector)
                    requires proposed == (((bank_tag as u64) << 32) | slot as u64), bank_tag <= 1,;
                ThreadView::contains_refl(vs@);
                opening.publish_opening(receipt.4.unwrap(), invoked, reopened_view, vs@);
                receipt.4.unwrap().extend(self.tagged.loc(), self.tagged.history_id(), reopened_view, vs@, invoked, vs@);
                ThreadView::contains_refl(invoked);
                opening.extend(gate.loc(), invoked, reopened_view, invoked, vs@);
            }
            proof_decl! {
                let tracked switch = BankSwitch {
                    reached: Some(receipt.6), won: receipt.4, lost: None, closed: None, refused: None, reopening: Some(opening),
                    earlier_refusal: None,
                };
            }
            return {
                proof_with! { |= Tracked(switch) }
                true
            };
        };
        proof_decl! { let tracked permit = receipt.1.tracked_unwrap(); }
        proof_decl! { let tracked closure; }
        proof_with! { Tracked(vs), Tracked(permit), Tracked(None) => Tracked(closure) }
        gate.close();
        proof! {
            ThreadView::contains_refl(vs@);
            ThreadView::contains_trans(replaced_view, reopened_view, invoked);
            ThreadView::contains_trans(vs@, replaced_view, reopened_view);
            ThreadView::contains_refl(invoked);
            opening.extend(gate.loc(), invoked, reopened_view, invoked, vs@);
            ThreadView::contains_trans(closure.entered, replaced_view, reopened_view);
            ThreadView::contains_trans(closure.entered, reopened_view, opening.exited);
            closure.extend(gate.loc(), replaced_view, vs@, invoked, vs@);
            self.tagged.carry_selection(receipt.6.element().1.word, receipt.6, replaced_view, vs@);
        }
        proof_decl! {
            let tracked loss = HeadLoss {
                actual: result->Err_0, before: seen.0, after: seen.1, event: seen.2,
                entered: reopened_view, exited: replaced_view,
            };
            let tracked switch = BankSwitch {
                reached: Some(receipt.6), won: None, lost: Some(loss), closed: Some(closure), refused: None, reopening: Some(opening),
                earlier_refusal: None,
            };
        }
        proof_with! { |= Tracked(switch) }
        true
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(earlier): Tracked<&MarkObservation> -> switch: Tracked<BankSwitch>
        requires self.wf(), tag(expected) < COHORT, in_range(expected, self.capacity()),
            self.tagged.selected(expected, *earlier, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            switch@.replaced(self.tagged.loc(), self.tagged.history_id(), expected, old(vs)@, final(vs)@),
            self.switched(*earlier, switch@, final(vs)@),
            switch@.won.is_some() ==> {
                let word = switch@.won.unwrap().published.element().1.word;
                word as u32 == expected as u32 && tag(word) == COHORT
            },
            switch@.closed.is_none() && switch@.refused.is_none(),
            switch@.reopening.is_none() && switch@.earlier_refusal.is_none(),
        opens_invariants [self.tagged.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the receipt is attached to the tail expression"
    )]
    pub(super) fn use_fallback(&self, expected: u64) {
        let proposed = cursor(expected as u32, COHORT);
        proof_decl! {
            let tracked permit: Option<Activation> = None;
            let tracked receipt;
            let ghost invoked = vs@;
        }
        let _result = {
            proof_with! { Tracked(&mut *vs), Tracked(permit), Tracked(None), Tracked(ChainEdit::Preserve), Tracked(TaggedActorEdit::unchanged()), Tracked(earlier) => Tracked(receipt) }
            self.tagged.replace(expected, proposed)
        };
        proof! {
            let slot = expected as u32;
            let cohort = COHORT;
            assert(proposed == (((cohort as u64) << 32) | slot as u64));
            assert(proposed as u32 == slot) by (bit_vector)
                requires proposed == (((cohort as u64) << 32) | slot as u64),;
            assert(((proposed >> 32) as u32) == cohort) by (bit_vector)
                requires proposed == (((cohort as u64) << 32) | slot as u64),;
            ThreadView::contains_refl(invoked);
            ThreadView::contains_refl(vs@);
        }
        proof_decl! {
            let ghost seen = receipt.0@;
            let tracked loss = HeadLoss {
                actual: if _result.is_err() { _result->Err_0 } else { 0 },
                before: seen.0, after: seen.1, event: seen.2, entered: invoked, exited: vs@,
            };
            let tracked switch = if _result.is_ok() {
                BankSwitch {
                    reached: Some(receipt.6), won: receipt.4, lost: None, closed: None, refused: None, reopening: None, earlier_refusal: None,
                }
            } else {
                BankSwitch {
                    reached: Some(receipt.6), won: None, lost: Some(loss), closed: None, refused: None, reopening: None, earlier_refusal: None,
                }
            };
        }
        proof_with! { |= Tracked(switch) }
        ()
    }

    #[inline]
    #[verus_spec(changed =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(dependency): Tracked<Option<DependentRead<'_>>>,
            Tracked(edit): Tracked<ChainEdit>, Tracked(actor_edit): Tracked<TaggedActorEdit<'_>>, Tracked(earlier): Tracked<&MarkObservation>
            -> replaced: Tracked<(Option<TaggedMutation>, ChainEditResult, TaggedActorEffect, Option<Closure>, Ghost<Option<super::banks::readers::Miss>>, MarkObservation)>
        requires
            self.wf(), tag(expected) < FROZEN, slot == END || slot < self.capacity(),
            !matches!(edit, ChainEdit::Preserve),
            matches!(edit, ChainEdit::Detach) ==> expected as u32 != END,
            self.tagged.selected(expected, *earlier, old(vs)@),
            actor_edit.accepts(edit, self.tagged.actor_registration().0, self.capacity(), self.tagged.namespace(), slot),
            dependency.is_some() ==> self.tagged.valid_dependency(expected, dependency.unwrap()),
            edit.valid(self.tagged.directory(), old(vs)@, expected as u32, slot,
                if dependency.is_some() { dependency.unwrap().observation.element().1.successor } else { None }),
            match edit {
                ChainEdit::Push(owner) => owner.attached_to(
                    self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, old(vs)@),
                _ => true,
            },
        ensures
            final(vs)@.contains(old(vs)@),
            changed == replaced@.0.is_some(),
            self.tagged.selected(replaced@.5.element().1.word, replaced@.5, final(vs)@),
            selectors::authentic(replaced@.5.element().1, self.tagged.loc()),
            turns::rank(earlier.element().1) < turns::rank(replaced@.5.element().1),
            changed ==> replaced@.5 == replaced@.0.unwrap().published,
            !changed ==> {
                let (actual, loss) = replaced@.4@.unwrap();
                &&& loss.entered == old(vs)@ && loss.exited == final(vs)@
                &&& loss.observed(self.tagged.loc(), (earlier.element().0, expected), actual)
                &&& replaced@.4@.is_some() && actual.1 != expected
                &&& earlier.element().0 < actual.0
                &&& replaced@.5.element().0 == actual.0 && replaced@.5.element().1.word == actual.1
                &&& super::banks::readers::observed(self.tagged.loc(), final(vs)@, actual.0)
            },
            replaced@.1.describes(edit, changed, expected as u32, self.tagged.directory(),
                if changed { replaced@.0.unwrap().event.store_message_view } else { final(vs)@ }),
            changed ==> (match edit {
                ChainEdit::Pop(_, _) => replaced@.1.owner.unwrap().attached_to(
                    self.tagged.attachment(), expected as u32 as nat, self.tagged.actor_registration().1,
                    replaced@.0.unwrap().event.store_message_view),
                ChainEdit::Detach => replaced@.1.chain.unwrap().attached(
                    self.tagged.attachment(), self.tagged.actor_registration().1,
                    replaced@.0.unwrap().event.store_message_view),
                _ => true,
            }),
            !changed ==> replaced@.2.single == actor_edit.incoming && replaced@.2.batch.is_none()
                && replaced@.2.access == actor_edit.access,
            replaced@.3.is_some() == (changed && tag(expected) >= FROZEN - 2),
            replaced@.3.is_some() ==> replaced@.3.unwrap().during(
                self.banks[(tag(expected) & 1) as int].loc(), old(vs)@, final(vs)@),
            replaced@.3.is_some() ==> replaced@.0.unwrap().published.element().1.retirement
                == Some((tag(expected) & 1, replaced@.3.unwrap().generation)),
            changed ==> {
                let mutation = replaced@.0.unwrap();
                &&& matches!(edit, ChainEdit::Push(_)) ==> actor_edit.access.unwrap().installed(
                    replaced@.2.access.unwrap(), self.tagged.actor_registration().1, slot)
                &&& replaced@.2.describes(edit, self.tagged.actor_registration().0, self.capacity(),
                    self.tagged.actor_registration().1, self.tagged.history_id(), mutation.event.load_timestamp + 1,
                    expected as u32, if replaced@.1.chain.is_some() { replaced@.1.chain.unwrap().order } else { Seq::empty() },
                    actor_edit.access)
                &&& mutation.during(self.tagged.loc(), self.tagged.history_id(), old(vs)@, final(vs)@)
                &&& mutation.previous.element().1.word == expected
                &&& mutation.published.element().1.word as u32 == slot
                &&& dependency.is_some() ==> mutation.previous.element().1 == dependency.unwrap().observation.element().1
                &&& (match edit {
                    ChainEdit::Push(owner) => mutation.published.element().1.successor == Some(owner.publication()),
                    _ => true,
                })
            },
        opens_invariants iset![self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace()].union(actor_edit.namespaces())
        no_unwind
    )]
    pub(super) fn advance(&self, expected: u64, slot: u32) -> bool {
        let previous = (expected >> 32) as u32;
        let next = advance_tag(previous);
        let proposed = cursor(slot, next);
        proof_decl! { let tracked permit: Option<Activation> = None; let ghost caller = vs@; }
        proof_decl! { let tracked receipt; }
        let result = {
            proof_with! { Tracked(&mut *vs), Tracked(permit), Tracked(dependency), Tracked(edit), Tracked(actor_edit), Tracked(earlier) => Tracked(receipt) }
            self.tagged.replace(expected, proposed)
        };
        let Ok(_) = result else {
            proof_decl! {
                let ghost actual = (receipt.0@.2.load_timestamp, result.unwrap_err());
                assert(receipt.0@.0.get_timestamp(vs@).is_some());
                let ghost loss = HeadLoss {
                    actual: result.unwrap_err(), before: receipt.0@.0, after: receipt.0@.1,
                    event: receipt.0@.2, entered: caller, exited: vs@,
                };
                assert(loss.observed(self.tagged.loc(), (earlier.element().0, expected), actual)) by {
                    reveal(HeadLoss::observed);
                    ThreadView::contains_refl(caller);
                    ThreadView::contains_refl(vs@);
                }
                let tracked finished = (None, receipt.3, receipt.5, None, Ghost(Some((actual, loss))), receipt.6);
            }
            return {
                proof_with! { |= Tracked(finished) }
                false
            };
        };
        proof_decl! {
            reveal(TaggedActorEffect::committed);
            let tracked mutation = receipt.4.tracked_unwrap();
            let ghost changed_view = vs@;
            let tracked mut closed: Option<Closure> = None;
        }
        if next == FROZEN {
            let bank = (previous & 1) as usize;
            proof! {
                assert(bank < 2) by (bit_vector) requires bank == (previous & 1) as usize,;
            }
            let gate = &self.banks[bank];
            proof_decl! { let tracked permit = receipt.1.tracked_unwrap(); }
            proof! {
                assert(bank_of(self.tagged.banks(), expected) == gate.id());
            }
            proof_decl! { let tracked closure; }
            proof_with! { Tracked(vs), Tracked(permit), Tracked(receipt.2) => Tracked(closure) }
            gate.close();
            proof! {
                ThreadView::contains_refl(vs@);
                closure.extend(gate.loc(), changed_view, vs@, caller, vs@);
                self.tagged.carry_selection(receipt.6.element().1.word, receipt.6, changed_view, vs@);
                closed = Some(closure);
            }
        }
        proof! { mutation.extend(self.tagged.loc(), self.tagged.history_id(), caller, changed_view, caller, vs@); }
        proof_decl! { let tracked finished = (Some(mutation), receipt.3, receipt.5, closed, Ghost(None), receipt.6); }
        proof_with! { |= Tracked(finished) }
        true
    }
}
