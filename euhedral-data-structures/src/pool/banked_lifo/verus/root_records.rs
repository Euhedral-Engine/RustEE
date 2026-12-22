// verus: proven
//! Publication rights for records installed as the cohort root.

use super::{RawActorRight, SlotActor, UniqueKeyValueToken};
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData, update_fail, update_success};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::encoding::{Encoding, FIRST_EPOCH};
use super::super::references::ReferenceCount;
use super::super::tagged::census::CohortCensus;
use super::super::tagged::{EpochDeparture, TaggedHead, cohort_encoding};
use super::super::word::{END, UNINITIALIZED};
use super::super::{BankedLifo, LifoHead};
use super::active_chain::{EpochRegistration, root_epoch};
use super::backings::{
    BackingInvariant, BackingPred, BackingState, ChargeTicket, MemberHandle, MemberMode, RootHold,
};
use super::chain::{LinkDirectory, publication_in};
use super::debt_calls::{DebtCommitted, DebtCustody, DebtInstall, DebtInvariant, DebtOrigin};
use super::epoch_word::EpochAdoption;
use super::id_model::IdRelease;
use super::inventory::{WordObservation, bitmap_inventory};
use super::link_model::{LinkOwner, LinkPublication};
use super::metadata::MetadataKey;
use super::pending::BackedPop;
use super::refs_history::{PinUpdate, RawRecordPin};
use super::refs_model::{
    DebtDraft, EscrowRight, RawRetainer, RecordDecrement, RecordPublication, ReferenceUnits,
    RootPublication,
};
use super::rejected_records::RejectedHandoff;
use super::startup::RecordAllocation;

euhedral_weak_memory::objective_tokens!(cohort_roots {
    Instance,
    state,
    messages,
    adopted
});

verus! {

broadcast use group_thread_view_axioms;

pub type PublicationKey = (InstanceId, nat);

pub type CohortTip = (u32, Option<LinkPublication>);

pub ghost struct RootClosure {
    pub epoch: EpochRegistration,
    pub tip: CohortTip,
    pub cut: u32,
    pub view: ThreadView,
}

pub(in crate::pool::banked_lifo) tracked struct CohortCas {
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
    pub tracked roots: Option<(cohort_roots::messages, cohort_roots::messages)>,
    pub tracked failed: Option<cohort_roots::messages>,
    pub tracked prior_debt: Option<DebtCommitted>,
}

pub(in crate::pool::banked_lifo) tracked struct CohortRemoval {
    pub tracked actor: Option<SlotActor>,
    pub tracked transferred_candidate: Option<RejectedHandoff>,
    pub tracked retired_candidate: Option<bitmap_inventory::samples>,
    pub ghost retainer: Option<RawRetainer>,
    pub tracked owner: Option<LinkOwner>,
    pub tracked retry: Option<(BackedPop, Option<ReferenceUnits>)>,
    pub tracked epoch_permit: Option<ChargeTicket>,
    pub tracked raw_permit: Option<RawActorRight>,
    pub tracked comparison: Option<CohortCas>,
    pub ghost allocation: RecordAllocation,
    pub tracked missed_words: Option<Map<nat, WordObservation>>,
    pub ghost allocation_views: (ThreadView, ThreadView),
    pub ghost proposed: Option<(PublicationKey, RecordPublication)>,
    pub ghost compared: Option<(ThreadView, ThreadView)>,
    pub ghost release: Option<(RecordDecrement, Option<(IdRelease, ThreadView)>)>,
}

pub(in crate::pool::banked_lifo) tracked struct CohortSample {
    pub tracked message: cohort_roots::messages,
    pub tracked stored: cohort_roots::messages,
    pub tracked debt: Option<DebtCommitted>,
    pub tracked census: Option<CohortCensus>,
    pub tracked departed: Option<EpochDeparture>,
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
}

pub(in crate::pool::banked_lifo) tracked struct ClearedRoot {
    pub tracked cas: CohortCas,
    pub ghost entered: ThreadView,
    pub ghost compared: ThreadView,
    pub ghost released: Option<(RecordDecrement, Option<(IdRelease, ThreadView)>)>,
}

impl ClearedRoot {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, expected: u64, id: usize,
        observed: CohortMessage, finished: ThreadView,
    ) -> bool {
        &&& finished.contains(self.compared) && self.compared.contains(self.entered)
        &&& self.cas.before.loc() == head.fast.tagged.cohort_loc()
        &&& self.cas.after.loc() == head.fast.tagged.cohort_loc()
        &&& self.cas.event.success_order == AcqRel
        &&& self.cas.event.failure_order == Some(Acquire) && self.cas.event.weak == Some(false)
        &&& if self.cas.roots.is_some() {
            let (prior, following) = self.cas.roots.unwrap();
            let successor = lifo.encoding.word(0, lifo.encoding.empty_id());
            &&& update_success(self.cas.before, self.cas.after, self.entered, self.compared,
                expected, successor, AcqRel, self.cas.event)
            &&& prior.instance_id() == head.fast.tagged.record_log_id()
            &&& following.instance_id() == prior.instance_id()
            &&& prior.key() == self.cas.event.load_timestamp && following.key() == prior.key() + 1
            &&& self.cas.before.hist().is_max_timestamp(prior.key())
            &&& self.cas.after.hist().is_max_timestamp(following.key())
            &&& prior.value().word == expected
            &&& prior.value().identity == observed.identity
            &&& prior.value().publication == observed.publication
            &&& prior.value().view == self.cas.event.load_message_view
            &&& following.value().view == self.cas.event.store_message_view
            &&& root_epoch(head.fast.tagged.inline_registration(), prior.value().publication)
                .cursor_visible(following.value().view)
            &&& following.value().word == successor
            &&& following.value().identity.is_none() && following.value().publication.is_none()
            &&& self.released.is_some() == (id != FIRST_EPOCH)
            &&& self.released.is_some() ==> {
                let (dec, vacancy) = self.released.unwrap();
                &&& dec.subject == (prior.value().identity.unwrap(), prior.value().publication.unwrap())
                &&& dec.witnessed(lifo.records@[id as int].ref_count(), 1, self.compared)
                &&& dec.before >= 1 && finished.contains(dec.view)
                &&& vacancy.is_some() == (dec.before == 1)
                &&& if vacancy.is_some() {
                    let (bit, entered) = vacancy.unwrap();
                    &&& entered.contains(dec.view)
                    &&& lifo.free_records.released(id, bit, entered, finished)
                } else {
                    finished == dec.view
                }
            }
        } else {
            &&& self.released.is_none() && finished == self.compared
            &&& self.cas.before == self.cas.after
            &&& {
                let actual = self.cas.before.hist().value(self.cas.event.load_timestamp);
                &&& actual != expected
                &&& update_fail(self.cas.before, self.cas.after, self.entered, finished,
                    actual, Acquire, self.cas.event)
            }
        }
    }
}

pub(in crate::pool::banked_lifo) tracked struct RootPinSource<'a> {
    pub tracked head: &'a TaggedHead,
    pub tracked initial: &'a CohortSample,
    pub tracked backing: &'a BackingInvariant,
    pub ghost pair: (u32, usize),
}

impl RootPinSource<'_> {
    pub(in crate::pool::banked_lifo) open spec fn ready(self, count: &ReferenceCount, view: ThreadView) -> bool {
        let encoding = cohort_encoding(self.head.capacity());
        let prior = self.initial.stored.value();
        &&& self.head.wf() && count.wf()
        &&& self.head.namespace() != count.namespace()
        &&& self.head.namespace() != self.backing.namespace()
        &&& count.namespace() != self.backing.namespace()
        &&& self.backing.constant().1 == self.head.backing_id()
        &&& self.initial.stored.instance_id() == self.head.record_log_id()
        &&& prior.publication.is_some() && prior.identity.is_some()
        &&& prior.publication.unwrap().binding.key == count.key()
        &&& prior.word != UNINITIALIZED && prior.word == encoding.word(self.pair.0, self.pair.1)
        &&& encoding.valid(self.pair.0, self.pair.1) && encoding.record_id(self.pair.1)
        &&& view.contains(prior.publication.unwrap().view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, count: &ReferenceCount, before: ThreadView, after: ThreadView)
        requires self.ready(count, before), after.contains(before),
        ensures self.ready(count, after),
    {}
}

pub(in crate::pool::banked_lifo) tracked struct RootZeroProgress {
    pub tracked later: cohort_roots::messages,
    pub ghost root: AtomicPointsTo<u64>,
    pub ghost zero: PinUpdate,
}

impl RootZeroProgress {
    pub(in crate::pool::banked_lifo) open spec fn conflicts(
        self, sampled: CohortSample, count: &ReferenceCount, root_loc: vstd::cell::CellId,
    ) -> bool {
        &&& self.zero.sampled(count.loc(), 0)
        &&& self.root.loc() == root_loc
        &&& self.root.hist().is_max_timestamp(self.later.key())
        &&& self.root.hist().get(self.later.key()) == Some((self.later.value().word, self.later.value().view))
        &&& self.root.hist().get(sampled.stored.key()) == Some((sampled.stored.value().word, sampled.stored.value().view))
        &&& self.later.instance_id() == sampled.stored.instance_id()
        &&& self.later.key() > sampled.stored.key()
        &&& (self.later.value().word != sampled.stored.value().word
            || self.later.value().identity != sampled.stored.value().identity
            || self.later.value().publication != sampled.stored.value().publication)
    }
}

pub(in crate::pool::banked_lifo) tracked struct CohortPin<'a> {
    pub tracked pin: Option<RawRecordPin<'a>>,
    pub tracked sample: Option<CohortSample>,
    pub ghost sampled: Option<(ThreadView, ThreadView)>,
    pub tracked idle: Option<RawActorRight>,
    pub ghost raw: Option<RawRecordPin<'a>>,
    pub ghost released: Option<(RecordDecrement, Option<(IdRelease, ThreadView)>)>,
    pub tracked zero: Option<RootZeroProgress>,
}

pub ghost struct CohortMessage {
    pub word: u64,
    pub view: ThreadView,
    pub identity: Option<PublicationKey>,
    pub publication: Option<RecordPublication>,
    pub tip: CohortTip,
    pub inline: bool,
    pub closure: Option<RootClosure>,
    pub debt: Option<DebtOrigin>,
}

pub open spec fn exact_debt(receipt: Option<DebtCommitted>, message: CohortMessage, registry: InstanceId) -> bool {
    &&& receipt.is_some() == message.debt.is_some()
    &&& receipt.is_some() ==> {
        let commit = receipt.unwrap();
        &&& Some(commit.value()) == message.debt
        &&& Some(commit.key()) == message.identity
        &&& commit.instance_id() == registry
    }
}

pub(in crate::pool::banked_lifo) open spec fn registered_epoch(
    record: RecordPublication, keys: Map<nat, MetadataKey>, inline: EpochRegistration,
) -> bool {
    let epoch = record.epoch;
    let index = epoch.index() as nat;
    if epoch.birth.is_some() {
        epoch.index() != FIRST_EPOCH && keys.dom().contains(index) && keys[index] == epoch.key
    } else {
        EpochRegistration::from_record(record) == inline
            && EpochRegistration::described_by(record)
            && epoch.index() == FIRST_EPOCH
    }
}

pub(in crate::pool::banked_lifo) open spec fn debt_on_head(
    origin: DebtOrigin, encoding: Encoding, keys: Map<nat, MetadataKey>, backing: InstanceId,
    epochs: Map<nat, MetadataKey>, inline: EpochRegistration,
) -> bool {
    &&& origin.install.encoding == encoding
    &&& origin.install.previous_origin.is_some() ==> {
        let previous = origin.install.previous_origin.unwrap().1;
        registered_publication(previous, keys) && previous.backed_by(backing) && registered_epoch(previous, epochs, inline)
    }
}

impl CohortMessage {
    pub open spec fn describes_debt(self, loc: vstd::cell::CellId) -> bool {
        &&& self.debt.is_some() == (self.publication.is_some() && has_predecessor(self.publication.unwrap()))
        &&& self.debt.is_some() ==> {
            let origin = self.debt.unwrap();
            &&& self.identity.is_some()
            &&& origin.candidate == self.publication.unwrap()
            &&& origin.install.before.loc() == loc && origin.install.after.loc() == loc
            &&& self.view.contains(origin.view)
            &&& origin.installed()
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn decoded(self, encoding: Encoding, registry: InstanceId) -> bool {
        exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == self.word && self.describes(encoding, registry, pair)
    }

    pub(in crate::pool::banked_lifo) open spec fn closure_describes(
        self, encoding: Encoding, inline: EpochRegistration, pair: (u32, usize),
    ) -> bool {
        &&& self.closure.is_some() == (pair.0 == 0 && pair.1 != encoding.empty_id())
        &&& self.closure.is_some() ==> {
            let closure = self.closure.unwrap();
            &&& closure.epoch == root_epoch(inline, self.publication)
            &&& closure.tip == self.tip
            &&& self.view.contains(closure.view)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn decoded_closure(
        self, encoding: Encoding, inline: EpochRegistration,
    ) -> bool {
        exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == self.word && self.closure_describes(encoding, inline, pair)
    }

    pub(in crate::pool::banked_lifo) proof fn decode_closure(
        &self, encoding: Encoding, inline: EpochRegistration, pair: (u32, usize),
    )
        requires encoding.wf(), self.decoded_closure(encoding, inline), encoding.valid(pair.0, pair.1),
            encoding.word(pair.0, pair.1) == self.word,
        ensures self.closure_describes(encoding, inline, pair),
    {
        let known = choose|known: (u32, usize)| encoding.valid(known.0, known.1)
            && #[trigger] encoding.word(known.0, known.1) == self.word && self.closure_describes(encoding, inline, known);
        encoding.same_word(pair, known);
    }

    pub(in crate::pool::banked_lifo) open spec fn tip_describes(
        self, encoding: Encoding, domain: (LinkDirectory, u32), pair: (u32, usize),
    ) -> bool {
        let (slot, publication) = self.tip;
        &&& if pair.1 == encoding.empty_id() {
            self.tip == (END, None)
        } else {
            &&& slot < domain.1
            &&& publication_in(domain.0, slot, publication)
            &&& publication.is_some() && publication.unwrap().seen(self.view)
            &&& publication.unwrap().witnessed()
        }
        &&& self.publication.is_some() ==> {
            let record = self.publication.unwrap();
            let written = record.fields.slot;
            &&& written.point.hist().contains_timestamp(written.last)
            &&& written.point.hist().value(written.last) == slot
            &&& EpochRegistration::described_by(record)
            &&& record.epoch_reset.domain == Some(domain)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn decoded_tip(
        self, encoding: Encoding, domain: (LinkDirectory, u32),
    ) -> bool {
        exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == self.word && self.tip_describes(encoding, domain, pair)
    }

    pub(in crate::pool::banked_lifo) proof fn decode_tip(
        &self, encoding: Encoding, domain: (LinkDirectory, u32), pair: (u32, usize),
    )
        requires encoding.wf(), self.decoded_tip(encoding, domain), encoding.valid(pair.0, pair.1),
            encoding.word(pair.0, pair.1) == self.word,
        ensures self.tip_describes(encoding, domain, pair),
    {
        let known = choose|known: (u32, usize)| encoding.valid(known.0, known.1)
            && #[trigger] encoding.word(known.0, known.1) == self.word && self.tip_describes(encoding, domain, known);
        encoding.same_word(pair, known);
    }

    pub(in crate::pool::banked_lifo) proof fn decode(
        &self, encoding: Encoding, registry: InstanceId, pair: (u32, usize),
    )
        requires encoding.wf(), self.decoded(encoding, registry), encoding.valid(pair.0, pair.1),
            encoding.word(pair.0, pair.1) == self.word,
        ensures self.describes(encoding, registry, pair),
    {
        let known = choose|known: (u32, usize)| encoding.valid(known.0, known.1)
            && #[trigger] encoding.word(known.0, known.1) == self.word && self.describes(encoding, registry, known);
        encoding.same_word(pair, known);
    }

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, encoding: Encoding, registry: InstanceId, pair: (u32, usize),
    ) -> bool {
        &&& self.word == encoding.word(pair.0, pair.1)
        &&& self.inline == (pair.1 == super::super::encoding::FIRST_EPOCH)
        &&& self.identity.is_some() == encoding.record_id(pair.1)
        &&& self.publication.is_some() == self.identity.is_some()
        &&& self.identity.is_some() ==> {
            let key = self.identity.unwrap();
            let publication = self.publication.unwrap();
            let record = publication.binding.key;
            &&& record.refs.1 == key.0
            &&& record.index == pair.1
            &&& record.registry == registry
            &&& !record.is_epoch
            &&& self.view.contains(publication.view)
        }
    }
}

pub(in crate::pool::banked_lifo) ghost enum CohortAction {
    Push,
    Remove,
    Admit,
    Drain,
    Clear,
}

impl CohortAction {
    pub(in crate::pool::banked_lifo) open spec fn dependent(self, encoding: Encoding, id: usize) -> bool {
        encoding.record_id(id) && (self == Self::Push || self == Self::Remove || self == Self::Clear)
    }

    pub(in crate::pool::banked_lifo) open spec fn allows(
        self, encoding: Encoding, previous: (u32, usize), next: (u32, usize),
    ) -> bool {
        match self {
            Self::Push => encoding.record_id(next.1) && next.1 != previous.1
                && (previous.0 > 0 || previous.1 == encoding.empty_id()) && next.0 == previous.0 + 1,
            Self::Remove => encoding.record_id(next.1) && next.1 != previous.1
                && previous.0 > 0 && next.0 == previous.0,
            Self::Admit => previous.0 > 0 && next.1 == previous.1 && next.0 + 1 == previous.0,
            Self::Drain => previous.0 > 0 && next.1 == previous.1 && next.0 == 0,
            Self::Clear => previous.0 == 0 && previous.1 != encoding.empty_id()
                && next == (0, encoding.empty_id()),
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn matches_admission(handle: MemberHandle, prior: CohortMessage, view: ThreadView, amount: u64) -> bool {
    if prior.publication.is_some() {
        let published = prior.publication.unwrap();
        let held = handle.value().record().unwrap();
        &&& handle.value().record().is_some()
        &&& held.acquired_for(published.binding.key, view, amount) && held.ordinary()
        &&& held.publication.value() == published
        &&& prior.identity == Some((held.publication.instance_id(), held.birth))
    } else {
        handle.value() == MemberMode::Direct(None)
    }
}

pub(in crate::pool::banked_lifo) tracked struct RootDependency<'a> {
    pub tracked count: &'a ReferenceCount,
    pub tracked raw: Option<&'a ReferenceUnits>,
    pub tracked member: Option<&'a MemberHandle>,
    pub ghost amount: u64,
}

impl<'a> RootDependency<'a> {
    pub(in crate::pool::banked_lifo) closed spec fn snapshot(self) -> Option<ReferenceUnits> {
        if self.raw.is_some() {
            Some(*self.raw.unwrap())
        } else if self.member.is_some() {
            self.member.unwrap().value().record()
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn for_backing(self, id: InstanceId) -> bool {
        &&& !(self.raw.is_some() && self.member.is_some())
        &&& self.member.is_some() ==> self.member.unwrap().instance_id() == id
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired(
        self, registry: InstanceId, id: usize, view: ThreadView,
    ) -> bool {
        &&& self.count.wf()
        &&& self.count.key().registry == registry
        &&& self.count.key().index == id
        &&& self.snapshot().is_some()
        &&& self.snapshot().unwrap().acquired(self.count, view, self.amount)
    }

    pub(in crate::pool::banked_lifo) proof fn raw(
        tracked count: &'a ReferenceCount, tracked units: &'a ReferenceUnits, amount: u64,
    ) -> (tracked dependency: Self)
        ensures dependency.count == count, dependency.snapshot() == Some(*units),
            dependency.amount == amount, forall|id: InstanceId| #[trigger] dependency.for_backing(id),
    {
        Self { count, raw: Some(units), member: None, amount }
    }

    pub(in crate::pool::banked_lifo) proof fn member(
        tracked count: &'a ReferenceCount, tracked member: &'a MemberHandle, amount: u64,
    ) -> (tracked dependency: Self)
        ensures dependency.count == count, dependency.snapshot() == member.value().record(),
            dependency.amount == amount, dependency.for_backing(member.instance_id()),
    {
        Self { count, raw: None, member: Some(member), amount }
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_units<'b>(
        tracked &'b self, tracked registered: &'b BackingState, registry: InstanceId,
    ) -> (tracked units: &'b ReferenceUnits)
        requires self.snapshot().is_some(), self.for_backing(registry),
            BackingPred::well_formed(*registered, registry),
        ensures Some(*units) == self.snapshot(),
    {
        if self.raw.is_some() {
            *self.raw.tracked_borrow()
        } else {
            BackingPred::member_record(registered, *self.member.tracked_borrow())
        }
    }
}

pub(in crate::pool::banked_lifo) type RootProposal = (RootPublication, RootBudget, DebtDraft);

/// The structural reference of a counted epoch keeps its backing charge live.
pub tracked struct RootBudget {
    pub tracked available: Option<ReferenceUnits>,
    pub tracked hold: Option<RootHold>,
    pub tracked escrow: EscrowRight,
}

impl RootBudget {
    pub(in crate::pool::banked_lifo) open spec fn units(self, available: u32) -> u64 {
        if self.hold.is_some() { available as u64 } else { (available as u64 + 1) as u64 }
    }

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, publication: RecordPublication, birth: nat, registry: InstanceId, available: u32, view: ThreadView,
    ) -> bool {
        let key = publication.binding.key;
        let count = self.units(available);
        &&& view.contains(publication.view)
        &&& self.escrow.instance_id() == key.refs.1 && self.escrow.key() == birth
        &&& publication.backed_by(registry)
        &&& self.hold.is_some() == publication.epoch.birth.is_some()
        &&& self.hold.is_some() ==> {
            let hold = self.hold.unwrap();
            let named = hold.element();
            &&& hold.instance_id() == registry
            &&& publication.epoch_backing == Some(registry)
            &&& named.record == key && named.birth == birth && named.origin == publication
            &&& named.charge.epoch == publication.epoch
            &&& Some(named.charge.pending) == publication.epoch_reset.pending
            &&& named.charge.number == key.index as int
        }
        &&& self.available.is_some() == (count > 0)
        &&& self.available.is_some() ==> {
            let units = self.available.unwrap();
            &&& units.acquired_for(key, view, count) && units.ordinary()
            &&& units.birth == birth && units.publication.value() == publication
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, publication: RecordPublication, birth: nat, registry: InstanceId, available: u32,
        before: ThreadView, after: ThreadView,
    )
        requires self.describes(publication, birth, registry, available, before), after.contains(before),
        ensures self.describes(publication, birth, registry, available, after),
    {
        if self.available.is_some() {
            self.available.unwrap().forward_for(publication.binding.key, before, after, self.units(available));
        }
    }

    pub(in crate::pool::banked_lifo) proof fn withdraw(
        tracked &mut self, publication: RecordPublication, birth: nat, registry: InstanceId,
        available: u32, taken: u32, view: ThreadView,
    ) -> (tracked unit: ReferenceUnits)
        requires
            old(self).describes(publication, birth, registry, available, view),
            0 < taken <= available,
        ensures
            final(self).describes(publication, birth, registry, (available - taken) as u32, view),
            final(self).hold == old(self).hold, final(self).escrow == old(self).escrow,
            unit.acquired_for(publication.binding.key, view, taken as u64), unit.ordinary(),
            unit.birth == birth && unit.publication.value() == publication,
    {
        let tracked mut units = self.available.tracked_take();
        let count = self.units(available);
        let tracked extracted;
        if taken as u64 == count {
            extracted = units;
        } else {
            extracted = units.split_for(publication.binding.key, view, count, taken as u64);
            self.available = Some(units);
        }
        extracted
    }

    pub(in crate::pool::banked_lifo) proof fn live<'a>(
        tracked &'a self, tracked backing: &'a BackingState, publication: RecordPublication, birth: nat,
        registry: InstanceId, available: u32, view: ThreadView,
    ) -> (tracked backed: (&'a ReferenceUnits, Ghost<u64>))
        requires
            self.describes(publication, birth, registry, available, view), BackingPred::well_formed(*backing, registry),
        ensures
            backed.0.acquired_for(publication.binding.key, view, backed.1@),
            backed.0.birth == birth, backed.0.publication.value() == publication,
    {
        if self.available.is_some() {
            (self.available.tracked_borrow(), Ghost(self.units(available)))
        } else {
            let tracked structural = BackingPred::root_unit(backing, self.hold.tracked_borrow());
            structural.forward_for(publication.binding.key, publication.view, view, 1);
            (structural, Ghost(1u64))
        }
    }

    pub(in crate::pool::banked_lifo) proof fn retire(
        tracked self, tracked state: &mut BackingState, publication: RecordPublication, birth: nat,
        registry: InstanceId, available: u32, view: ThreadView,
    ) -> (tracked released: (ReferenceUnits, EscrowRight))
        requires
            self.describes(publication, birth, registry, available, view),
            BackingPred::well_formed(*old(state), registry),
        ensures
            BackingPred::well_formed(*final(state), registry), final(state).0 == old(state).0,
            released.0.acquired_for(publication.binding.key, view, (available as u64 + 1) as u64),
            released.0.birth == birth && released.0.publication.value() == publication,
            released.0.ordinary(), released.1 == self.escrow,
    {
        if self.hold.is_some() {
            let tracked hold = self.hold.tracked_unwrap();
            let tracked mut structural = BackingPred::drop_root(state, hold);
            structural.forward_for(publication.binding.key, publication.view, view, 1);
            if self.available.is_some() {
                let tracked spendable = self.available.tracked_unwrap();
                structural.join_for(spendable, publication.binding.key, view, 1, available as u64);
            }
            (structural, self.escrow)
        } else {
            (self.available.tracked_unwrap(), self.escrow)
        }
    }
}


pub ghost struct CohortRecords {
    pub used: Map<PublicationKey, RootPublication>,
    pub root: Option<PublicationKey>,
    pub budget: Option<RootBudget>,
    pub backing: InstanceId,
    pub inline: bool,
    pub inline_tip: Option<CohortTip>,
    pub tips: Map<PublicationKey, CohortTip>,
    pub adoptions: Map<EpochRegistration, (nat, EpochAdoption)>,
    pub closure: Option<RootClosure>,
    pub messages: Map<nat, CohortMessage>,
    pub debts: Map<PublicationKey, DebtCommitted>,
    pub debt_registry: InstanceId,
    pub cohort_location: vstd::cell::CellId,
}

pub open spec fn has_predecessor(record: RecordPublication) -> bool {
    record.fields.debt.point.hist().get_value(record.fields.debt.last)
        != Some(super::super::record::NO_DEBT as u64)
}

pub open spec fn candidate_key(candidate: RootPublication) -> PublicationKey {
    (candidate.instance_id(), candidate.key())
}

pub(in crate::pool::banked_lifo) open spec fn belongs_to(candidate: RootPublication, registry: InstanceId, id: usize) -> bool {
    let key = candidate.value().binding.key;
    &&& !key.is_epoch
    &&& key.index == id
    &&& key.registry == registry
    &&& key.refs.1 == candidate.instance_id()
}

pub(in crate::pool::banked_lifo) open spec fn registered_publication(
    publication: RecordPublication, keys: Map<nat, MetadataKey>,
) -> bool {
    let key = publication.binding.key;
    let index = key.index as nat;
    keys.dom().contains(index) && keys[index] == key
}

impl CohortRecords {
    pub(in crate::pool::banked_lifo) open spec fn new_record(
        encoding: Encoding, previous: usize, next: (u32, usize), registry: InstanceId,
        proposed: Option<RootPublication>, view: ThreadView,
    ) -> bool {
        &&& proposed.is_some() == (encoding.record_id(next.1) && previous != next.1)
        &&& proposed.is_some() ==> {
            let publication = proposed.unwrap().value();
            &&& belongs_to(proposed.unwrap(), registry, next.1)
            &&& publication.fields.birth.point.hist().value(publication.fields.birth.last) == next.0
            &&& publication.fields.slot.point.hist().contains_timestamp(publication.fields.slot.last)
            &&& view.contains(publication.view)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn registered(self, keys: Map<nat, MetadataKey>) -> bool {
        self.publication().is_some() ==> registered_publication(self.publication().unwrap(), keys)
    }

    pub(in crate::pool::banked_lifo) open spec fn proposed_root(
        encoding: Encoding, previous: (u32, usize), next: (u32, usize), registry: InstanceId,
        action: CohortAction, proposal: Option<RootProposal>, view: ThreadView, backing: InstanceId,
    ) -> bool {
        &&& action.allows(encoding, previous, next)
        &&& Self::new_record(encoding, previous.1, next, registry,
            if proposal.is_some() { Some(proposal.unwrap().0) } else { None }, view)
        &&& proposal.is_some() ==> {
            let (right, budget, draft) = proposal.unwrap();
            &&& budget.describes(right.value(), right.key(), backing, next.0, view)
            &&& draft.instance_id() == right.instance_id() && draft.key() == right.key()
            &&& draft.value() == right.value()
            &&& right.value().fields.debt.point.hist().get_value(right.value().fields.debt.last) ==
                Some(if action == CohortAction::Push && previous.1 != encoding.empty_id() {
                    previous.1 as u64
                } else { super::super::record::NO_DEBT as u64 })
            &&& right.value().fields.birth.point.hist().contains_timestamp(right.value().fields.birth.last)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn budget_matches_pair(
        self, encoding: Encoding, pair: (u32, usize), view: ThreadView,
    ) -> bool {
        &&& self.budget.is_some() == encoding.record_id(pair.1)
        &&& self.budget.is_some() ==> {
            &&& self.publication().is_some()
            &&& self.budget.unwrap().describes(self.publication().unwrap(), self.root.unwrap().1, self.backing, pair.0, view)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn budget_matches(
        self, encoding: Encoding, word: u64, view: ThreadView,
    ) -> bool {
        if word == UNINITIALIZED {
            self.budget.is_none()
        } else {
            exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word && self.budget_matches_pair(encoding, pair, view)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn recover_budget(
        &self, encoding: Encoding, word: u64, pair: (u32, usize), view: ThreadView,
    )
        requires
            encoding.wf(), word != UNINITIALIZED, self.budget_matches(encoding, word, view),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.budget_matches_pair(encoding, pair, view),
    {
        let prior = choose|prior: (u32, usize)| encoding.valid(prior.0, prior.1)
            && #[trigger] encoding.word(prior.0, prior.1) == word && self.budget_matches_pair(encoding, prior, view);
        encoding.same_word(prior, pair);
    }

    pub(in crate::pool::banked_lifo) proof fn record_budget(
        &self, encoding: Encoding, word: u64, pair: (u32, usize), view: ThreadView,
    )
        requires self.budget_matches_pair(encoding, pair, view),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word, word != UNINITIALIZED,
        ensures self.budget_matches(encoding, word, view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn forward_budget(
        &self, encoding: Encoding, word: u64, before: ThreadView, after: ThreadView,
    )
        requires self.budget_matches(encoding, word, before), after.contains(before),
        ensures self.budget_matches(encoding, word, after),
    {
        if word != UNINITIALIZED {
            let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word && self.budget_matches_pair(encoding, pair, before);
            if self.budget.is_some() {
                self.budget.unwrap().forward(self.publication().unwrap(), self.root.unwrap().1, self.backing, pair.0, before, after);
            }
            self.record_budget(encoding, word, pair, after);
        }
    }

    pub open spec fn publication(self) -> Option<RecordPublication> {
        if self.root.is_some() { Some(self.used[self.root.unwrap()].value()) } else { None }
    }

    pub open spec fn current_tip(self) -> CohortTip {
        if self.root.is_some() { self.tips[self.root.unwrap()] }
        else if self.inline { self.inline_tip.unwrap() }
        else { (END, None) }
    }

    pub open spec fn binds_tip(self, message: CohortMessage) -> bool {
        if message.identity.is_some() {
            let key = message.identity.unwrap();
            self.tips.dom().contains(key) && self.tips[key] == message.tip
        } else if message.inline {
            self.inline_tip == Some(message.tip)
        } else {
            message.tip == (END, None)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn debts_on_head(
        self, encoding: Encoding, keys: Map<nat, MetadataKey>, backing: InstanceId,
        epochs: Map<nat, MetadataKey>, inline: EpochRegistration,
    ) -> bool {
        forall|stamp: PublicationKey| #[trigger] self.debts.dom().contains(stamp) ==>
            debt_on_head(self.debts[stamp].value(), encoding, keys, backing, epochs, inline)
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_debts_on_head(
        self, previous: Self, receipt: DebtCommitted, encoding: Encoding, keys: Map<nat, MetadataKey>,
        backing: InstanceId, epochs: Map<nat, MetadataKey>, inline: EpochRegistration,
    )
        requires previous.debts_on_head(encoding, keys, backing, epochs, inline),
            self.debts == previous.debts.insert(receipt.key(), receipt),
            debt_on_head(receipt.value(), encoding, keys, backing, epochs, inline),
        ensures self.debts_on_head(encoding, keys, backing, epochs, inline),
    {
        assert forall|stamp: PublicationKey| #[trigger] self.debts.dom().contains(stamp)
            implies debt_on_head(self.debts[stamp].value(), encoding, keys, backing, epochs, inline) by {
            if stamp != receipt.key() {
                assert(previous.debts.dom().contains(stamp));
            }
        }
    }

    pub open spec fn debt_for(self, identity: Option<PublicationKey>) -> Option<DebtOrigin> {
        if identity.is_some() && self.debts.dom().contains(identity.unwrap()) {
            Some(self.debts[identity.unwrap()].value())
        } else { None }
    }

    pub open spec fn snapshot(self, word: u64, view: ThreadView) -> CohortMessage {
        CohortMessage {
            word, view, identity: self.root, publication: self.publication(),
            inline: self.inline, tip: self.current_tip(), closure: self.closure, debt: self.debt_for(self.root),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn describe_word(
        &self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires self.matches_word(encoding, registry, word), self.seen(view), word != UNINITIALIZED,
        ensures self.snapshot(word, view).decoded(encoding, registry),
    {
        let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == word && self.matches(encoding, registry, pair.1);
        self.describe_snapshot(encoding, registry, pair, view);
    }

    pub(in crate::pool::banked_lifo) proof fn describe_snapshot(
        &self, encoding: Encoding, registry: InstanceId, pair: (u32, usize), view: ThreadView,
    )
        requires self.matches(encoding, registry, pair.1), self.seen(view),
        ensures self.snapshot(encoding.word(pair.0, pair.1), view).describes(encoding, registry, pair),
    {
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        &&& self.root.is_some() ==> view.contains(self.used[self.root.unwrap()].value().view)
        &&& self.closure.is_some() ==> view.contains(self.closure.unwrap().view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, before: ThreadView, after: ThreadView)
        requires self.seen(before), after.contains(before),
        ensures self.seen(after),
    {
    }

    pub(in crate::pool::banked_lifo) open spec fn matches(
        self, encoding: Encoding, registry: InstanceId, id: usize,
    ) -> bool {
        &&& self.root.is_some() == encoding.record_id(id)
        &&& self.inline == (id == super::super::encoding::FIRST_EPOCH)
        &&& self.inline ==> self.inline_tip.is_some()
        &&& self.root.is_some() ==> {
            let key = self.root.unwrap();
            &&& self.used.dom().contains(key)
            &&& candidate_key(self.used[key]) == key
            &&& belongs_to(self.used[key], registry, id)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn matches_word(
        self, encoding: Encoding, registry: InstanceId, word: u64,
    ) -> bool {
        if word == UNINITIALIZED {
            self.matches(encoding, registry, encoding.empty_id())
        } else {
            exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word
                && self.matches(encoding, registry, pair.1)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_after_adoption(
        &self, prior: Self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires
            *self == (Self { adoptions: self.adoptions, ..prior }),
            prior.matches_word(encoding, registry, word),
            prior.budget_matches(encoding, word, view),
        ensures self.matches_word(encoding, registry, word), self.budget_matches(encoding, word, view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_after_message(
        &self, prior: Self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires
            *self == (Self { messages: self.messages, ..prior }),
            prior.matches_word(encoding, registry, word),
            prior.budget_matches(encoding, word, view),
            prior.seen(view),
        ensures
            self.matches_word(encoding, registry, word),
            self.budget_matches(encoding, word, view),
            self.seen(view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn recover_match(
        &self, encoding: Encoding, registry: InstanceId, word: u64, pair: (u32, usize),
    )
        requires
            encoding.wf(), word != UNINITIALIZED, self.matches_word(encoding, registry, word),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.matches(encoding, registry, pair.1),
    {
        let prior = choose|prior: (u32, usize)| encoding.valid(prior.0, prior.1)
            && #[trigger] encoding.word(prior.0, prior.1) == word
            && self.matches(encoding, registry, prior.1);
        encoding.same_word(prior, pair);
    }

    pub(in crate::pool::banked_lifo) proof fn record_match(
        &self, encoding: Encoding, registry: InstanceId, word: u64, pair: (u32, usize),
    )
        requires
            word != UNINITIALIZED, self.matches(encoding, registry, pair.1),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.matches_word(encoding, registry, word),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn before_initialization(self, encoding: Encoding, registry: InstanceId, view: ThreadView)
        requires encoding.wf(), self.matches_word(encoding, registry, UNINITIALIZED), self.budget_matches(encoding, UNINITIALIZED, view),
        ensures self.root.is_none(), self.budget.is_none(), !self.inline,
    {
    }

    pub(in crate::pool::banked_lifo) proof fn begin(
        &self, encoding: Encoding, registry: InstanceId, view: ThreadView,
    )
        requires encoding.wf(), self.used.dom().is_empty(), self.root.is_none(), self.budget.is_none(), !self.inline,
        ensures self.matches_word(encoding, registry, UNINITIALIZED), self.budget_matches(encoding, UNINITIALIZED, view),
    {
    }

}

} // verus!

tokenized_state_machine! {
    cohort_roots {
        fields {
            #[sharding(variable)]
            pub state: CohortRecords,
            #[sharding(storage_map)]
            pub consumed: Map<PublicationKey, RootPublication>,
            #[sharding(storage_option)]
            pub budget: Option<RootBudget>,
            #[sharding(persistent_map)]
            pub messages: Map<nat, CohortMessage>,
            #[sharding(persistent_map)]
            pub adopted: Map<EpochRegistration, nat>,
            #[sharding(storage_map)]
            pub bindings: Map<EpochRegistration, EpochAdoption>,
            #[sharding(storage_map)]
            pub debts: Map<PublicationKey, DebtCommitted>,
        }

        #[invariant]
        pub fn exact_rights(&self) -> bool {
            &&& self.consumed == self.state.used
            &&& self.debts == self.state.debts
            &&& forall|key: PublicationKey| #[trigger] self.debts.dom().contains(key) ==> {
                let receipt = self.debts[key];
                &&& receipt.key() == key
                &&& receipt.instance_id() == self.state.debt_registry
                &&& self.consumed.dom().contains(key)
                &&& receipt.value().candidate == self.consumed[key].value()
                &&& receipt.value().install.before.loc() == self.state.cohort_location
                &&& receipt.value().install.after.loc() == self.state.cohort_location
                &&& receipt.value().installed()
            }
            &&& self.budget == self.state.budget
            &&& self.messages == self.state.messages
            &&& self.adopted.dom() == self.state.adoptions.dom()
            &&& self.bindings.dom() == self.state.adoptions.dom()
            &&& forall|epoch: EpochRegistration| #[trigger] self.adopted.dom().contains(epoch) ==>
                self.state.adoptions[epoch] == (self.adopted[epoch], self.bindings[epoch])
                && self.bindings[epoch].binding.instance_id() == epoch.pending
                && self.bindings[epoch].present.instance_id() == epoch.presence
                && self.bindings[epoch].present.element() == epoch.reset_at
                && self.adopted[epoch] == epoch.reset_at + 1
            &&& self.state.tips.dom() == self.consumed.dom()
            &&& self.state.root.is_some() ==> self.state.tips.dom().contains(self.state.root.unwrap())
            &&& (self.state.inline ==> self.state.inline_tip.is_some() && self.state.root.is_none())
            &&& forall|key: PublicationKey| #[trigger] self.consumed.dom().contains(key) ==>
                candidate_key(self.consumed[key]) == key
        }

        #[invariant]
        pub fn tips_are_immutable(&self) -> bool {
            forall|at: nat| #[trigger] self.messages.dom().contains(at) ==>
                self.state.binds_tip(self.messages[at])
                && (self.messages[at].identity.is_some() ==> self.consumed.dom().contains(self.messages[at].identity.unwrap()))
                && self.messages[at].describes_debt(self.state.cohort_location)
                && self.messages[at].debt == self.state.debt_for(self.messages[at].identity)
        }

        init! {
            start(backing: InstanceId, debt_registry: InstanceId, cohort_location: vstd::cell::CellId) {
                let records = CohortRecords {
                    used: Map::empty(), root: None, budget: None, messages: Map::empty(), backing,
                    debts: Map::empty(), debt_registry, cohort_location,
                    inline: false, inline_tip: None, tips: Map::empty(), adoptions: Map::empty(), closure: None,
                };
                init state = records;
                init consumed = Map::empty();
                init budget = None;
                init messages = Map::empty();
                init adopted = Map::empty();
                init bindings = Map::empty();
                init debts = Map::empty();
            }
        }

        transition! {
            publish(publication: RootPublication, tip: CohortTip) {
                require(pre.state.closure.is_none());
                let key = candidate_key(publication);
                require(!pre.state.used.dom().contains(key));
                deposit consumed += [key => publication];
                update state = CohortRecords {
                    used: pre.state.used.insert(key, publication), root: Some(key),
                    tips: pre.state.tips.insert(key, tip), inline: false, closure: None, ..pre.state
                };
            }
        }

        transition! {
            begin_inline(tip: CohortTip) {
                require(!pre.state.inline && pre.state.inline_tip.is_none());
                require(pre.state.root.is_none());
                update state = CohortRecords { inline: true, inline_tip: Some(tip), ..pre.state };
            }
        }

        transition! {
            clear() {
                require(pre.state.closure.is_none() || pre.state.adoptions.dom().contains(pre.state.closure.unwrap().epoch));
                update state = CohortRecords { root: None, inline: false, closure: None, ..pre.state };
            }
        }

        transition! {
            take_budget(units: RootBudget) {
                require(pre.state.budget == Some(units));
                withdraw budget -= Some(units);
                update state = CohortRecords { budget: None, ..pre.state };
            }
        }

        transition! {
            put_budget(units: RootBudget) {
                require(pre.state.budget.is_none());
                deposit budget += Some(units);
                update state = CohortRecords { budget: Some(units), ..pre.state };
            }
        }

        #[inductive(take_budget)]
        fn take_budget_inductive(pre: Self, post: Self, units: RootBudget) {}

        #[inductive(put_budget)]
        fn put_budget_inductive(pre: Self, post: Self, units: RootBudget) {}

        transition! {
            remember_debt(receipt: DebtCommitted) {
                let key = receipt.key();
                require(pre.state.root == Some(key) && !pre.state.debts.dom().contains(key));
                require(pre.state.used.dom().contains(key));
                require(receipt.instance_id() == pre.state.debt_registry);
                require(receipt.value().candidate == pre.state.used[key].value());
                require(receipt.value().installed());
                require(receipt.value().install.before.loc() == pre.state.cohort_location);
                require(receipt.value().install.after.loc() == pre.state.cohort_location);
                require forall|at: nat| #[trigger] pre.state.messages.dom().contains(at) ==>
                    pre.state.messages[at].identity != Some(key);
                deposit debts += [key => receipt];
                update state = CohortRecords { debts: pre.state.debts.insert(key, receipt), ..pre.state };
            }
        }

        #[inductive(remember_debt)]
        fn remember_debt_inductive(pre: Self, post: Self, receipt: DebtCommitted) {
            assert forall|at: nat| #[trigger] post.messages.dom().contains(at) implies
                post.messages[at].debt == post.state.debt_for(post.messages[at].identity) by {
                assert(pre.state.messages.dom().contains(at));
            }
        }

        property! {
            unused_publication(key: PublicationKey) {
                require(!pre.state.used.dom().contains(key));
                assert(!pre.state.debts.dom().contains(key));
                assert forall|at: nat| #[trigger] pre.state.messages.dom().contains(at) ==>
                    pre.state.messages[at].identity != Some(key);
            }
        }

        property! {
            observed_debt(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                require(message.debt.is_some());
                let key = message.identity.unwrap();
                guard debts >= [key => pre.state.debts[key]];
                assert(message.identity.is_some());
                assert(pre.state.debts.dom().contains(key));
                assert(Some(pre.state.debts[key].value()) == message.debt);
                assert(pre.state.debts[key].key() == key && pre.state.debts[key].instance_id() == pre.state.debt_registry);
            }
        }

        transition! {
            write_message(at: nat, word: u64, view: ThreadView) {
                require(!pre.state.messages.dom().contains(at));
                let message = pre.state.snapshot(word, view);
                require(message.describes_debt(pre.state.cohort_location));
                add messages (union)= [at => message];
                update state = CohortRecords { messages: pre.state.messages.insert(at, message), ..pre.state };
            }
        }

        transition! {
            read_message(at: nat) {
                require(pre.state.messages.dom().contains(at));
                add messages (union)= [at => pre.state.messages[at]];
            }
        }

        #[inductive(write_message)]
        fn write_message_inductive(pre: Self, post: Self, at: nat, word: u64, view: ThreadView) {
            if pre.state.root.is_some() {
                assert(pre.state.tips.dom().contains(pre.state.root.unwrap()));
            }
            assert(pre.state.binds_tip(pre.state.snapshot(word, view)));
            assert(post.messages =~= post.state.messages);
        }

        #[inductive(read_message)]
        fn read_message_inductive(pre: Self, post: Self, at: nat) {
            assert(pre.messages[at] == pre.state.messages[at]);
            assert(post.messages =~= pre.messages);
        }

        property! {
            used_right(key: PublicationKey, publication: RootPublication) {
                require(pre.state.used.dom().contains(key));
                require(pre.state.used[key] == publication);
                guard consumed >= [key => publication];
                assert(candidate_key(publication) == key);
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, backing: InstanceId, debt_registry: InstanceId, cohort_location: vstd::cell::CellId) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, publication: RootPublication, tip: CohortTip) {
            assert(post.state.tips.dom() =~= post.consumed.dom());
            assert forall|at: nat| #[trigger] post.messages.dom().contains(at) implies
                post.state.binds_tip(post.messages[at]) by {
                assert(pre.state.binds_tip(pre.messages[at]));
                if pre.messages[at].identity.is_some() {
                    assert(pre.state.tips.dom().contains(pre.messages[at].identity.unwrap()));
                }
            }
        }

        #[inductive(begin_inline)]
        fn begin_inline_inductive(pre: Self, post: Self, tip: CohortTip) {}

        transition! {
            adopt(epoch: EpochRegistration, at: nat, binding: EpochAdoption) {
                require(!pre.state.adoptions.dom().contains(epoch));
                require(binding.binding.instance_id() == epoch.pending);
                require(binding.present.instance_id() == epoch.presence);
                require(binding.present.element() == epoch.reset_at);
                require(at == epoch.reset_at + 1);
                add adopted (union)= [epoch => at];
                deposit bindings += [epoch => binding];
                update state = CohortRecords { adoptions: pre.state.adoptions.insert(epoch, (at, binding)), ..pre.state };
            }
        }

        #[inductive(adopt)]
        fn adopt_inductive(pre: Self, post: Self, epoch: EpochRegistration, at: nat, binding: EpochAdoption) {
            assert(post.adopted.dom() =~= post.state.adoptions.dom());
            assert(post.bindings.dom() =~= post.state.adoptions.dom());
        }

        property! {
            adopted_binding(epoch: EpochRegistration, binding: EpochAdoption) {
                require(pre.state.adoptions.dom().contains(epoch));
                require(pre.state.adoptions[epoch].1 == binding);
                guard bindings >= [epoch => binding];
                assert(binding.binding.instance_id() == epoch.pending);
                assert(binding.present.instance_id() == epoch.presence);
                assert(binding.present.element() == epoch.reset_at);
            }
        }

        property! {
            live_budget(units: RootBudget) {
                require(pre.state.budget == Some(units));
                guard budget >= Some(units);
            }
        }

        transition! {
            acknowledge_adoption(epoch: EpochRegistration, at: nat) {
                require(pre.state.adoptions.dom().contains(epoch));
                require(pre.state.adoptions[epoch].0 == at);
                add adopted (union)= [epoch => at];
            }
        }

        #[inductive(acknowledge_adoption)]
        fn acknowledge_adoption_inductive(pre: Self, post: Self, epoch: EpochRegistration, at: nat) {
            assert(pre.adopted.dom().contains(epoch));
            assert(pre.adopted[epoch] == at);
            assert(post.adopted =~= pre.adopted);
        }

        property! {
            observed_adoption(epoch: EpochRegistration, at: nat) {
                have adopted >= [epoch => at];
                assert(pre.state.adoptions.dom().contains(epoch));
                assert(at == epoch.reset_at + 1);
            }
        }

        #[invariant]
        pub fn closed_until_adopted(&self) -> bool {
            forall|at: nat| #[trigger] self.messages.dom().contains(at) && self.messages[at].closure.is_some()
                ==> self.state.closure == self.messages[at].closure
                    || self.state.adoptions.dom().contains(self.messages[at].closure.unwrap().epoch)
        }

        transition! {
            close(closure: RootClosure) {
                require(pre.state.closure.is_none());
                require(!pre.state.adoptions.dom().contains(closure.epoch));
                update state = CohortRecords { closure: Some(closure), ..pre.state };
            }
        }

        #[inductive(close)]
        fn close_inductive(pre: Self, post: Self, closure: RootClosure) {}

        property! {
            observed_closure(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                require(message.closure.is_some());
                assert(pre.state.closure == message.closure ||
                    pre.state.adoptions.dom().contains(message.closure.unwrap().epoch));
            }
        }

        property! {
            agree_message(at: nat, first: CohortMessage, second: CohortMessage) {
                have messages >= [at => first];
                have messages >= [at => second];
                assert(first == second);
            }
        }

        property! {
            recorded_message(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                assert(pre.state.messages.get(at) == Some(message));
            }
        }

        property! {
            observed_tip(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                assert(pre.state.binds_tip(message));
            }
        }

        #[inductive(clear)]
        fn clear_inductive(pre: Self, post: Self) {}
    }
}

verus! {

pub(in crate::pool::banked_lifo) proof fn commit_predecessor(
    tracked credit: OpenInvariantCredit, tracked debts: &DebtInvariant,
    tracked roots: &cohort_roots::Instance, tracked records: &mut cohort_roots::state,
    tracked draft: DebtDraft, tracked budget: Option<ReferenceUnits>,
    tracked pin: Option<ReferenceUnits>, install: DebtInstall,
) -> (tracked receipt: DebtCommitted)
    requires
        old(records).instance_id() == roots.id(),
        debts.constant() == (draft.value().binding.key.registry, old(records).value().debt_registry),
        old(records).value().root == Some((draft.instance_id(), draft.key())),
        old(records).value().publication() == Some(draft.value()),
        old(records).value().used.dom().contains((draft.instance_id(), draft.key())),
        install.before.loc() == old(records).value().cohort_location,
        install.after.loc() == old(records).value().cohort_location,
        install.witnessed(draft.value()),
        !old(records).value().debts.dom().contains((draft.instance_id(), draft.key())),
        forall|at: nat| #[trigger] old(records).value().messages.dom().contains(at) ==>
            old(records).value().messages[at].identity != Some((draft.instance_id(), draft.key())),
        draft.value().binding.key.refs.1 == draft.instance_id(),
        pin.is_some() == budget.is_some() && pin.is_some() == (install.previous != FIRST_EPOCH),
        pin.is_some() ==> {
            let origin = budget.unwrap();
            let one = pin.unwrap();
            let key = origin.publication.value().binding.key;
            &&& origin.acquired_for(key, install.finished, (install.available + 1) as u64) && origin.ordinary()
            &&& one.acquired_for(key, install.finished, 1) && one.ordinary()
            &&& origin.birth == one.birth
            &&& key.registry == draft.value().binding.key.registry && key.index == install.previous
            &&& install.previous_origin == Some(((origin.publication.instance_id(), origin.birth), origin.publication.value()))
        },
    ensures
        final(records).instance_id() == roots.id(),
        receipt.key() == (draft.instance_id(), draft.key()), receipt.instance_id() == debts.constant().1,
        receipt.value().installed(), receipt.value().candidate == draft.value(), receipt.value().install == install,
        receipt.value().view == install.finished,
        final(records).value() == (CohortRecords {
            debts: old(records).value().debts.insert(receipt.key(), receipt), ..old(records).value()
        }),
    opens_invariants [debts.namespace()]
{
    let tracked mut budget = budget;
    if pin.is_some() {
        let tracked one = pin.tracked_unwrap();
        let tracked mut prior = budget.tracked_take();
        prior.join_for(one, prior.publication.value().binding.key, install.finished, (install.available + 1) as u64, 1);
        budget = Some(prior);
    }
    let tracked receipt;
    open_atomic_invariant_in_proof!(credit => debts.inner() => stored => {
        receipt = DebtCustody::deposit(&mut stored, draft, budget, install);
    });
    let tracked saved = receipt.clone();
    roots.remember_debt(receipt, records, receipt);
    saved
}

impl cohort_roots::Instance {
    pub(in crate::pool::banked_lifo) proof fn withdraw_members(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding, pair: (u32, usize),
        amount: u32, before: ThreadView, after: ThreadView,
    ) -> (tracked unit: Option<ReferenceUnits>)
        requires
            old(state).instance_id() == self.id(), old(state).value().budget_matches_pair(encoding, pair, before),
            0 < amount <= pair.0, after.contains(before),
        ensures
            final(state).instance_id() == self.id(),
            final(state).value() == (CohortRecords { budget: final(state).value().budget, ..old(state).value() }),
            final(state).value().budget_matches_pair(encoding, ((pair.0 - amount) as u32, pair.1), after),
            unit.is_some() == encoding.record_id(pair.1),
            unit.is_some() ==> {
                let held = unit.unwrap();
                let publication = old(state).value().publication().unwrap();
                &&& held.acquired_for(publication.binding.key, after, amount as u64) && held.ordinary()
                &&& held.birth == old(state).value().root.unwrap().1 && held.publication.value() == publication
                &&& super::backings::positive_units(held, publication.binding.key, held.birth)
                &&& final(state).value().budget.unwrap().hold == old(state).value().budget.unwrap().hold
            },
    {
        let before_state = state.value();
        if before_state.budget.is_some() {
            let publication = before_state.publication().unwrap();
            let birth = before_state.root.unwrap().1;
            let registry = before_state.backing;
            let tracked mut budget = self.take_budget(before_state.budget.unwrap(), state);
            budget.forward(publication, birth, registry, pair.0, before, after);
            let tracked result = budget.withdraw(publication, birth, registry, pair.0, amount, after);
            assert(result.token.multiset().count(result.token.multiset().choose()) > 0);
            self.put_budget(budget, state, budget);
            Some(result)
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) proof fn read_debt(
        tracked &self, tracked state: &cohort_roots::state, tracked message: &cohort_roots::messages,
    ) -> (tracked debt: Option<DebtCommitted>)
        requires state.instance_id() == self.id(), message.instance_id() == self.id(),
        ensures exact_debt(debt, message.value(), state.value().debt_registry),
            debt.is_some() ==> {
                &&& state.value().debts.dom().contains(debt.unwrap().key())
                &&& state.value().debts[debt.unwrap().key()].value() == debt.unwrap().value()
            },
    {
        if message.value().debt.is_some() {
            let tracked stored = self.observed_debt(message.key(), message.value(), state, message);
            let tracked receipt = stored.clone();
            assert(receipt == *stored);
            assert(Some(receipt.key()) == message.value().identity);
            assert(Some(receipt.value()) == message.value().debt);
            assert(receipt.instance_id() == state.value().debt_registry);
            Some(receipt)
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) proof fn edit_root(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding,
        registry: InstanceId, previous: (u32, usize), next: (u32, usize), action: CohortAction,
        tracked proposal: Option<RootProposal>, tip: CohortTip, before: ThreadView, after: ThreadView,
        tracked backing: &mut BackingState,
    ) -> (tracked changed: (Option<ReferenceUnits>, Option<DebtDraft>, Option<EscrowRight>))
        requires
            old(state).instance_id() == self.id(),
            encoding.wf(), encoding.valid(previous.0, previous.1), encoding.valid(next.0, next.1),
            old(state).value().matches(encoding, registry, previous.1),
            if previous.1 == next.1 { old(state).value().budget_matches_pair(encoding, next, after) }
            else { old(state).value().budget_matches_pair(encoding, previous, before) },
            BackingPred::well_formed(*old(backing), old(state).value().backing),
            old(state).value().seen(before), after.contains(before),
            CohortRecords::proposed_root(encoding, previous, next, registry, action, proposal, after, old(state).value().backing),
            proposal.is_some() ==> old(state).value().closure.is_none(),
            next.1 == encoding.empty_id() && old(state).value().closure.is_some() ==>
                old(state).value().adoptions.dom().contains(old(state).value().closure.unwrap().epoch),
        ensures
            final(state).instance_id() == self.id(), final(state).value().backing == old(state).value().backing,
            BackingPred::well_formed(*final(backing), final(state).value().backing), final(backing).0 == old(backing).0,
            final(state).value().matches(encoding, registry, next.1),
            final(state).value().messages == old(state).value().messages,
            final(state).value().inline_tip == old(state).value().inline_tip,
            final(state).value().adoptions == old(state).value().adoptions,
            final(state).value().debt_registry == old(state).value().debt_registry,
            final(state).value().cohort_location == old(state).value().cohort_location,
            final(state).value().debts == old(state).value().debts,
            proposal.is_some() ==> {
                let key = candidate_key(proposal.unwrap().0);
                &&& !final(state).value().debts.dom().contains(key)
                &&& forall|at: nat| #[trigger] final(state).value().messages.dom().contains(at) ==>
                    final(state).value().messages[at].identity != Some(key)
            },
            final(state).value().closure == if next.1 == encoding.empty_id() { None } else { old(state).value().closure },
            final(state).value().current_tip() == if proposal.is_some() { tip }
                else if next.1 == encoding.empty_id() { (END, None) } else { old(state).value().current_tip() },
            final(state).value().budget_matches_pair(encoding, next, after),
            final(state).value().seen(after),
            proposal.is_some() ==> {
                &&& final(state).value().publication() == Some(proposal.unwrap().0.value())
                &&& final(state).value().root == Some(candidate_key(proposal.unwrap().0))
            },
            proposal.is_none() && encoding.record_id(next.1) ==> {
                &&& final(state).value().publication() == old(state).value().publication()
                &&& final(state).value().root == old(state).value().root
            },
            !encoding.record_id(next.1) ==> final(state).value().publication().is_none(),
            changed.1.is_some() == proposal.is_some(),
            changed.1.is_some() ==> changed.1.unwrap() == proposal.unwrap().2,
            changed.0.is_some() == (encoding.record_id(previous.1) && previous.1 != next.1),
            changed.2.is_some() == changed.0.is_some(),
            changed.0.is_some() ==> {
                let units = changed.0.unwrap();
                let previous_publication = old(state).value().publication().unwrap();
                let amount = previous.0 as u64 + 1;
                &&& units.ordinary()
                &&& changed.2.unwrap().instance_id() == units.publication.instance_id()
                &&& changed.2.unwrap().key() == units.birth
                &&& units.publication.value() == previous_publication
                &&& old(state).value().root == Some((units.publication.instance_id(), units.birth))
                &&& units.acquired_for(previous_publication.binding.key, after, amount as u64)
            },
    {
        let prior = state.value();
        let tracked (retired, escrow);
        if previous.1 != next.1 && prior.budget.is_some() {
            let value = prior.publication().unwrap();
            let birth = prior.root.unwrap().1;
            let tracked budget = self.take_budget(prior.budget.unwrap(), state);
            budget.forward(value, birth, prior.backing, previous.0, before, after);
            let tracked (refs, permit) = budget.retire(backing, value, birth, prior.backing, previous.0, after);
            retired = Some(refs);
            escrow = Some(permit);
        } else {
            retired = None;
            escrow = None;
        }
        let tracked right;
        let tracked budget;
        let tracked debt;
        if proposal.is_some() {
            let tracked (candidate, units, draft) = proposal.tracked_unwrap();
            right = Some(candidate);
            budget = Some(units);
            debt = Some(draft);
        } else {
            right = None;
            budget = None;
            debt = None;
        }
        if next.1 == super::super::encoding::FIRST_EPOCH {
            assert(previous.1 == super::super::encoding::FIRST_EPOCH);
        }
        self.change(state, encoding, registry, previous.1, next, right, tip, before, after);
        if budget.is_some() {
            let tracked units = budget.tracked_unwrap();
            self.put_budget(units, state, units);
        }
        (retired, debt, escrow)
    }


    proof fn change(
        tracked &self, tracked state: &mut cohort_roots::state, encoding: Encoding,
        registry: InstanceId, previous: usize, next: (u32, usize), tracked proposed: Option<RootPublication>,
        tip: CohortTip, before: ThreadView, after: ThreadView,
    )
        requires
            old(state).instance_id() == self.id(),
            encoding.wf(), encoding.valid(next.0, next.1),
            next.1 == super::super::encoding::FIRST_EPOCH ==> previous == super::super::encoding::FIRST_EPOCH,
            old(state).value().matches(encoding, registry, previous),
            old(state).value().seen(before), after.contains(before),
            CohortRecords::new_record(encoding, previous, next, registry, proposed, after),
            proposed.is_some() ==> old(state).value().closure.is_none(),
            next.1 == encoding.empty_id() && old(state).value().closure.is_some() ==>
                old(state).value().adoptions.dom().contains(old(state).value().closure.unwrap().epoch),
        ensures
            final(state).instance_id() == self.id(),
            final(state).value().backing == old(state).value().backing,
            final(state).value().matches(encoding, registry, next.1),
            final(state).value().messages == old(state).value().messages,
            final(state).value().inline_tip == old(state).value().inline_tip,
            final(state).value().adoptions == old(state).value().adoptions,
            final(state).value().debt_registry == old(state).value().debt_registry,
            final(state).value().cohort_location == old(state).value().cohort_location,
            final(state).value().debts == old(state).value().debts,
            proposed.is_some() ==> {
                let key = candidate_key(proposed.unwrap());
                &&& !final(state).value().debts.dom().contains(key)
                &&& forall|at: nat| #[trigger] final(state).value().messages.dom().contains(at) ==>
                    final(state).value().messages[at].identity != Some(key)
            },
            final(state).value().closure == if next.1 == encoding.empty_id() { None } else { old(state).value().closure },
            final(state).value().current_tip() == if proposed.is_some() { tip }
                else if next.1 == encoding.empty_id() { (END, None) } else { old(state).value().current_tip() },
            final(state).value().budget == old(state).value().budget,
            final(state).value().seen(after),
            proposed.is_some() ==> {
                &&& final(state).value().publication() == Some(proposed.unwrap().value())
                &&& final(state).value().root == Some(candidate_key(proposed.unwrap()))
            },
            proposed.is_none() && encoding.record_id(next.1) ==> {
                &&& final(state).value().publication() == old(state).value().publication()
                &&& final(state).value().root == old(state).value().root
            },
            !encoding.record_id(next.1) ==> final(state).value().publication().is_none(),
    {
        if proposed.is_some() {
            let tracked mut publication = proposed.tracked_unwrap();
            let key = candidate_key(publication);
            let old = state.value();
            if old.used.dom().contains(key) {
                let tracked earlier = self.used_right(key, old.used[key], state);
                publication.unique(earlier);
                assert(false);
            }
            self.unused_publication(key, state);
            self.publish(publication, tip, state, publication);
        } else if next.1 == encoding.empty_id() {
            self.clear(state);
        } else {
            state.value().forward(before, after);
        }
    }
}

} // verus!
