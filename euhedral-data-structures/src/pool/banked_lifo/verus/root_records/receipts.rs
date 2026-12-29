// verus: proven
//! Cohort root observations, comparison receipts, and decoding.

use super::super::super::custody::DebtSettlementReceipt;
use super::super::super::encoding::{Encoding, FIRST_EPOCH};
use super::super::super::references::ReferenceCount;
use super::super::super::tagged::census::CohortCensus;
use super::super::super::tagged::{EpochDeparture, TaggedHead, cohort_encoding};
use super::super::super::word::{END, UNINITIALIZED};
use super::super::super::{BankedLifo, LifoHead};
use super::super::active_chain::{EpochRegistration, root_epoch};
use super::super::backings::{BackingInvariant, ChargeTicket, SettledBacking};
use super::super::chain::{LinkDirectory, publication_in};
use super::super::debt_calls::{DebtCommitted, DebtOrigin};
use super::super::id_model::IdRelease;
use super::super::inventory::{WordObservation, bitmap_inventory};
use super::super::link_model::{LinkOwner, LinkPublication};
use super::super::metadata::MetadataKey;
use super::super::pending::BackedPop;
use super::super::refs_history::{PinUpdate, RawRecordPin};
use super::super::refs_model::{RawRetainer, RecordDecrement, RecordPublication, ReferenceUnits};
use super::super::rejected_records::RejectedHandoff;
use super::super::startup::RecordAllocation;
use super::super::{RawActorRight, SlotActor};
use super::{cohort_roots, has_predecessor, registered_publication};
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData, update_fail, update_success};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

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
    pub tracked settlement: DebtSettlementReceipt,
    pub tracked actor: Option<SlotActor>,
    pub tracked transferred_candidate: Option<RejectedHandoff>,
    pub tracked retired_candidate: Option<bitmap_inventory::samples>,
    pub ghost retainer: Option<RawRetainer>,
    pub tracked owner: Option<LinkOwner>,
    pub tracked retry: Option<(BackedPop, Option<ReferenceUnits>)>,
    pub tracked epoch_permit: Option<ChargeTicket>,
    pub tracked raw_permit: Option<RawActorRight>,
    pub tracked settled: Option<SettledBacking>,
    pub tracked comparison: Option<CohortCas>,
    pub ghost allocation: RecordAllocation,
    pub tracked miss: Option<crate::pool::banked_lifo::trusted::quota::MissInterval>,
    pub ghost census: crate::pool::banked_lifo::tagged::census::CohortCensus,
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
    pub tracked vacancy_sample: Option<bitmap_inventory::samples>,
    pub ghost entered: ThreadView,
    pub ghost compared: ThreadView,
    pub ghost released: Option<(RecordDecrement, Option<(IdRelease, ThreadView)>)>,
}

impl ClearedRoot {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, expected: u64, id: usize,
        observed: CohortMessage, finished: ThreadView,
    ) -> bool {
        &&& self.vacancy_sample.is_some() ==
            (self.released.is_some() && self.released.unwrap().1.is_some())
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
                    &&& bit.occupation == dec.subject.1.binding.occupation
                    &&& self.vacancy_sample.is_some()
                    &&& lifo.free_records.released_at_revision(id, bit, self.vacancy_sample.unwrap(), entered, finished)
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
                &&& self.cas.failed.is_some()
                &&& self.cas.failed.unwrap().instance_id() == head.fast.tagged.record_log_id()
                &&& self.cas.failed.unwrap().key() == self.cas.event.load_timestamp
                &&& self.cas.failed.unwrap().value().word == actual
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
        &&& self.inline == (pair.1 == crate::pool::banked_lifo::encoding::FIRST_EPOCH)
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

} // verus!
