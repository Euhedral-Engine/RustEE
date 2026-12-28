// verus: proven
//! Cursor and suffix transitions backed by live member custody.

use super::super::epoch::Epoch;
use super::super::link::NextLink;
use super::super::word::{END, INIT};
use super::backings::{
    BackingPred, BackingState, MemberHandle, MemberId, ReleasedBacking, released_for,
};
use super::chain::{LinkDirectory, OwnedChain, owns_write, top};
use super::epoch_links::{EpochBinding, EpochLinks, SuffixWalk, SuffixWitness};
use super::epoch_presence::epoch_presence;
use super::epoch_refs::EpochIdentity;
use super::epoch_word::{EpochAccess, EpochRegion, EpochReset, epoch_last};
use super::link_model::{LinkOwner, SeenLink};
use super::pending::{
    BackedDrain, DrainEntitlement, PendingBinding, PendingEpoch, PendingPop, PendingSeal,
    PendingSuffix,
};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool::banked_lifo) tracked enum CursorUser<'a> {
    Pop(tracked &'a PendingPop),
    Drain(tracked &'a DrainEntitlement),
}

impl CursorUser<'_> {
    pub(in crate::pool::banked_lifo) open spec fn domain(self) -> (LinkDirectory, u32) {
        match self {
            Self::Pop(pop) => pop.domain(),
            Self::Drain(drain) => drain.domain(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn permits(self, epoch: EpochIdentity, instance: Option<InstanceId>,
        domain: Option<(LinkDirectory, u32)>, mask: u64, order: Ordering,
    ) -> bool {
        &&& domain == Some(self.domain())
        &&& match self {
            Self::Pop(pop) => pop.epoch() == epoch && Some(pop.instance()) == instance
                && mask == 0 && order == Ordering::Acquire,
            Self::Drain(drain) => drain.epoch() == epoch && Some(drain.instance()) == instance
                && mask == (drain.cut() as u64) << 32 && drain.cut() > 0 && order == Ordering::AcqRel,
        }
    }
}

pub(in crate::pool::banked_lifo) tracked struct CursorObservation {
    pub(in crate::pool::banked_lifo) tracked present: epoch_presence::published,
    pub(in crate::pool::banked_lifo) tracked binding: PendingBinding,
    pub(in crate::pool::banked_lifo) tracked seal: Option<PendingSeal>,
    pub(in crate::pool::banked_lifo) tracked suffix: Option<PendingSuffix>,
    pub(in crate::pool::banked_lifo) ghost word: u64,
    pub(in crate::pool::banked_lifo) ghost point: AtomicPointsTo<u64>,
    pub(in crate::pool::banked_lifo) tracked read: epoch_presence::cursor_reads,
}

impl CursorObservation {
    pub(in crate::pool::banked_lifo) open spec fn at(self) -> nat { self.read.element().1 }

    pub(in crate::pool::banked_lifo) open spec fn rank(self) -> nat { self.read.element().2.1 }

    pub(in crate::pool::banked_lifo) open spec fn ready(self, epoch: &Epoch, access: EpochAccess, view: ThreadView) -> bool {
        let reset = epoch.access_reset(access);
        let data = self.binding.value();
        let cut = (self.word >> 32) as u32;
        &&& self.present.instance_id() == epoch.presence_id()
        &&& self.present.element() == reset.cursor.last
        &&& self.read.instance_id() == epoch.presence_id()
        &&& self.read.element().0 == reset.cursor.last
        &&& self.read.element().2.0 == self.word
        &&& reset.cursor.last < self.at()
        &&& self.point.loc() == epoch.cursor_loc()
        &&& self.point.hist().contains_timestamp(self.at())
        &&& self.point.hist().value(self.at()) == self.word
        &&& self.point.get_timestamp(view).is_some()
        &&& self.at() <= self.point.get_timestamp(view).unwrap()
        &&& self.binding.instance_id() == reset.pending.unwrap() && reset.pending.is_some()
        &&& data.identity == epoch.access_identity(access)
        &&& reset.domain == Some((data.directory, data.limit))
        &&& view.contains(data.origin)
        &&& (self.word as u32) < data.limit
        &&& cut > 0 ==> {
            &&& cut == data.cut && self.seal.is_some()
            &&& self.seal.unwrap().instance_id() == self.binding.instance_id()
            &&& self.suffix.is_some() ==> self.suffix.unwrap().instance_id() == self.binding.instance_id()
            &&& self.suffix.is_none() ==> self.word as u32 == self.seal.unwrap().value().1
        }
    }
}

pub tracked struct EpochNotices {
    pub tracked binding: PendingBinding,
    pub tracked seal: Option<PendingSeal>,
    pub tracked suffix: Option<PendingSuffix>,
}

impl EpochNotices {
    pub(in crate::pool::banked_lifo) open spec fn valid(
        self, binding: EpochBinding, pending: PendingEpoch, seal: Option<(nat, u32)>,
        suffix: Option<SuffixWitness>,
    ) -> bool {
        &&& pending.binding() == Some(binding.data())
        &&& self.binding.instance_id() == binding.pending && self.binding.value() == binding.data()
        &&& self.seal.is_some() == seal.is_some()
        &&& pending.sealed() == seal
        &&& seal.is_some() ==> self.seal.unwrap().instance_id() == binding.pending
            && self.seal.unwrap().value() == seal.unwrap()
        &&& self.suffix.is_some() == suffix.is_some()
        &&& pending.installed() == if suffix.is_some() {
            Some((suffix.unwrap().timestamp, suffix.unwrap().slot))
        } else { None }
        &&& suffix.is_some() ==> self.suffix.unwrap().instance_id() == binding.pending
            && self.suffix.unwrap().value() == (suffix.unwrap().timestamp, suffix.unwrap().slot)
    }
}

pub tracked struct EpochSegments {
    pub ghost binding: EpochBinding,
    pub tracked links: EpochLinks,
    pub tracked pending: PendingEpoch,
    pub tracked notices: EpochNotices,
    pub ghost published: nat,
    pub ghost seal: Option<(nat, u32)>,
    pub ghost progress: Map<nat, (u64, nat)>,
}

impl EpochSegments {
    spec fn remaining(pending: nat, sealed: bool) -> nat {
        2 * pending + if sealed { 0nat } else { 1nat }
    }

    pub(in crate::pool::banked_lifo) open spec fn rank_at(self, at: nat) -> nat {
        self.progress[at].1
    }

    spec fn valid_progress(self, cursor: AtomicPointsTo<u64>) -> bool {
        let last = epoch_last(cursor);
        &&& self.progress.dom() == Set::<nat>::range(self.published, (last + 1) as nat)
        &&& self.rank_at(last) == Self::remaining(self.pending.pending(), self.seal.is_some())
        &&& forall|at: nat| self.published <= at <= last ==> {
            let entry = #[trigger] self.progress[at];
            entry.0 == cursor.hist().value(at)
        }
        &&& forall|earlier: nat, later: nat| self.published <= earlier <= later <= last ==> {
            let older = #[trigger] self.progress[earlier];
            let newer = #[trigger] self.progress[later];
            &&& older.1 >= newer.1
            &&& older.0 != newer.0 ==> older.1 > newer.1
        }
    }

    pub(in crate::pool::banked_lifo) proof fn progress_at(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset, at: nat,
    )
        requires self.valid(cursor, suffix, reset), self.published <= at <= epoch_last(cursor),
        ensures self.progress.get(at) == Some((cursor.hist().value(at), self.rank_at(at))),
    {
        reveal(EpochSegments::valid);
    }

    pub(in crate::pool::banked_lifo) proof fn progress_across(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset, prior: nat, at: nat,
    )
        requires self.valid(cursor, suffix, reset), self.published <= prior <= at <= epoch_last(cursor),
        ensures
            self.rank_at(prior) >= self.rank_at(at),
            cursor.hist().value(prior) != cursor.hist().value(at) ==> self.rank_at(prior) > self.rank_at(at),
    {
        reveal(EpochSegments::valid);
        self.progress_at(cursor, suffix, reset, prior);
        self.progress_at(cursor, suffix, reset, at);
    }

    pub(in crate::pool::banked_lifo) open spec fn accounts_for(
        binding: EpochBinding, links: EpochLinks, pending: PendingEpoch,
    ) -> bool {
        &&& pending.wf()
        &&& pending.epoch() == binding.identity && pending.instance() == binding.pending
        &&& pending.cut() == Some(binding.cut)
        &&& pending.domain() == (binding.directory, binding.limit)
        &&& pending.pending() == links.pending(binding.cut)
        &&& pending.suffix().is_some() ==> pending.suffix_order() == links.drain_order(binding.cut)
        &&& pending.suffix() ==
            if links.suffix_custody().is_some() || links.installed().is_none() && binding.cut > 0 {
                Some(binding.cut)
            } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn cursor_word(self, word: u64) -> bool {
        &&& word as u32 == self.links.front()
        &&& (word >> 32) as u32 == if self.seal.is_some() { self.binding.cut } else { 0 }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) closed spec fn valid(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    ) -> bool {
        let cursor_last = epoch_last(cursor);
        let suffix_last = epoch_last(suffix);
        &&& self.binding.bounded()
        &&& self.links.valid(self.binding)
        &&& Self::accounts_for(self.binding, self.links, self.pending)
        &&& self.notices.valid(self.binding, self.pending, self.seal, self.links.installed())
        &&& reset.pending == Some(self.binding.pending)
        &&& reset.domain == Some((self.binding.directory, self.binding.limit))
        &&& self.published == reset.cursor.last + 1 && self.published <= cursor_last
        &&& reset.suffix.last <= suffix_last
        &&& self.cursor_word(cursor.hist().value(cursor_last))
        &&& self.valid_progress(cursor)
        &&& self.seal.is_some() ==> {
            let (at, slot) = self.seal.unwrap();
            &&& self.published < at <= cursor_last
            &&& self.binding.cut > 0
            &&& self.links.installed().is_none() ==> self.links.front() == slot
        }
        &&& match self.links.installed() {
            None => forall|at: nat| reset.suffix.last <= at <= suffix_last ==>
                #[trigger] suffix.hist().value(at) == INIT,
            Some(witness) => {
                &&& self.seal.is_some()
                &&& reset.suffix.last < witness.timestamp <= suffix_last
                &&& witness.slot < self.binding.limit
                &&& forall|at: nat| reset.suffix.last <= at <= suffix_last ==>
                    #[trigger] suffix.hist().value(at) ==
                        if at < witness.timestamp { INIT } else { witness.slot }
            },
        }
        &&& forall|at: nat| self.published <= at <= cursor_last ==> {
            let word = #[trigger] cursor.hist().value(at);
            let cut = (word >> 32) as u32;
            &&& ((word as u32) < self.binding.limit || word as u32 == END)
            &&& word as u32 == END ==> self.links.pending(self.binding.cut) == 0
            &&& cut == if self.seal.is_some() && self.seal.unwrap().0 <= at { self.binding.cut } else { 0 }
            &&& cursor.hist().thread_view(at).contains(self.binding.origin)
            &&& self.seal.is_some() && self.seal.unwrap().0 <= at
                && self.links.installed().is_none() ==> word as u32 == self.seal.unwrap().1
        }
    }

    pub(in crate::pool::banked_lifo) proof fn facts(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    )
        requires self.valid(cursor, suffix, reset),
        ensures
            self.binding.bounded(), self.links.valid(self.binding),
            Self::accounts_for(self.binding, self.links, self.pending),
            self.notices.valid(self.binding, self.pending, self.seal, self.links.installed()),
            reset.pending == Some(self.binding.pending),
            reset.domain == Some((self.binding.directory, self.binding.limit)),
            self.published == reset.cursor.last + 1 && self.published <= epoch_last(cursor),
            self.cursor_word(cursor.hist().value(epoch_last(cursor))),
            self.links.installed().is_some() ==> {
                let witness = self.links.installed().unwrap();
                &&& witness.slot < self.binding.limit
                &&& reset.suffix.last < witness.timestamp <= epoch_last(suffix)
            },
            self.seal.is_some() ==> self.binding.cut > 0,
            self.seal.is_some() && self.links.installed().is_none() ==> self.links.front() == self.seal.unwrap().1,
    {
        reveal(EpochSegments::valid);
    }

    pub(in crate::pool::banked_lifo) proof fn read_cursor(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset, at: nat,
    )
        requires self.valid(cursor, suffix, reset), self.published <= at <= epoch_last(cursor),
            cursor.hist().contains_timestamp(at),
        ensures
            cursor.hist().thread_view(at).contains(self.binding.origin),
            (cursor.hist().value(at) as u32) < self.binding.limit || cursor.hist().value(at) as u32 == END,
            cursor.hist().value(at) as u32 == END ==> self.links.pending(self.binding.cut) == 0,
            (cursor.hist().value(at) >> 32) as u32 ==
                if self.seal.is_some() && self.seal.unwrap().0 <= at { self.binding.cut } else { 0 },
            self.seal.is_some() && self.seal.unwrap().0 <= at && self.links.installed().is_none() ==>
                cursor.hist().value(at) as u32 == self.seal.unwrap().1,
    {
        reveal(EpochSegments::valid);
        let word = cursor.hist().value(at);
        assert((word as u32) < self.binding.limit || word as u32 == END);
    }

    pub(in crate::pool::banked_lifo) proof fn read_suffix(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset, at: nat,
    )
        requires self.valid(cursor, suffix, reset), reset.suffix.last <= at <= epoch_last(suffix),
            suffix.hist().contains_timestamp(at),
        ensures
            suffix.hist().value(at) == if self.links.installed().is_some()
                && self.links.installed().unwrap().timestamp <= at { self.links.installed().unwrap().slot } else { INIT },
            at == epoch_last(suffix) && self.links.installed().is_some() ==>
                self.links.installed().unwrap().timestamp <= at,
    {
        reveal(EpochSegments::valid);
    }

    pub(in crate::pool::banked_lifo) proof fn publish(
        tracked chain: OwnedChain, tracked mut pending: PendingEpoch, binding: EpochBinding, reset: EpochReset,
        prior: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>,
        event: UpdateData, next: u64,
    ) -> (tracked result: Self)
        requires
            binding.bounded(), chain.valid(binding.directory, binding.origin),
            chain.attached(binding.attachment, binding.ordinal, binding.origin),
            binding.cut <= chain.order.len(),
            Self::accounts_for(binding, EpochLinks::unsplit(chain), pending), reset.pending == Some(binding.pending),
            pending.binding().is_none(), pending.sealed().is_none(), pending.installed().is_none(),
            reset.domain == Some((binding.directory, binding.limit)),
            forall|at: nat| reset.cursor.last <= at <= epoch_last(prior) ==>
                #[trigger] prior.hist().value(at) == INIT as u64,
            forall|at: nat| reset.suffix.last <= at <= epoch_last(suffix) ==>
                #[trigger] suffix.hist().value(at) == INIT,
            reset.cursor.last == epoch_last(prior), reset.suffix.last <= epoch_last(suffix),
            (EpochRegion { first: reset.cursor.last, last: epoch_last(prior) }).covers(prior.hist()),
            (EpochRegion { first: reset.suffix.last, last: epoch_last(suffix) }).covers(suffix.hist()),
            epoch_last(prior) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            next as u32 == top(chain.order), (next >> 32) as u32 == 0,
            event.store_message_view.contains(binding.origin),
            store_insert_history(prior, after, next, event.load_timestamp + 1, event.store_message_view),
        ensures
            result.valid(after, suffix, reset),
            result.binding == binding, result.links == EpochLinks::unsplit(chain),
            result.pending.same_membership(pending),
            result.published == event.load_timestamp + 1, result.seal.is_none(),
    {
        reveal(EpochSegments::valid);
        let at = event.load_timestamp + 1;
        let slot = top(chain.order);
        assert(slot < binding.limit || slot == END) by {
            if chain.order.len() > 0 {
                assert(owns_write(binding.directory, slot as nat, chain.owners[slot as nat], binding.origin));
            }
        }
        assert(after.hist().value(at) == next);
        assert(after.hist().thread_view(at) == event.store_message_view);
        let tracked bound = pending.bind(binding.data());
        let tracked notices = EpochNotices { binding: bound, seal: None, suffix: None };
        let tracked links = EpochLinks { whole: Some(chain), prefix: None, suffix: None, witness: None };
        let rank = Self::remaining(pending.pending(), false);
        let progress = Map::empty().insert(at, (next, rank));
        assert(progress.dom() =~= Set::<nat>::range(at, (epoch_last(after) + 1) as nat));
        Self { binding, links, pending, notices, published: at, seal: None, progress }
    }

    #[verifier::rlimit(12)]
    pub(in crate::pool::banked_lifo) proof fn apply_cursor_mask(
        tracked self, tracked user: &CursorUser, registry: InstanceId,
        reset: EpochReset, before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>,
        suffix: AtomicPointsTo<u32>, word: u64, mask: u64, order: Ordering, event: UpdateData,
    ) -> (tracked result: Self)
        requires
            self.valid(before, suffix, reset), self.pending.covered(registry),
            user.permits(self.binding.identity, Some(self.binding.pending),
                Some((self.binding.directory, self.binding.limit)), mask, order),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            before.hist().contains_timestamp(event.load_timestamp),
            word == before.hist().value(event.load_timestamp),
            store_insert_history(before, after, word | mask, event.load_timestamp + 1, event.store_message_view),
            event.load_message_view == before.hist().thread_view(event.load_timestamp),
            event.store_message_view.contains(event.load_message_view),
        ensures
            result.valid(after, suffix, reset), result.pending.covered(registry),
            result.binding == self.binding, result.published == self.published,
            result.published <= event.load_timestamp + 1,
            event.store_message_view.contains(result.binding.origin),
            ((word | mask) as u32) < result.binding.limit,
            mask != 0 ==> ((word | mask) >> 32) as u32 == (mask >> 32) as u32,
            self.progress.submap_of(result.progress),
    {
        self.facts(before, suffix, reset);
        self.read_cursor(before, suffix, reset, event.load_timestamp);
        let old = self;
        let tracked EpochSegments { links, mut pending, mut notices, .. } = self;
        let previously_sealed = old.seal.is_some();
        let seal = mask != 0 && !previously_sealed;
        links.front_bound(old.binding);
        match *user {
            CursorUser::Pop(pop) => pending.observe_pop(pop),
            CursorUser::Drain(drain) => {
                pending.observe_drain(drain);
                assert(old.binding.cut == drain.cut());
                if seal {
                    notices.seal = Some(pending.seal(event.load_timestamp + 1, links.front()));
                }
            },
        }
        assert(pending.same_membership(old.pending));
        let cut = old.binding.cut;
        assert(pending.pending() > 0 || cut > 0);
        if links.whole.is_some() {
            let chain = links.whole.unwrap();
            assert(chain.order.len() > 0);
            assert(chain.order.contains(links.front()));
            assert(old.binding.directory.dom().contains(links.front() as nat));
        } else if links.pending(cut) == 0 {
            assert(links.front() == links.installed().unwrap().slot);
        }
        assert(links.front() < old.binding.limit);
        assert((word | mask) as u32 == word as u32) by (bit_vector)
            requires mask == 0 || mask == (cut as u64) << 32,;
        assert(((word | mask) >> 32) as u32 == if seal || previously_sealed { cut } else { 0 }) by (bit_vector)
            requires
                (word >> 32) as u32 == if previously_sealed { cut } else { 0 },
                mask == 0 || mask == (cut as u64) << 32,
                seal == (mask != 0 && !previously_sealed),
            ;
        assert(mask != 0 ==> (mask >> 32) as u32 == cut) by (bit_vector)
            requires mask == 0 || mask == (cut as u64) << 32,;
        assert(!seal ==> (word | mask) == word) by (bit_vector)
            requires
                (word >> 32) as u32 == if previously_sealed { cut } else { 0 },
                mask == 0 || mask == (cut as u64) << 32,
                seal == (mask != 0 && !previously_sealed),
            ;
        Self::advance_cursor(old, reset, before, after, suffix, word | mask, event, seal, links, pending, notices)
    }

    pub(in crate::pool::banked_lifo) proof fn complete_pop(
        tracked self, tracked observed: &CursorObservation, tracked pop: PendingPop,
        tracked backing: &mut BackingState, registry: InstanceId, tracked handle: MemberHandle,
        tracked successor: SeenLink, tracked installed: Option<&PendingSuffix>,
        read_view: ThreadView, view: ThreadView, reset: EpochReset,
        before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>,
        event: UpdateData, next: u64,
    ) -> (tracked result: (Self, LinkOwner, ReleasedBacking))
        requires
            self.pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            handle.instance_id() == registry, handle.key() == self.pending.support_key(MemberId::Pop(pop.id())),
            !handle.value().departing(),
            self.valid(before, suffix, reset), self.pending.owns_pop(pop),
            observed.binding.instance_id() == self.binding.pending,
            observed.word == before.hist().value(event.load_timestamp),
            view.contains(read_view), read_view.contains(observed.binding.value().origin),
            installed.is_some() == ((observed.word >> 32) as u32 > 0),
            installed.is_some() ==> installed.unwrap().instance_id() == self.binding.pending,
            observed.binding.value().directory.dom().contains(observed.word as u32 as nat),
            successor.point.loc() == observed.binding.value().directory[observed.word as u32 as nat].0,
            successor.receipt.instance_id() == observed.binding.value().directory[observed.word as u32 as nat].1,
            successor.witnessed(),
            successor.point.get_timestamp(read_view).is_some() ==>
                successor.point.get_timestamp(read_view).unwrap() <= successor.load.timestamp,
            next as u32 == successor.receipt.element().1,
            (next >> 32) as u32 == (observed.word >> 32) as u32,
            epoch_last(before) == event.load_timestamp, epoch_last(after) == event.load_timestamp + 1,
            event.load_message_view == before.hist().thread_view(event.load_timestamp),
            event.store_message_view.contains(event.load_message_view),
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            result.0.pending.covered(registry), released_for(result.2, handle),
            result.0.valid(after, suffix, reset), result.0.binding == self.binding,
            self.progress.submap_of(result.0.progress),
            result.1.write.value().at == successor.load.timestamp,
            result.1.write.value().successor == successor.receipt.element().1,
            result.1.write.value().successor == next as u32,
            owns_write(observed.binding.value().directory, observed.word as u32 as nat, result.1, view),
            result.1.attached_to(observed.binding.value().attachment, observed.word as u32 as nat,
                observed.binding.value().ordinal, view),
    {
        self.facts(before, suffix, reset);
        let prior = self;
        let tracked (rest, pending, notices, owner, released) =
            self.take_cursor_link(observed, pop, backing, registry, handle, successor, installed, read_view, view);
        let tracked result = Self::advance_cursor(
            prior, reset, before, after, suffix, next, event, false, rest, pending, notices,
        );
        (result, owner, released)
    }

    #[verifier::rlimit(10)]
    proof fn take_cursor_link(
        tracked self, tracked observed: &CursorObservation, tracked pop: PendingPop,
        tracked backing: &mut BackingState, registry: InstanceId, tracked handle: MemberHandle,
        tracked successor: SeenLink, tracked installed: Option<&PendingSuffix>,
        read_view: ThreadView, view: ThreadView,
    ) -> (tracked result: (EpochLinks, PendingEpoch, EpochNotices, LinkOwner, ReleasedBacking))
        requires
            self.pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            handle.instance_id() == registry, handle.key() == self.pending.support_key(MemberId::Pop(pop.id())),
            !handle.value().departing(),
            self.links.valid(self.binding), self.binding.bounded(),
            Self::accounts_for(self.binding, self.links, self.pending),
            self.notices.valid(self.binding, self.pending, self.seal, self.links.installed()),
            self.cursor_word(observed.word), self.seal.is_some() ==> self.binding.cut > 0,
            self.links.installed().is_some() ==> self.links.installed().unwrap().slot < self.binding.limit,
            self.pending.owns_pop(pop),
            observed.binding.instance_id() == self.binding.pending,
            view.contains(read_view), read_view.contains(observed.binding.value().origin),
            installed.is_some() == ((observed.word >> 32) as u32 > 0),
            installed.is_some() ==> installed.unwrap().instance_id() == self.binding.pending,
            observed.binding.value().directory.dom().contains(observed.word as u32 as nat),
            successor.point.loc() == observed.binding.value().directory[observed.word as u32 as nat].0,
            successor.receipt.instance_id() == observed.binding.value().directory[observed.word as u32 as nat].1,
            successor.witnessed(),
            successor.point.get_timestamp(read_view).is_some() ==>
                successor.point.get_timestamp(read_view).unwrap() <= successor.load.timestamp,
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            result.1.covered(registry), released_for(result.4, handle),
            result.0.valid(self.binding), result.0.installed() == self.links.installed(),
            self.links.pending(self.binding.cut) > 0,
            result.1.pending() + 1 == self.pending.pending(),
            result.0.front() == successor.receipt.element().1,
            result.0.front() < self.binding.limit || result.0.front() == END,
            self.seal.is_some() ==> self.links.installed().is_some(),
            Self::accounts_for(self.binding, result.0, result.1),
            result.2.valid(self.binding, result.1, self.seal, result.0.installed()),
            result.3.write.value().at == successor.load.timestamp,
            result.3.write.value().successor == successor.receipt.element().1,
            owns_write(observed.binding.value().directory, observed.word as u32 as nat, result.3, view),
            result.3.attached_to(observed.binding.value().attachment, observed.word as u32 as nat,
                observed.binding.value().ordinal, view),
    {
        let prior = self;
        let tracked EpochSegments { links, mut pending, notices, .. } = self;
        pending.agree_binding(&observed.binding);
        if installed.is_some() {
            pending.agree_suffix(installed.tracked_unwrap());
        }
        pending.observe_pop(&pop);
        assert(links.pending(prior.binding.cut) > 0);
        links.front_bound(prior.binding);
        assert(links.front() == observed.word as u32);
        assert(prior.seal.is_some() ==> links.installed().is_some());
        let owner = links.owner();
        owner.point.get_timestamp_monotonic(read_view, prior.binding.origin);
        successor.point.get_timestamp_loc(owner.point, read_view);
        let tracked (rest, owned) = links.pop(prior.binding, &successor, read_view, view);
        let tracked member = pending.withdraw_support(registry, MemberId::Pop(pop.id()));
        let tracked (issue, completed) = BackingPred::complete(backing, member, handle);
        let tracked spent = pending.remove_pop(pop, issue);
        let tracked released = BackingPred::join_spent(backing, completed, spent, pending.share_model());
        rest.front_bound(prior.binding);
        (rest, pending, notices, owned, released)
    }

    pub(in crate::pool::banked_lifo) proof fn advance_cursor(
        old: Self, reset: EpochReset, before: AtomicPointsTo<u64>,
        after: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, next: u64,
        event: UpdateData, seal: bool, tracked links: EpochLinks, tracked pending: PendingEpoch,
        tracked notices: EpochNotices,
    ) -> (tracked result: Self)
        requires
            old.valid(before, suffix, reset),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
            event.load_message_view == before.hist().thread_view(event.load_timestamp),
            event.store_message_view.contains(event.load_message_view),
            links.valid(old.binding), links.installed() == old.links.installed(),
            Self::accounts_for(old.binding, links, pending),
            next as u32 == links.front(),
            old.links.pending(old.binding.cut) == 0 ==> links.pending(old.binding.cut) == 0,
            pending.pending() <= old.pending.pending(),
            !seal && next != before.hist().value(event.load_timestamp) ==>
                pending.pending() < old.pending.pending(),
            notices.valid(old.binding, pending,
                if seal { Some((event.load_timestamp + 1, links.front())) } else { old.seal },
                links.installed()),
            (next as u32) < old.binding.limit || next as u32 == END,
            if seal {
                &&& old.seal.is_none() && old.binding.cut > 0
                &&& links == old.links
                &&& (next >> 32) as u32 == old.binding.cut
            } else {
                &&& (next >> 32) as u32 == if old.seal.is_some() { old.binding.cut } else { 0 }
                &&& old.seal.is_some() && links.installed().is_none() ==> links == old.links
            },
        ensures
            result.valid(after, suffix, reset),
            result.binding == old.binding, result.published == old.published,
            result.links == links, result.pending == pending,
            old.progress.submap_of(result.progress),
            result.seal == if seal { Some((event.load_timestamp + 1, links.front())) } else { old.seal },
    {
        reveal(EpochSegments::valid);
        let at = event.load_timestamp + 1;
        links.front_bound(old.binding);
        let last = event.load_timestamp;
        let sealed = if seal { Some((at, links.front())) } else { old.seal };
        let rank = Self::remaining(pending.pending(), sealed.is_some());
        let progress = old.progress.insert(at, (next, rank));
        assert(progress.dom() =~= Set::<nat>::range(old.published, (at + 1) as nat));
        assert(old.progress.submap_of(progress));
        assert(old.progress[last].0 == before.hist().value(last));
        assert(old.rank_at(last) >= rank);
        assert(old.progress[last].0 != next ==> old.rank_at(last) > rank);
        assert forall|earlier: nat, later: nat| old.published <= earlier <= later <= at implies {
            let older = #[trigger] progress[earlier];
            let newer = #[trigger] progress[later];
            &&& older.1 >= newer.1
            &&& older.0 != newer.0 ==> older.1 > newer.1
        } by {
            if later < at {
                assert(old.progress[earlier].1 >= old.progress[later].1);
            } else if earlier < at {
                assert(old.progress[earlier].1 >= old.progress[last].1);
                assert(old.progress[earlier].0 != old.progress[last].0 ==>
                    old.progress[earlier].1 > old.progress[last].1);
            }
        }
        assert forall|time: nat| old.published <= time <= at implies
            (#[trigger] progress[time]).0 == after.hist().value(time) by {
            if time != at {
                assert(after.hist().value(time) == before.hist().value(time));
            }
        }
        let tracked result = Self {
            binding: old.binding, links, pending, notices, published: old.published,
            seal: sealed, progress,
        };
        assert forall|time: nat| old.published <= time <= at implies {
            let word = #[trigger] after.hist().value(time);
            let cut = (word >> 32) as u32;
            &&& ((word as u32) < old.binding.limit || word as u32 == END)
            &&& word as u32 == END ==> links.pending(old.binding.cut) == 0
            &&& cut == if result.seal.is_some() && result.seal.unwrap().0 <= time { result.binding.cut } else { 0 }
            &&& after.hist().thread_view(time).contains(result.binding.origin)
            &&& result.seal.is_some() && result.seal.unwrap().0 <= time
                && result.links.installed().is_none() ==> word as u32 == result.seal.unwrap().1
        } by {
            if time == at {
                assert(after.hist().value(at) == next);
                assert(after.hist().thread_view(at) == event.store_message_view);
                assert(before.hist().thread_view(event.load_timestamp).contains(old.binding.origin));
            } else {
                assert(after.hist().value(time) == before.hist().value(time));
                assert(after.hist().thread_view(time) == before.hist().thread_view(time));
            }
        }
        result
    }

    #[verifier::rlimit(9)]
    pub(in crate::pool::banked_lifo) proof fn install_cut(
        tracked self, reset: EpochReset, cursor: AtomicPointsTo<u64>, before: AtomicPointsTo<u32>,
        after: AtomicPointsTo<u32>, next: u32, event: UpdateData,
    ) -> (tracked result: Self)
        requires
            self.valid(cursor, before, reset),
            self.seal.is_some(), self.links.installed().is_none(),
            next < self.binding.limit,
            self.links.whole.is_some(),
            next == self.links.whole.unwrap().order[(self.links.whole.unwrap().order.len() - self.binding.cut) as int],
            (EpochRegion { first: reset.suffix.last, last: epoch_last(before) }).covers(before.hist()),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
        ensures
            result.valid(cursor, after, reset), result.binding == self.binding,
            result.progress == self.progress,
            result.pending.same_membership(self.pending),
            result.links.installed().is_some(), result.links.installed().unwrap().slot == next,
            result.links.installed().unwrap().timestamp == event.load_timestamp + 1,
    {
        self.facts(cursor, before, reset);
        let old = self;
        let tracked EpochSegments { links, mut pending, mut notices, .. } = self;
        let at = event.load_timestamp + 1;
        let tracked split = links.install(old.binding, at);
        notices.suffix = Some(pending.publish_suffix(at, next));
        Self::advance_suffix(old, split, pending, notices, reset, cursor, before, after, next, event)
    }

    pub(in crate::pool::banked_lifo) proof fn advance_suffix(
        old: Self, tracked links: EpochLinks, tracked pending: PendingEpoch, tracked notices: EpochNotices,
        reset: EpochReset, cursor: AtomicPointsTo<u64>,
        before: AtomicPointsTo<u32>, after: AtomicPointsTo<u32>, next: u32, event: UpdateData,
    ) -> (tracked result: Self)
        requires
            old.valid(cursor, before, reset), links.valid(old.binding),
            notices.valid(old.binding, pending, old.seal, links.installed()),
            Self::accounts_for(old.binding, links, pending),
            (EpochRegion { first: reset.suffix.last, last: epoch_last(before) }).covers(before.hist()),
            links.front() == old.links.front(),
            links.pending(old.binding.cut) == old.links.pending(old.binding.cut),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
            if links.installed() == old.links.installed() {
                next == before.hist().value(event.load_timestamp)
            } else {
                &&& old.links.installed().is_none() && links.installed().is_some()
                &&& old.seal.is_some()
                &&& links.installed().unwrap().timestamp == event.load_timestamp + 1
                &&& links.installed().unwrap().slot == next && next < old.binding.limit
            },
        ensures
            result.valid(cursor, after, reset),
            result.binding == old.binding, result.published == old.published, result.seal == old.seal,
            result.progress == old.progress,
            result.links == links, result.pending == pending,
    {
        reveal(EpochSegments::valid);
        let at = event.load_timestamp + 1;
        let timestamp = if links.installed().is_some() { links.installed().unwrap().timestamp } else { at + 1 };
        let value = if links.installed().is_some() { links.installed().unwrap().slot } else { INIT };
        assert forall|time: nat| reset.suffix.last <= time <= at implies
            #[trigger] after.hist().value(time) == if time < timestamp { INIT } else { value } by {
            if time == at {
                assert(after.hist().value(at) == next);
                if links.installed() == old.links.installed() {
                    assert(before.hist().value(event.load_timestamp) == next);
                    if old.links.installed().is_none() {
                        assert(before.hist().value(event.load_timestamp) == INIT);
                    } else {
                        let witness = old.links.installed().unwrap();
                        assert(before.hist().value(event.load_timestamp) == witness.slot);
                    }
                }
            } else {
                assert(before.hist().contains_timestamp(time));
                assert(after.hist().value(time) == before.hist().value(time));
            }
        }
        assert forall|time: nat| reset.suffix.last <= time <= at && links.installed().is_none() implies
            #[trigger] after.hist().value(time) == INIT by {}
        Self { binding: old.binding, links, pending, notices, published: old.published, seal: old.seal, progress: old.progress }
    }

    proof fn preserve_custody_change(
        self, old: Self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    )
        requires
            old.valid(cursor, suffix, reset), self.binding == old.binding,
            self.published == old.published, self.seal == old.seal, self.progress == old.progress,
            self.links.front() == old.links.front(),
            self.links.pending(self.binding.cut) == old.links.pending(old.binding.cut),
            self.links.installed() == old.links.installed(),
            self.links.valid(self.binding), Self::accounts_for(self.binding, self.links, self.pending),
            self.notices.valid(self.binding, self.pending, self.seal, self.links.installed()),
        ensures self.valid(cursor, suffix, reset),
    {
        reveal(EpochSegments::valid);
    }

    #[verifier::rlimit(12)]
    pub(in crate::pool::banked_lifo) proof fn checkout_suffix(
        tracked self, tracked drain: Option<BackedDrain>, view: ThreadView,
        tracked backing: &mut BackingState, registry: InstanceId,
        cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    ) -> (tracked out: (Self, Option<PendingSuffix>, Option<OwnedChain>, Option<BackedDrain>, Option<ReleasedBacking>))
        requires
            self.pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            self.valid(cursor, suffix, reset), view.contains(self.binding.origin),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& self.pending.owns_drain(ticket)
                &&& handle.instance_id() == registry
                &&& handle.key() == self.pending.support_key(MemberId::Drain)
            },
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            out.0.pending.covered(registry), out.4.is_some() == out.2.is_some(),
            out.4.is_some() ==> released_for(out.4.unwrap(), drain.unwrap().1),
            out.0.valid(cursor, suffix, reset), out.0.binding == self.binding,
            out.0.progress == self.progress,
            out.0.links.installed() == self.links.installed(),
            out.1.is_some() == self.links.installed().is_some(),
            out.1.is_some() ==> {
                let witness = self.links.installed().unwrap();
                &&& out.1.unwrap().value() == (witness.timestamp, witness.slot)
                &&& out.1.unwrap().instance_id() == self.binding.pending
            },
            out.2.is_some() == (out.1.is_some() && drain.is_some()),
            out.2.is_some() ==> {
                let chain = out.2.unwrap();
                &&& chain.valid(self.binding.directory, view)
                &&& chain.attached(self.binding.attachment, self.binding.ordinal, view)
                &&& chain.order == drain.unwrap().0.order()
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.order.len() == self.binding.cut
                &&& top(chain.order) == out.1.unwrap().value().1
            },
            out.3 == if out.1.is_none() { drain } else { None },
    {
        self.facts(cursor, suffix, reset);
        if self.notices.suffix.is_none() {
            return (self, None, None, drain, None);
        }
        let tracked witness = self.notices.suffix.tracked_borrow().clone();
        if !drain.is_some() {
            return (self, Some(witness), None, None, None);
        }
        let tracked (ticket, handle) = drain.tracked_unwrap();
        let old = self;
        let tracked EpochSegments { binding, links, pending, notices, published, seal, progress } = self;
        let tracked (remaining, pending, chain, released) =
            Self::take_suffix_chain(binding, links, pending, ticket, view, backing, registry, handle);
        let tracked rest = Self { binding, links: remaining, pending, notices, published, seal, progress };
        rest.preserve_custody_change(old, cursor, suffix, reset);
        (rest, Some(witness), Some(chain), None, Some(released))
    }

    #[verifier::rlimit(10)]
    proof fn take_suffix_chain(
        binding: EpochBinding, tracked links: EpochLinks, tracked mut pending: PendingEpoch,
        tracked ticket: DrainEntitlement, view: ThreadView,
        tracked backing: &mut BackingState, registry: InstanceId, tracked handle: MemberHandle,
    ) -> (tracked result: (EpochLinks, PendingEpoch, OwnedChain, ReleasedBacking))
        requires
            pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            handle.instance_id() == registry, handle.key() == pending.support_key(MemberId::Drain),
            links.valid(binding), Self::accounts_for(binding, links, pending), pending.owns_drain(ticket),
            links.installed().is_some(), pending.installed().is_some(), view.contains(binding.origin),
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            result.1.covered(registry), released_for(result.3, handle),
            result.0.valid(binding), Self::accounts_for(binding, result.0, result.1),
            result.0.front() == links.front(), result.0.pending(binding.cut) == links.pending(binding.cut),
            result.0.installed() == links.installed(),
            result.1.binding() == pending.binding(), result.1.sealed() == pending.sealed(),
            result.1.installed() == pending.installed(),
            result.2.valid(binding.directory, view),
            result.2.attached(binding.attachment, binding.ordinal, view),
            result.2.order == ticket.order(),
            result.2.order.len() == ticket.cut(),
            result.2.order.len() == binding.cut,
            top(result.2.order) == links.installed().unwrap().slot,
    {
        pending.observe_drain(&ticket);
        assert(links.suffix_custody().is_some());
        assert(ticket.cut() == binding.cut);
        // Only a Pop can trade its reference for a direct epoch pin.
        backing.0.current_handle(handle.key(), handle.value(), &backing.1.0, &handle);
        let tracked member = pending.withdraw_support(registry, MemberId::Drain);
        let tracked (issue, completed) = BackingPred::complete(backing, member, handle);
        let tracked spent = pending.take_suffix(ticket, issue);
        let tracked released = BackingPred::join_spent(backing, completed, spent, pending.share_model());
        let tracked (remaining, chain) = links.take_suffix(binding);
        chain.preserve_view(binding.directory, binding.origin, view);
        chain.preserve_attached(binding.attachment, binding.ordinal, binding.origin, view);
        (remaining, pending, chain, released)
    }

    pub closed spec fn empty_for_retirement(self) -> bool {
        self.drained() && self.links.owns_no_links()
    }

    pub(in crate::pool::banked_lifo) proof fn prove_drained(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    )
        requires
            self.valid(cursor, suffix, reset),
            self.pending.pending() == 0, self.pending.suffix().is_none(),
        ensures self.empty_for_retirement(), self.drained(), self.links.owns_no_links(),
    {
        self.facts(cursor, suffix, reset);
        let links = self.links;
        assert(self.drained());
        let chain = if links.whole.is_some() { links.whole.unwrap() } else { links.prefix.unwrap().links };
        assert(chain.order.len() == 0);
        assert forall|slot: nat| #[trigger] chain.owners.dom().contains(slot) implies false by {
            assert(chain.order.contains(slot as u32));
        }
        assert(chain.owners.dom().is_empty());
    }

    pub(in crate::pool::banked_lifo) open spec fn drained(self) -> bool {
        &&& self.links.pending(self.binding.cut) == 0
        &&& self.links.suffix_custody().is_none()
        &&& self.links.installed().is_none() ==> self.binding.cut == 0
    }
}

} // verus!
