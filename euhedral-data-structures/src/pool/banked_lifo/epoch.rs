// verus: proven
//! Reusable cursor and suffix fields of a detached epoch.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::epoch_count::EpochCount;
#[cfg(verus_keep_ghost)]
use super::epoch_count::{EpochPred, State as CountState};
use super::trusted::{EpochReset, EpochWriter};
use super::word::INIT;

#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::EpochZero;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{
    EpochAccess, EpochRegion, advance_epoch_word, epoch_last, reset_epoch_word, start_epoch_word,
};
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::FieldStamp;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Key = (CellId, CellId, Loc);
type Points = (AtomicPointsTo<u64>, AtomicPointsTo<u32>);
type Fields = (Points, GhostVarAuth<EpochReset>);
type Inv = ObjectiveInvariant<Key, Fields, FieldsPred>;

pub(super) struct Epoch {
    pub(super) refs: EpochCount,
    cursor: PAtomicWeakU64,
    suffix: PAtomicWeakU32,
    #[allow(dead_code, reason = "only proofs open the reset and field history invariant")]
    fields: Tracked<Inv>,
    #[allow(dead_code, reason = "only proofs borrow the first epoch's permanent writer")]
    permanent: Tracked<Option<EpochWriter>>,
}

struct FieldsPred;

impl InvariantPredicate<Key, Fields> for FieldsPred {
    closed spec fn inv(key: Key, fields: Fields) -> bool {
        let ((cursor, suffix), writer) = fields;
        let reset = writer@;
        &&& cursor.loc() == key.0 && suffix.loc() == key.1 && writer.id() == key.2
        &&& reset.cursor.point.loc() == key.0 && reset.suffix.point.loc() == key.1
        &&& (EpochRegion { first: reset.cursor.last, last: epoch_last(cursor) }).covers(cursor.hist())
        &&& (EpochRegion { first: reset.suffix.last, last: epoch_last(suffix) }).covers(suffix.hist())
        &&& cursor.hist().get(reset.cursor.last) == reset.cursor.point.hist().get(reset.cursor.last)
        &&& suffix.hist().get(reset.suffix.last) == reset.suffix.point.hist().get(reset.suffix.last)
    }
}

impl Epoch {
    pub(super) closed spec fn wf(&self) -> bool {
        let key = self.fields@.constant();
        &&& self.refs.wf()
        &&& self.ref_count().namespace() != self.namespace()
        &&& key.0 == self.cursor.loc() && key.1 == self.suffix.loc()
        &&& key.2 == self.ref_count().key().3
        &&& self.permanent@.is_some() ==> self.permanent@.unwrap().id() == key.2
    }

    pub(super) closed spec fn namespace(&self) -> int { self.fields@.namespace() }

    pub(super) closed spec fn ref_count(&self) -> &EpochCount { &self.refs }

    pub(super) closed spec fn permanent(&self) -> bool { self.permanent@.is_some() }

    pub(super) closed spec fn initial_seen(&self, view: ThreadView) -> bool {
        self.permanent@.is_some() && self.permanent@.unwrap()@.seen(view)
    }

    pub(super) open spec fn vacant(&self, zero: EpochZero, writer: EpochWriter, view: ThreadView) -> bool {
        &&& !self.permanent()
        &&& zero.acquired(self.ref_count().key().0, view)
        &&& writer.id() == self.ref_count().key().3 && writer@.seen(view)
    }
    pub(super) open spec fn can_access(&self, access: EpochAccess, view: ThreadView) -> bool {
        match access {
            EpochAccess::Permanent => self.initial_seen(view),
            EpochAccess::Counted(lease) => !self.permanent() && lease.acquired(self.ref_count().key().0, view),
        }
    }

    pub(super) closed spec fn cursor_loc(&self) -> CellId { self.cursor.loc() }

    pub(super) closed spec fn suffix_loc(&self) -> CellId { self.suffix.loc() }

    proof fn live_writer<'a>(
        tracked &'a self, tracked count: &'a CountState, tracked access: &EpochAccess, view: ThreadView,
    ) -> (tracked writer: &'a EpochWriter)
        requires self.wf(), self.can_access(*access, view), EpochPred::inv(self.ref_count().key(), *count),
        ensures writer.id() == self.ref_count().key().3, writer@.seen(view),
    {
        match access {
            EpochAccess::Permanent => self.permanent.borrow().tracked_borrow(),
            EpochAccess::Counted(lease) => self.refs.writer(count, *lease, view),
        }
    }

}

} // verus!

#[verus_verify]
impl Epoch {
    #[inline]
    #[verus_spec(epoch =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>,
            Ghost(limit): Ghost<int>, Ghost(permanent): Ghost<bool>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(Option<(EpochZero, EpochWriter)>, ViewSeen)>
        requires ns != refs_ns, 0 <= limit <= u64::MAX,
        ensures
            epoch.wf(), epoch.namespace() == ns, epoch.ref_count().namespace() == refs_ns,
            epoch.ref_count().key().1 == budget, epoch.ref_count().key().2 == limit, epoch.permanent() == permanent,
            created@.1@.contains(initial@),
            created@.0.is_some() == !permanent,
            if permanent { epoch.initial_seen(created@.1@) } else {
                let (zero, writer) = created@.0.unwrap();
                epoch.vacant(zero, writer, created@.1@)
            },
    )]
    pub(super) fn new() -> Self {
        proof_decl! {
            let tracked created;
            let tracked counted;
            let tracked (mut authority, mut writer) = GhostVarAuth::<EpochReset>::new(arbitrary());
        }
        let refs = {
            proof_with! { Ghost(refs_ns), Ghost(budget), Ghost(limit), Ghost(writer.id()), Tracked(initial) => Tracked(counted) }
            EpochCount::new()
        };
        let epoch = verus_exec_expr! {{
            let tracked (zero, view) = counted;
            let ghost counted_view = view@;
            let value = INIT as u64;
            let (cursor, Tracked(cursor_point), Tracked(view), Ghost(cursor_at)) = PAtomicWeakU64::new_incl(value, Tracked(view));
            let ghost cursor_view = view@;
            let (suffix, Tracked(suffix_point), Tracked(view), Ghost(suffix_at)) = PAtomicWeakU32::new_incl(INIT, Tracked(view));
            let ghost reset = EpochReset {
                cursor: FieldStamp { point: cursor_point, last: cursor_at },
                suffix: FieldStamp { point: suffix_point, last: suffix_at },
            };
            proof {
                start_epoch_word(cursor_point, cursor_at, value, cursor_view);
                start_epoch_word(suffix_point, suffix_at, INIT, view@);
                authority.update(&mut writer, reset);
                cursor_point.get_timestamp_monotonic(view@, cursor_view);
                zero.point.get_timestamp_monotonic(view@, counted_view);
            }
            let tracked fields = Inv::new(
                (cursor.loc(), suffix.loc(), writer.id()),
                ((cursor_point, suffix_point), authority),
                ns,
            );
            let tracked stored;
            proof {
                if permanent {
                    stored = Some(writer);
                    created = (None, view);
                } else {
                    stored = None;
                    created = (Some((zero, writer)), view);
                }
            }
            Self { refs, cursor, suffix, fields: Tracked(fields), permanent: Tracked(stored) }
        }};
        proof_with! { |= Tracked(created) }
        epoch
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<&EpochZero>,
            Tracked(writer): Tracked<&mut EpochWriter>
        requires self.wf(), self.vacant(*zero, *old(writer), old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@), self.vacant(*zero, *final(writer), final(vs)@),
            final(writer)@.cursor.point.hist().value(final(writer)@.cursor.last) == INIT as u64,
            final(writer)@.suffix.point.hist().value(final(writer)@.suffix.last) == INIT,
            final(writer)@.cursor.last > old(writer)@.cursor.last,
            final(writer)@.suffix.last > old(writer)@.suffix.last,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn reset(&self) {
        let initial_cursor = INIT as u64;
        proof_decl! { let ghost incoming = vs@; }
        verus_exec_expr! {{
            open_atomic_invariant!(self.fields.borrow().inner() => state => {
                let tracked ((mut cursor, other), mut authority) = state;
                let ghost entered = vs@;
                let ghost before = cursor;
                let Ghost(step) = self.cursor.store(initial_cursor, Ordering::Relaxed, Tracked(vs), Tracked(&mut cursor));
                proof {
                    authority.agree(writer);
                    let previous = writer@;
                    let region = EpochRegion { first: previous.cursor.last, last: epoch_last(before) };
                    previous.cursor.point.get_timestamp_loc(before, entered);
                    let next = reset_epoch_word(before, cursor, region, initial_cursor, step.timestamp, entered, step.message_view);
                    let reset = EpochReset { cursor: FieldStamp { point: cursor, last: next.first }, ..previous };
                    previous.forward(entered, vs@);
                    authority.update(writer, reset);
                    assert(writer@.cursor.point.hist().value(writer@.cursor.last) == INIT as u64);
                    state = ((cursor, other), authority);
                }
            });
            let ghost initialized_cursor = writer@.cursor;
            open_atomic_invariant!(self.fields.borrow().inner() => state => {
                let tracked ((other, mut suffix), mut authority) = state;
                let ghost entered = vs@;
                let ghost before = suffix;
                let Ghost(step) = self.suffix.store(INIT, Ordering::Relaxed, Tracked(vs), Tracked(&mut suffix));
                proof {
                    authority.agree(writer);
                    let previous = writer@;
                    let region = EpochRegion { first: previous.suffix.last, last: epoch_last(before) };
                    previous.suffix.point.get_timestamp_loc(before, entered);
                    let next = reset_epoch_word(before, suffix, region, INIT, step.timestamp, entered, step.message_view);
                    let reset = EpochReset { suffix: FieldStamp { point: suffix, last: next.first }, ..previous };
                    previous.forward(entered, vs@);
                    authority.update(writer, reset);
                    assert(writer@.cursor == initialized_cursor);
                    state = ((other, suffix), authority);
                }
            });
            proof {
                zero.point.get_timestamp_monotonic(vs@, incoming);
            }
        }};
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@), order == Ordering::Acquire || order == Ordering::AcqRel,
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.cursor_loc() && receipt@.1.loc() == self.cursor_loc(),
            receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp),
            receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1),
            update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                result, result | mask, order, receipt@.2),
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn fetch_or_cursor(&self, mask: u64, order: Ordering) -> u64 {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.0;
                    let (word, Ghost(event)) =
                        self.cursor.fetch_or(mask, order, Tracked(vs), Tracked(&mut words.0));
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.cursor;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        first.point.get_timestamp_loc(before, caller);
                        assert(before.hist().contains_timestamp(event.load_timestamp));
                        advance_epoch_word(before, words.0, region, word | mask, event);
                        receipt = (before, words.0, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.cursor_loc() && receipt@.1.loc() == self.cursor_loc(),
            match result {
                Ok(value) => {
                    &&& value == expected
                    &&& receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp)
                    &&& receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1)
                    &&& update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                        expected, next, Ordering::AcqRel, receipt@.2)
                },
                Err(actual) => {
                    &&& actual != expected && receipt@.0 == receipt@.1
                    &&& update_fail(receipt@.0, receipt@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, receipt@.2)
                },
            },
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn compare_cursor(&self, expected: u64, next: u64) -> Result<u64, u64> {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.0;
                    let (word, Ghost(event)) = self.cursor.compare_exchange(
                        expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut words.0),
                    );
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.cursor;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        if word.is_ok() {
                            first.point.get_timestamp_loc(before, caller);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(before.hist().value(event.load_timestamp) == expected);
                            advance_epoch_word(before, words.0, region, next, event);
                        }
                        receipt = (before, words.0, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@), order == Ordering::Acquire || order == Ordering::AcqRel,
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.suffix_loc() && receipt@.1.loc() == self.suffix_loc(),
            receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp),
            receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1),
            update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                result, result | 0, order, receipt@.2),
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn sample_suffix(&self, order: Ordering) -> u32 {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.1;
                    let (word, Ghost(event)) =
                        self.suffix.fetch_or(0, order, Tracked(vs), Tracked(&mut words.1));
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.suffix;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        first.point.get_timestamp_loc(before, caller);
                        assert(before.hist().contains_timestamp(event.load_timestamp));
                        advance_epoch_word(before, words.1, region, word | 0, event);
                        receipt = (before, words.1, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.suffix_loc() && receipt@.1.loc() == self.suffix_loc(),
            match result {
                Ok(value) => {
                    &&& value == expected
                    &&& receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp)
                    &&& receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1)
                    &&& update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                        expected, next, Ordering::AcqRel, receipt@.2)
                },
                Err(actual) => {
                    &&& actual != expected && receipt@.0 == receipt@.1
                    &&& update_fail(receipt@.0, receipt@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, receipt@.2)
                },
            },
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn compare_suffix(&self, expected: u32, next: u32) -> Result<u32, u32> {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.1;
                    let (word, Ghost(event)) = self.suffix.compare_exchange(
                        expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut words.1),
                    );
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.suffix;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        if word.is_ok() {
                            first.point.get_timestamp_loc(before, caller);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(before.hist().value(event.load_timestamp) == expected);
                            advance_epoch_word(before, words.1, region, next, event);
                        }
                        receipt = (before, words.1, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }
}
