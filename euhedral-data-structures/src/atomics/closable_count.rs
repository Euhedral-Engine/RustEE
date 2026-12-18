//! A closable count of entries, verified with Verus (see the README for what the proof assumes).

use super::closable_count_machine::*;
use super::padding::*;
use vstd::atomic_ghost::*;
use vstd::cell::invcell::InvCell;
use vstd::predicate::Predicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

struct_with_invariants!{
    /// A thread-safe count of entries that can be closed. [`enter`](Self::enter) adds one and reports whether the
    /// count was open; [`leave`](Self::leave) takes entries off. Once closed it stays closed;
    /// [`count`](Self::count) still reports the entries not yet left.
    pub struct ClosableCount {
        atomic: CachePadded<AtomicI64<_, Parts, _>>,
        #[allow(dead_code, reason = "ghost field, read only by the proofs")]
        instance: Tracked<CountMachine::Instance>,
    }

    pub(crate) closed spec fn wf(&self) -> bool {
        invariant on atomic with (instance) specifically (&padded_inner(self.atomic))
            is (v: i64, g: Parts)
        {
            &&& g.closed.instance_id() == instance@.id()
            &&& g.count.instance_id() == instance@.id()
            &&& v as int == encode(g.closed.value(), g.count.value())
            &&& g.count.value() <= MAX_COUNT
        }
    }
}

impl ClosableCount {
    pub(crate) closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
    }

    #[inline]
    pub(crate) fn new_proved() -> (count: Self)
        ensures
            count.wf(),
    {
        let tracked (Tracked(instance), Tracked(closed), Tracked(count), _, _, _) =
            CountMachine::Instance::initialize();
        let tracked_instance = Tracked(instance);
        let tracked parts = Parts { closed, count };
        let atomic = CachePadded::new(
            AtomicI64::new(Ghost(tracked_instance), 0, Tracked(parts)),
        );
        ClosableCount { atomic, instance: tracked_instance }
    }

    /// Counts one entry in; `false` when closed, and that entry still counts. Given a proof that the
    /// count was closed, it returns `false`. A `false` returns a proof that the count was closed.
    #[inline]
    pub(crate) fn enter_proved(
        &self,
        Tracked(seen): Tracked<Option<&CountMachine::closed_seen>>,
    ) -> (entered: (bool, Tracked<CountMachine::entries>, Tracked<Option<CountMachine::closed_seen>>))
        requires
            self.wf(),
            seen is Some ==> seen->0.instance_id() == self.id(),
        ensures
            entered.1@.instance_id() == self.id(),
            entered.1@.count() == 1,
            seen is Some ==> !entered.0,
            !entered.0 ==> (entered.2@ is Some && entered.2@->0.instance_id() == self.id()),
    {
        let tracked mut entry: Option<CountMachine::entries> = None;
        let tracked mut witness: Option<CountMachine::closed_seen> = None;
        let before = atomic_with_ghost!(padded_get(&self.atomic) => fetch_add(1);
            update prev -> next;
            ghost g => {
                if let Some(s) = seen {
                    self.instance.borrow().seen_means_closed(&g.closed, s);
                }
                // Assumption: fewer than 2^63 entries are in at once.
                assume(g.count.value() < MAX_COUNT);
                let tracked e = self.instance.borrow().enter(&mut g.count);
                entry = Some(e);
                if g.closed.value() {
                    let tracked w = self.instance.borrow().observe_closed(&g.closed);
                    witness = Some(w);
                }
            }
        );
        (before >= 0, Tracked(entry.tracked_unwrap()), Tracked(witness))
    }

    /// Takes off the entries the `held` tokens stand for. Returns the value before, for the caller's
    /// debug check, and a receipt for the entries left, which only a leave makes.
    #[inline]
    pub(crate) fn leave_proved(&self, entries: u64, Tracked(held): Tracked<CountMachine::entries>)
        -> (left: (i64, Tracked<CountMachine::left>))
        requires
            self.wf(),
            held.instance_id() == self.id(),
            held.count() == entries,
        ensures
            left.1@.instance_id() == self.id(),
            left.1@.count() == entries,
    {
        if entries == 0 {
            let tracked receipt = self.instance.borrow().no_left();
            return (0, Tracked(receipt));
        }
        let tracked mut receipt: Option<CountMachine::left> = None;
        let before = atomic_with_ghost!(padded_get(&self.atomic) => fetch_sub(entries as i64);
            update prev -> next;
            ghost g => {
                self.instance.borrow().count_covers(entries as nat, &g.count, &held);
                assert(entries as i64 as int == entries as int);
                let tracked r = self.instance.borrow().leave(entries as nat, &mut g.count, held);
                receipt = Some(r);
            }
        );
        (before, Tracked(receipt.tracked_unwrap()))
    }

    #[inline]
    pub(crate) fn close_proved(&self) -> (seen: Tracked<CountMachine::closed_seen>)
        requires
            self.wf(),
        ensures
            seen@.instance_id() == self.id(),
    {
        let tracked mut witness: Option<CountMachine::closed_seen> = None;
        atomic_with_ghost!(padded_get(&self.atomic) => fetch_or(CLOSED);
            update prev -> next;
            ghost g => {
                lemma_or_closed(prev as i64);
                let tracked w = self.instance.borrow().close(&mut g.closed);
                witness = Some(w);
            }
        );
        Tracked(witness.tracked_unwrap())
    }

    /// A `true` closed the count and returns a proof of it. It never closes while `held` stands for an
    /// entry that is in, or when `seen` proves the count was closed.
    #[inline]
    pub(crate) fn close_if_empty_proved(
        &self,
        Tracked(held): Tracked<Option<&CountMachine::entries>>,
        Tracked(seen): Tracked<Option<&CountMachine::closed_seen>>,
    ) -> (closed: (bool, Tracked<Option<CountMachine::closed_seen>>))
        requires
            self.wf(),
            held is Some ==> held->0.instance_id() == self.id(),
            seen is Some ==> seen->0.instance_id() == self.id(),
        ensures
            closed.0 <==> closed.1@ is Some,
            closed.0 ==> closed.1@->0.instance_id() == self.id(),
            held is Some && held->0.count() > 0 ==> !closed.0,
            seen is Some ==> !closed.0,
    {
        let tracked mut witness: Option<CountMachine::closed_seen> = None;
        let ghost mut sound = false;
        let result = atomic_with_ghost!(padded_get(&self.atomic) => compare_exchange(0, CLOSED);
            update prev -> next;
            returning ret;
            ghost g => {
                if let Some(s) = seen {
                    self.instance.borrow().seen_means_closed(&g.closed, s);
                }
                if let Some(h) = held {
                    self.instance.borrow().count_covers(h.count(), &g.count, h);
                }
                if ret is Ok {
                    let tracked w = self.instance.borrow().close_if_empty(&mut g.closed, &g.count);
                    witness = Some(w);
                }
                sound = ret is Ok ==> (seen is None && (held is Some ==> held->0.count() == 0));
            }
        );
        proof {
            assert(sound);
        }
        (result.is_ok(), Tracked(witness))
    }

    /// A `true` returns a proof that the count was closed. Given such a proof, it returns `true`.
    #[inline]
    pub(crate) fn is_closed_proved(
        &self,
        Tracked(seen): Tracked<Option<&CountMachine::closed_seen>>,
    ) -> (closed: (bool, Tracked<Option<CountMachine::closed_seen>>))
        requires
            self.wf(),
            seen is Some ==> seen->0.instance_id() == self.id(),
        ensures
            closed.0 ==> (closed.1@ is Some && closed.1@->0.instance_id() == self.id()),
            seen is Some ==> closed.0,
    {
        let tracked mut witness: Option<CountMachine::closed_seen> = None;
        let ghost mut sound = false;
        let value = atomic_with_ghost!(padded_get(&self.atomic) => load();
            update prev -> next;
            ghost g => {
                if let Some(s) = seen {
                    self.instance.borrow().seen_means_closed(&g.closed, s);
                }
                if g.closed.value() {
                    let tracked w = self.instance.borrow().observe_closed(&g.closed);
                    witness = Some(w);
                }
                sound = seen is Some ==> prev < 0;
            }
        );
        proof {
            assert(sound);
        }
        (value < 0, Tracked(witness))
    }

    /// The count includes every entry the `held` tokens stand for, and is below 2^63.
    #[inline]
    pub(crate) fn count_proved(&self, Tracked(held): Tracked<Option<&CountMachine::entries>>)
        -> (count: u64)
        requires
            self.wf(),
            held is Some ==> held->0.instance_id() == self.id(),
        ensures
            held is Some ==> count >= held->0.count(),
            count <= 0x7fff_ffff_ffff_ffffu64,
    {
        let value = atomic_with_ghost!(padded_get(&self.atomic) => load();
            update prev -> next;
            ghost g => {
                if let Some(h) = held {
                    self.instance.borrow().count_covers(h.count(), &g.count, h);
                }
                lemma_and_max(prev as i64);
            }
        );
        (value & i64::MAX) as u64
    }
}

/// The entries a [`Leaving`] holds, with the tokens that stand for them.
pub(crate) struct HeldEntries {
    pub n: u64,
    pub tokens: Tracked<CountMachine::entries>,
}

#[allow(dead_code, reason = "read only by the proofs")]
pub(crate) struct HeldPred {
    pub id: InstanceId,
}

impl Predicate<HeldEntries> for HeldPred {
    closed spec fn predicate(&self, held: HeldEntries) -> bool {
        &&& held.tokens@.instance_id() == self.id
        &&& held.tokens@.count() == held.n
    }
}

/// Leaves a [`ClosableCount`] for the entries it holds, once, when dropped: also when the holder unwinds. Add
/// entries as they are taken, so a panic in between still leaves them. It belongs to one thread (it is not `Sync`).
pub struct Leaving<'a> {
    count: &'a ClosableCount,
    held: InvCell<HeldEntries, HeldPred>,
}

impl<'a> Leaving<'a> {
    pub(crate) closed spec fn id(&self) -> InstanceId {
        self.count.id()
    }

    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.count.wf()
        &&& self.held.predicate() == HeldPred { id: self.count.id() }
    }

    #[inline]
    pub(crate) fn new_proved(count: &'a ClosableCount) -> (leaving: Self)
        requires
            count.wf(),
        ensures
            leaving.wf(),
            leaving.id() == count.id(),
    {
        let tracked none = count.instance.borrow().no_entries();
        let held = InvCell::new(
            HeldEntries { n: 0, tokens: Tracked(none) },
            Ghost(HeldPred { id: count.id() }),
        );
        Leaving { count, held }
    }

    /// Holds `entries` more, with the tokens that stand for them.
    #[inline]
    #[allow(
        non_shorthand_field_patterns,
        reason = "the verus macro writes struct patterns out in full"
    )]
    pub(crate) fn add_proved(&self, entries: u64, Tracked(more): Tracked<CountMachine::entries>)
        requires
            self.wf(),
            more.instance_id() == self.id(),
            more.count() == entries,
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n, tokens: Tracked(mut tokens) } = old;
        proof {
            tokens.join(more);
            self.count.instance.borrow().entries_bounded(tokens.count(), &tokens);
        }
        self.held.set(HeldEntries { n: n + entries, tokens: Tracked(tokens) });
    }

    #[inline]
    pub(crate) fn held_proved(&self) -> (entries: u64)
        requires
            self.wf(),
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let entries = old.n;
        self.held.set(old);
        entries
    }

    /// Leaves exactly the entries held, with their tokens, and holds none. Returns the entries left and
    /// the count's value before, for the caller's debug check, with the receipt for them.
    #[inline]
    #[allow(
        non_shorthand_field_patterns,
        reason = "the verus macro writes struct patterns out in full"
    )]
    pub(crate) fn leave_now_proved(&self) -> (left: (u64, i64, Tracked<CountMachine::left>))
        requires
            self.wf(),
        ensures
            left.2@.instance_id() == self.id(),
            left.2@.count() == left.0,
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n, tokens: Tracked(tokens) } = old;
        let (before, receipt) = self.count.leave_proved(n, Tracked(tokens));
        (n, before, receipt)
    }

    /// Holds none and hands the entries held, with their tokens, to the caller: they are not left.
    #[inline]
    #[allow(
        non_shorthand_field_patterns,
        reason = "the verus macro writes struct patterns out in full"
    )]
    pub(crate) fn keep_proved(&self) -> (kept: (u64, Tracked<CountMachine::entries>))
        requires
            self.wf(),
        ensures
            kept.1@.instance_id() == self.id(),
            kept.1@.count() == kept.0,
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n, tokens: Tracked(tokens) } = old;
        (n, Tracked(tokens))
    }
}

} // verus!

/// Debug check that `entries` were in the count (whose value was `before`) when they left.
#[inline]
fn check_left(before: i64, entries: u64) {
    debug_assert!(
        (before & i64::MAX) as u64 >= entries,
        "left more entries than entered"
    );
}

impl ClosableCount {
    /// Creates an open count of zero.
    pub fn new() -> Self {
        Self::new_proved()
    }

    /// Counts one entry in. `false` when the count is closed; that entry is not undone.
    #[inline]
    pub fn enter(&self) -> bool {
        self.enter_proved(Tracked::assume_new()).0
    }

    /// Takes `entries` off the count: at most the entries in.
    #[inline]
    pub fn leave(&self, entries: u64) {
        // Caller rule: it leaves at most what it entered, which this debug check tests. The proof takes the entries'
        // tokens from the caller; a caller outside the proof has none, so it gets them here.
        let held = Tracked::<CountMachine::entries>::assume_new();
        let (before, _) = self.leave_proved(entries, held);
        check_left(before, entries);
    }

    /// Closes the count whatever has entered.
    pub fn close(&self) {
        let _ = self.close_proved();
    }

    /// Closes the count if no entry is in; `false` when one is, or the count is already closed.
    pub fn close_if_empty(&self) -> bool {
        self.close_if_empty_proved(Tracked::assume_new(), Tracked::assume_new())
            .0
    }

    /// Whether the count is closed.
    #[inline]
    pub fn is_closed(&self) -> bool {
        self.is_closed_proved(Tracked::assume_new()).0
    }

    /// The entries not yet left, whether or not the count is closed.
    #[inline]
    pub fn count(&self) -> u64 {
        self.count_proved(Tracked::assume_new())
    }
}

impl Default for ClosableCount {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> Leaving<'a> {
    /// Holds no entries yet.
    pub fn new(count: &'a ClosableCount) -> Self {
        Self::new_proved(count)
    }

    /// Holds `entries` more.
    #[inline]
    pub fn add(&self, entries: u64) {
        // Caller rule: it adds only entries it entered, once each. The proof takes the entries' tokens from the
        // caller; a caller outside the proof has none, so it gets them here.
        let more = Tracked::<CountMachine::entries>::assume_new();
        self.add_proved(entries, more);
    }

    /// The entries held and not yet left.
    #[inline]
    pub fn held(&self) -> u64 {
        self.held_proved()
    }

    /// Leaves the held entries now and holds none, so the drop leaves nothing more.
    #[inline]
    pub fn leave_now(&self) {
        let (entries, before, _) = self.leave_now_proved();
        check_left(before, entries);
    }

    /// Holds none: the held entries stay in the count.
    #[inline]
    pub fn keep(&self) {
        let _ = self.keep_proved();
    }
}

impl Drop for Leaving<'_> {
    // Assumption: the compiler runs this exactly once, also when the holder unwinds.
    fn drop(&mut self) {
        self.leave_now();
    }
}
