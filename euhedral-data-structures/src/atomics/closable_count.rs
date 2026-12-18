//! A closable count of entries, verified with Verus.
//!
//! The functions in the `verus!` block carry ghost tokens: an `entries` token stands for entries that are
//! in, so `leave_proved` cannot take off more than were entered, and a `closed_seen` token proves the
//! count was closed. The tokens are erased from the compiled code. The public methods below it are the
//! trust boundary: callers outside the proof hold no tokens, so these methods supply them, and the
//! contract that a caller leaves at most what it entered stays a documented promise there.
//!
//! Unproven assumptions, each named where it is made:
//! - fewer than 2^63 entries are in at once;
//! - `Leaving` drops exactly once, also when its holder unwinds;
//! - `CachePadded` hands back the value it wraps;
//! - vstd's atomics follow the compiled `SeqCst` operations they wrap.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]
#![allow(
    dead_code,
    reason = "the ghost fields are read only by the proofs, which the plain build strips"
)]
#![allow(
    non_shorthand_field_patterns,
    reason = "the verus macro writes struct patterns out in full"
)]

use super::CachePadded;

#[cfg(verus_keep_ghost)]
use verus_state_machines_macros::tokenized_state_machine;
use vstd::atomic_ghost::*;
use vstd::cell::invcell::InvCell;
use vstd::predicate::Predicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

/// Stand-ins for the state machine's tokens in the plain build, where the proofs are stripped. The
/// machine's expansion for a `count` field is not valid without Verus (it implements `CountToken`
/// methods that the plain `vstd` trait does not have), so it is built only when Verus runs. These
/// types carry no data and no code runs on them.
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_camel_case_types,
    reason = "the stand-ins take the names the state machine macro gives its tokens"
)]
mod CountMachine {
    pub struct Instance;
    pub struct closed;
    pub struct count;
    pub struct entries;
    pub struct closed_seen;
}

verus! {

/// The sign bit of the count: set once the count is closed.
const CLOSED: i64 = i64::MIN;

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExCachePadded<T>(CachePadded<T>);

/// Assumption: `CachePadded` wraps the value it is given and hands it back.
pub uninterp spec fn padded_inner<T>(padded: CachePadded<T>) -> T;

#[verifier::external_fn_specification]
pub const fn ex_cache_padded_new<T>(value: T) -> (padded: CachePadded<T>)
    ensures
        padded_inner(padded) == value,
{
    CachePadded::new(value)
}

#[verifier::external_body]
fn padded_get<T>(padded: &CachePadded<T>) -> (inner: &T)
    ensures
        *inner == padded_inner(*padded),
{
    &padded.0
}

spec const MAX_COUNT: nat = 0x7fff_ffff_ffff_ffff;

// The abstract count. `closed` and `count` are the atomic's two parts; `entries` holds one token per
// entry that is in; `closed_seen` is a persistent proof that the count was closed.
#[cfg(verus_keep_ghost)]
tokenized_state_machine!(CountMachine {
    fields {
        #[sharding(variable)]
        pub closed: bool,

        #[sharding(variable)]
        pub count: nat,

        #[sharding(count)]
        pub entries: nat,

        #[sharding(persistent_bool)]
        pub closed_seen: bool,
    }

    // The count is exactly the entries that are in: it never includes one that left, and it is never
    // negative.
    #[invariant]
    pub fn count_is_the_entries(&self) -> bool {
        self.entries == self.count
    }

    #[invariant]
    pub fn count_fits(&self) -> bool {
        self.count <= 0x7fff_ffff_ffff_ffff
    }

    // Once closed it stays closed: a proof of closed can only come from a closed count.
    #[invariant]
    pub fn seen_is_closed(&self) -> bool {
        self.closed_seen ==> self.closed
    }

    init!{
        initialize() {
            init closed = false;
            init count = 0;
            init entries = 0;
            init closed_seen = false;
        }
    }

    // An entry counts whether or not the count is closed.
    transition!{
        enter() {
            require(pre.count < 0x7fff_ffff_ffff_ffff);
            update count = pre.count + 1;
            add entries += (1);
        }
    }

    // Leaving needs the tokens of the entries left, so it cannot take off more than entered.
    transition!{
        leave(n: nat) {
            remove entries -= (n);
            update count = (pre.count - n) as nat;
        }
    }

    transition!{
        no_entries() {
            add entries += (0);
        }
    }

    transition!{
        observe_closed() {
            require(pre.closed);
            add closed_seen (union)= true;
        }
    }

    transition!{
        close() {
            update closed = true;
            add closed_seen (union)= true;
        }
    }

    // Closes only when no entry is in and the count is open.
    transition!{
        close_if_empty() {
            require(pre.count == 0 && !pre.closed);
            update closed = true;
            add closed_seen (union)= true;
        }
    }

    property!{
        entries_bounded(n: nat) {
            have entries >= (n);
            assert(n <= 0x7fff_ffff_ffff_ffff);
        }
    }

    property!{
        count_covers(n: nat) {
            have entries >= (n);
            assert(pre.count >= n);
        }
    }

    property!{
        seen_means_closed() {
            have closed_seen >= true;
            assert(pre.closed);
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) {}

    #[inductive(enter)]
    fn enter_inductive(pre: Self, post: Self) {}

    #[inductive(leave)]
    fn leave_inductive(pre: Self, post: Self, n: nat) {}

    #[inductive(no_entries)]
    fn no_entries_inductive(pre: Self, post: Self) {}

    #[inductive(observe_closed)]
    fn observe_closed_inductive(pre: Self, post: Self) {}

    #[inductive(close)]
    fn close_inductive(pre: Self, post: Self) {}

    #[inductive(close_if_empty)]
    fn close_if_empty_inductive(pre: Self, post: Self) {}
});

pub(crate) tracked struct Parts {
    pub tracked closed: CountMachine::closed,
    pub tracked count: CountMachine::count,
}

spec fn encode(closed: bool, count: nat) -> int {
    if closed {
        CLOSED as int + count as int
    } else {
        count as int
    }
}

proof fn lemma_or_closed(v: i64)
    ensures
        (v | CLOSED) as int == if v < 0 { v as int } else { v as int + CLOSED as int },
{
    assert((v | i64::MIN) == (if v < 0 { v } else { (v + i64::MIN) as i64 })) by (bit_vector);
}

proof fn lemma_and_max(v: i64)
    ensures
        (v & i64::MAX) as int == if v < 0 { v as int - CLOSED as int } else { v as int },
{
    assert((v & i64::MAX) == (if v < 0 { (v - i64::MIN) as i64 } else { v })) by (bit_vector);
}

struct_with_invariants!{
    /// A thread-safe count of entries that can be closed. [`enter`](Self::enter) adds one and reports whether the
    /// count was open; [`leave`](Self::leave) takes entries off. Once closed it stays closed;
    /// [`count`](Self::count) still reports the entries not yet left.
    pub struct ClosableCount {
        atomic: CachePadded<AtomicI64<_, Parts, _>>,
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
        let tracked (Tracked(instance), Tracked(closed), Tracked(count), _, _) =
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
    /// debug check.
    #[inline]
    pub(crate) fn leave_proved(&self, entries: u64, Tracked(held): Tracked<CountMachine::entries>)
        -> (before: i64)
        requires
            self.wf(),
            held.instance_id() == self.id(),
            held.count() == entries,
    {
        if entries == 0 {
            return 0;
        }
        atomic_with_ghost!(padded_get(&self.atomic) => fetch_sub(entries as i64);
            update prev -> next;
            ghost g => {
                self.instance.borrow().count_covers(entries as nat, &g.count, &held);
                assert(entries as i64 as int == entries as int);
                self.instance.borrow().leave(entries as nat, &mut g.count, held);
            }
        )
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

    /// A `true` closed the count, which was open with no entry in, and returns a proof of it.
    #[inline]
    pub(crate) fn close_if_empty_proved(&self)
        -> (closed: (bool, Tracked<Option<CountMachine::closed_seen>>))
        requires
            self.wf(),
        ensures
            closed.0 ==> (closed.1@ is Some && closed.1@->0.instance_id() == self.id()),
    {
        let tracked mut witness: Option<CountMachine::closed_seen> = None;
        let result = atomic_with_ghost!(padded_get(&self.atomic) => compare_exchange(0, CLOSED);
            update prev -> next;
            returning ret;
            ghost g => {
                if ret is Ok {
                    let tracked w = self.instance.borrow().close_if_empty(&mut g.closed, &g.count);
                    witness = Some(w);
                }
            }
        );
        (result.is_ok(), Tracked(witness))
    }

    #[inline]
    pub(crate) fn is_closed_proved(&self)
        -> (closed: (bool, Tracked<Option<CountMachine::closed_seen>>))
        requires
            self.wf(),
        ensures
            closed.0 ==> (closed.1@ is Some && closed.1@->0.instance_id() == self.id()),
    {
        let tracked mut witness: Option<CountMachine::closed_seen> = None;
        let value = atomic_with_ghost!(padded_get(&self.atomic) => load();
            ghost g => {
                if g.closed.value() {
                    let tracked w = self.instance.borrow().observe_closed(&g.closed);
                    witness = Some(w);
                }
            }
        );
        (value < 0, Tracked(witness))
    }

    /// The count includes every entry the `held` tokens stand for.
    #[inline]
    pub(crate) fn count_proved(&self, Tracked(held): Tracked<Option<&CountMachine::entries>>)
        -> (count: u64)
        requires
            self.wf(),
            held is Some ==> held->0.instance_id() == self.id(),
        ensures
            held is Some ==> count >= held->0.count(),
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
    /// the count's value before, for the caller's debug check.
    #[inline]
    pub(crate) fn leave_now_proved(&self) -> (left: (u64, i64))
        requires
            self.wf(),
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n, tokens: Tracked(tokens) } = old;
        let before = self.count.leave_proved(n, Tracked(tokens));
        (n, before)
    }

    /// Holds none and hands the tokens of the entries held to the caller: they are not left.
    #[inline]
    pub(crate) fn keep_proved(&self) -> (kept: Tracked<CountMachine::entries>)
        requires
            self.wf(),
        ensures
            kept@.instance_id() == self.id(),
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n: _, tokens: Tracked(tokens) } = old;
        Tracked(tokens)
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
        // Trust boundary: the caller holds no tokens, so it is trusted to leave only what it entered.
        let held = Tracked::<CountMachine::entries>::assume_new();
        let before = self.leave_proved(entries, held);
        check_left(before, entries);
    }

    /// Closes the count whatever has entered.
    pub fn close(&self) {
        let _ = self.close_proved();
    }

    /// Closes the count if no entry is in; `false` when one is, or the count is already closed.
    pub fn close_if_empty(&self) -> bool {
        self.close_if_empty_proved().0
    }

    /// Whether the count is closed.
    #[inline]
    pub fn is_closed(&self) -> bool {
        self.is_closed_proved().0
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
        // Trust boundary: the caller entered `entries`, which this guard now answers for.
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
        let (entries, before) = self.leave_now_proved();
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
