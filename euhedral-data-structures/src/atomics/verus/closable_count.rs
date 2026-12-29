// verus: proven
//! The abstract state behind the closable count, which the proofs in `closable_count` use.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use crate::atomics::closable_count::CLOSED;
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo};
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
// Shared with `closable_count` through its Verus-only glob, the one way a single build may bind a name there.
pub(crate) use vstd::invariant::InvariantPredicate;
pub(crate) use vstd::invariant::OpenInvariantCredit;
pub(crate) use vstd::multiset::Multiset;
pub(crate) use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
pub(crate) use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub spec const MAX_COUNT: nat = 0x7fff_ffff_ffff_ffff;

// The abstract count. `closed` and `count` are the atomic's two parts; `entries` holds one token per
// entry that is in, with the timestamp of its entry and the view of the thread that entered, a view that has
// reached that entry's message of the atomic `atomic`; `left` holds one token per entry that left, and only a leave makes one;
// `closed_log` records every (timestamp, view) at which some thread read the count closed, and
// `closed_at` is a persistent proof that one such entry is in the log. `state_log` records the state
// (timestamp, closed, count) that every modification left, in the order the atomic holds them, and
// `state_at` is a persistent proof that one such entry is in the log. `joined` holds one token per entry, with the
// state it left. An entry spends a right to enter, and a call to close if empty brings a right it may spend;
// `closed_if_empty` holds one token per such right spent. `authority`, kept apart from the count, is needed to close
// whatever has entered, and `right_issuer`, kept apart from both, to issue a right, so a call that may issue rights
// cannot close whatever has entered, and a call that may not cannot enter more than once per right it was given.
// Every change of state is at a timestamp after every logged one, so it stands for a new message of the atomic.
tokenized_state_machine!(CountMachine {
    fields {
        #[sharding(variable)]
        pub closed: bool,

        #[sharding(variable)]
        pub count: nat,

        #[sharding(multiset)]
        pub entries: Multiset<Entry>,

        #[sharding(constant)]
        pub atomic: AtomicPointsTo<i64>,

        #[sharding(variable)]
        pub closed_log: Set<(nat, ThreadView)>,

        #[sharding(persistent_set)]
        pub closed_at: Set<(nat, ThreadView)>,

        #[sharding(count)]
        pub left: nat,

        #[sharding(variable)]
        pub state_log: Set<(nat, bool, nat)>,

        #[sharding(persistent_set)]
        pub state_at: Set<(nat, bool, nat)>,

        #[sharding(multiset)]
        pub joined: Multiset<(nat, bool, nat)>,

        #[sharding(variable)]
        pub authority: nat,

        #[sharding(variable)]
        pub right_issuer: nat,

        #[sharding(count)]
        pub close_if_empty_rights: nat,

        #[sharding(count)]
        pub closed_if_empty: nat,

        #[sharding(count)]
        pub enter_rights: nat,
    }

    // The count is exactly the entries that are in: it never includes one that left, and it is never
    // negative.
    #[invariant]
    pub fn count_is_the_entries(&self) -> bool {
        self.entries.len() == self.count
    }

    #[invariant]
    pub fn entries_are_seen(&self) -> bool {
        forall|e: Entry| #[trigger] self.entries.count(e) > 0 ==> seen_by(self.atomic, e)
    }

    // Every logged state counts at least the entries still in that entered by its timestamp.
    #[invariant]
    pub fn states_count_entries(&self) -> bool {
        forall|s: (nat, bool, nat)| #[trigger] self.state_log.contains(s) ==> s.2 >= upto(self.entries, s.0).len()
    }

    #[invariant]
    pub fn count_fits(&self) -> bool {
        self.count <= 0x7fff_ffff_ffff_ffff
    }

    // The log holds one state per timestamp.
    #[invariant]
    pub fn states_are_one_per_time(&self) -> bool {
        one_per_time(self.state_log)
    }

    // Once a state is logged closed, every later logged state is closed.
    #[invariant]
    pub fn closed_states_stay_closed(&self) -> bool {
        closed_stays(self.state_log)
    }

    // A logged closed state belongs to a count that is closed.
    #[invariant]
    pub fn closed_states_are_closed(&self) -> bool {
        forall|s: (nat, bool, nat)| #[trigger] self.state_log.contains(s) && s.1 ==> self.closed
    }

    // A proof that a read saw the count closed is a member of the log.
    #[invariant]
    pub fn witnesses_are_logged(&self) -> bool {
        self.closed_at.subset_of(self.closed_log)
    }

    // A proof that a state was left is a member of the log.
    #[invariant]
    pub fn states_are_logged(&self) -> bool {
        self.state_at.subset_of(self.state_log)
    }

    init!{
        initialize(t0: nat, atomic: AtomicPointsTo<i64>) {
            init closed = false;
            init count = 0;
            init entries = Multiset::empty();
            init atomic = atomic;
            init closed_log = Set::empty();
            init closed_at = Set::empty();
            init left = 0;
            init state_log = Set::empty().insert((t0, false, 0nat));
            init state_at = Set::empty();
            init joined = Multiset::empty();
            init authority = 0;
            init right_issuer = 0;
            init close_if_empty_rights = 0;
            init closed_if_empty = 0;
            init enter_rights = 0;
        }
    }

    // An entry counts whether or not the count is closed.
    transition!{
        enter(t: nat, v: ThreadView) {
            require(after_all(pre.state_log, t));
            require(pre.count < 0x7fff_ffff_ffff_ffff);
            remove enter_rights -= (1);
            add joined += { (t, pre.closed, (pre.count + 1) as nat) };
            update count = pre.count + 1;
            require(seen_by(pre.atomic, (t, v)));
            add entries += (Multiset::singleton((t, v)));
            update state_log = pre.state_log.insert((t, pre.closed, (pre.count + 1) as nat));
        }
    }

    // Leaving needs the tokens of the entries left, so it cannot take off more than entered, and it
    // gives the receipt that only a leave makes.
    transition!{
        leave(held: Multiset<Entry>, t: nat) {
            require(after_all(pre.state_log, t));
            remove entries -= (held);
            update count = (pre.count - held.len()) as nat;
            add left += (held.len());
            update state_log = pre.state_log.insert((t, pre.closed, (pre.count - held.len()) as nat));
        }
    }

    transition!{
        no_left() {
            add left += (0);
        }
    }

    // Once closed it stays closed: nothing sets `closed` back.
    transition!{
        close(t: nat) {
            require(after_all(pre.state_log, t));
            update authority = pre.authority + 1;
            update closed = true;
            update state_log = pre.state_log.insert((t, true, pre.count));
        }
    }

    // Closes only when no entry is in and the count is open.
    transition!{
        close_if_empty(t: nat) {
            require(after_all(pre.state_log, t));
            require(pre.count == 0 && !pre.closed);
            remove close_if_empty_rights -= (1);
            add closed_if_empty += (1);
            update closed = true;
            update state_log = pre.state_log.insert((t, true, 0nat));
        }
    }

    transition!{
        issue_enter_right() {
            update right_issuer = pre.right_issuer + 1;
            add enter_rights += (1);
        }
    }

    transition!{
        issue_close_if_empty_right() {
            update right_issuer = pre.right_issuer + 1;
            add close_if_empty_rights += (1);
        }
    }

    transition!{
        witness_state(e: (nat, bool, nat)) {
            require(pre.state_log.contains(e));
            add state_at (union)= set { e };
        }
    }

    transition!{
        record_closed(t: nat, v: ThreadView) {
            update closed_log = pre.closed_log.insert((t, v));
            add closed_at (union)= set { (t, v) };
        }
    }

    transition!{
        no_entries() {
            add entries += (Multiset::empty());
        }
    }

    transition!{
        join_entries(a: Multiset<Entry>, b: Multiset<Entry>) {
            remove entries -= (a);
            remove entries -= (b);
            add entries += (a.add(b));
        }
    }

    property!{
        entries_bounded(held: Multiset<Entry>) {
            have entries >= (held);
            assert(held.len() <= 0x7fff_ffff_ffff_ffff) by {
                lemma_sub_len(held, pre.entries);
            };
        }
    }

    property!{
        count_covers(held: Multiset<Entry>) {
            have entries >= (held);
            assert(pre.count >= held.len()) by {
                lemma_sub_len(held, pre.entries);
            };
        }
    }

    // A logged state counts every held entry that entered by its timestamp.
    property!{
        count_sees(held: Multiset<Entry>, s: (nat, bool, nat)) {
            have entries >= (held);
            require(pre.state_log.contains(s));
            require(forall|e: Entry| #[trigger] held.count(e) > 0 ==> e.0 <= s.0);
            assert(s.2 >= held.len()) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(held.subset_of(upto(pre.entries, s.0)));
                lemma_sub_len(held, upto(pre.entries, s.0));
            };
        }
    }

    // A sampled state counts every held entry that entered by its timestamp.
    property!{
        sample_counts(held: Multiset<Entry>, s: (nat, bool, nat)) {
            have entries >= (held);
            have state_at >= set { s };
            require(forall|e: Entry| #[trigger] held.count(e) > 0 ==> e.0 <= s.0);
            assert(s.2 >= held.len()) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(pre.state_log.contains(s));
                assert(held.subset_of(upto(pre.entries, s.0)));
                lemma_sub_len(held, upto(pre.entries, s.0));
            };
        }
    }

    property!{
        entries_seen(held: Multiset<Entry>) {
            have entries >= (held);
            assert(forall|e: Entry| #[trigger] held.count(e) > 0 ==> seen_by(pre.atomic, e));
        }
    }

    // Two proofs of states at one timestamp are proofs of one state.
    property!{
        states_agree(a: (nat, bool, nat), b: (nat, bool, nat)) {
            have state_at >= set { a };
            have state_at >= set { b };
            require(a.0 == b.0);
            assert(a == b);
        }
    }

    // A state that is open is earlier than any state that is closed.
    property!{
        open_precedes_closed(a: (nat, bool, nat), b: (nat, bool, nat)) {
            have state_at >= set { a };
            have state_at >= set { b };
            require(!a.1 && b.1);
            assert(a.0 < b.0);
        }
    }

    property!{
        witness_logged(t: nat, v: ThreadView) {
            have closed_at >= set { (t, v) };
            assert(pre.closed_log.contains((t, v)));
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, t0: nat, atomic: AtomicPointsTo<i64>) {
        assert forall|a: (nat, bool, nat), b: (nat, bool, nat)|
            #[trigger] post.state_log.contains(a) && #[trigger] post.state_log.contains(b) && a.0 == b.0
            implies a == b by {}

        broadcast use vstd::multiset::group_multiset_axioms;
        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) implies s.2 >= upto(
            post.entries,
            s.0,
        ).len() by {
            lemma_upto_len(post.entries, s.0);
        }
    }

    #[inductive(enter)]
    fn enter_inductive(pre: Self, post: Self, t: nat, v: ThreadView) {
        lemma_insert_keeps_order(pre.state_log, (t, pre.closed, (pre.count + 1) as nat));
        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) && s.1 implies post.closed by {
            if s != (t, pre.closed, (pre.count + 1) as nat) {
                assert(pre.state_log.contains(s));
            }
        }

        broadcast use vstd::multiset::group_multiset_axioms;
        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) implies s.2 >= upto(
            post.entries,
            s.0,
        ).len() by {
            if s == (t, pre.closed, (pre.count + 1) as nat) {
                lemma_upto_len(post.entries, s.0);
            } else {
                assert(pre.state_log.contains(s));
                lemma_upto_insert_later(pre.entries, (t, v), s.0);
            }
        }
    }

    #[inductive(leave)]
    fn leave_inductive(pre: Self, post: Self, held: Multiset<Entry>, t: nat) {
        lemma_insert_keeps_order(pre.state_log, (t, pre.closed, (pre.count - held.len()) as nat));
        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) && s.1 implies post.closed by {
            if s != (t, pre.closed, (pre.count - held.len()) as nat) {
                assert(pre.state_log.contains(s));
            }
        }

        broadcast use vstd::multiset::group_multiset_axioms;
        assert(pre.entries =~= post.entries.add(held));
        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) implies s.2 >= upto(
            post.entries,
            s.0,
        ).len() by {
            if s == (t, pre.closed, (pre.count - held.len()) as nat) {
                lemma_upto_len(post.entries, s.0);
            } else {
                assert(pre.state_log.contains(s));
                lemma_upto_sub(post.entries, pre.entries, s.0);
            }
        }
    }

    #[inductive(no_left)]
    fn no_left_inductive(pre: Self, post: Self) {}

    #[inductive(no_entries)]
    fn no_entries_inductive(pre: Self, post: Self) {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(post.entries =~= pre.entries);
    }

    #[inductive(join_entries)]
    fn join_entries_inductive(pre: Self, post: Self, a: Multiset<Entry>, b: Multiset<Entry>) {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(post.entries =~= pre.entries);
    }

    #[inductive(close)]
    fn close_inductive(pre: Self, post: Self, t: nat) {
        lemma_insert_keeps_order(pre.state_log, (t, true, pre.count));
        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) && s.1 implies post.closed by {
            if s != (t, true, pre.count) {
                assert(pre.state_log.contains(s));
            }
        }

        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) implies s.2 >= upto(
            post.entries,
            s.0,
        ).len() by {
            if s == (t, true, pre.count) {
                lemma_upto_len(post.entries, s.0);
            } else {
                assert(pre.state_log.contains(s));
            }
        }
    }

    #[inductive(close_if_empty)]
    fn close_if_empty_inductive(pre: Self, post: Self, t: nat) {
        lemma_insert_keeps_order(pre.state_log, (t, true, 0nat));
        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) && s.1 implies post.closed by {
            if s != (t, true, 0nat) {
                assert(pre.state_log.contains(s));
            }
        }

        assert forall|s: (nat, bool, nat)| #[trigger] post.state_log.contains(s) implies s.2 >= upto(
            post.entries,
            s.0,
        ).len() by {
            if s == (t, true, 0nat) {
                lemma_upto_len(post.entries, s.0);
            } else {
                assert(pre.state_log.contains(s));
            }
        }
    }

    #[inductive(issue_enter_right)]
    fn issue_enter_right_inductive(pre: Self, post: Self) {}

    #[inductive(issue_close_if_empty_right)]
    fn issue_close_if_empty_right_inductive(pre: Self, post: Self) {}

    #[inductive(witness_state)]
    fn witness_state_inductive(pre: Self, post: Self, e: (nat, bool, nat)) {}

    #[inductive(record_closed)]
    fn record_closed_inductive(pre: Self, post: Self, t: nat, v: ThreadView) {}
});

/// An entry: the timestamp of its message and the view of the thread that entered, just after.
pub type Entry = (nat, ThreadView);

/// The ghost handle of a `Leaving`: the number of entries it holds and their tokens.
pub type LeavingHandle = GhostVar<(u64, CountMachine::entries_multiset)>;

/// The entry's view has reached its message of `atomic`.
pub open spec fn seen_by(atomic: AtomicPointsTo<i64>, e: Entry) -> bool {
    &&& atomic.get_timestamp(e.1) is Some
    &&& e.0 <= atomic.get_timestamp(e.1).unwrap()
}

/// The entries in `m` made at or before `t`.
pub open spec fn upto(m: Multiset<Entry>, t: nat) -> Multiset<Entry> {
    m.filter(|e: Entry| e.0 <= t)
}

pub proof fn lemma_sub_len(a: Multiset<Entry>, b: Multiset<Entry>)
    requires
        a.subset_of(b),
    ensures
        a.len() <= b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(a.add(b.sub(a)) =~= b);
}

proof fn lemma_upto_sub(a: Multiset<Entry>, b: Multiset<Entry>, t: nat)
    requires
        a.subset_of(b),
    ensures
        upto(a, t).len() <= upto(b, t).len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(upto(a, t).subset_of(upto(b, t)));
    lemma_sub_len(upto(a, t), upto(b, t));
}

proof fn lemma_upto_len(a: Multiset<Entry>, t: nat)
    ensures
        upto(a, t).len() <= a.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(upto(a, t).subset_of(a));
    lemma_sub_len(upto(a, t), a);
}

proof fn lemma_upto_insert_later(a: Multiset<Entry>, e: Entry, t: nat)
    requires
        t < e.0,
    ensures
        upto(a.insert(e), t) =~= upto(a, t),
{
    broadcast use vstd::multiset::group_multiset_axioms;
}

/// A log with one state per timestamp.
pub open spec fn one_per_time(slog: Set<(nat, bool, nat)>) -> bool {
    forall|a: (nat, bool, nat), b: (nat, bool, nat)|
        #[trigger] slog.contains(a) && #[trigger] slog.contains(b) && a.0 == b.0 ==> a == b
}

/// A log in which every state after a closed one is closed.
pub open spec fn closed_stays(slog: Set<(nat, bool, nat)>) -> bool {
    forall|a: (nat, bool, nat), b: (nat, bool, nat)|
        #[trigger] slog.contains(a) && #[trigger] slog.contains(b) && a.0 < b.0 && a.1 ==> b.1
}

/// A state after every logged one, which is closed when any logged one is, keeps both properties of the log.
proof fn lemma_insert_keeps_order(slog: Set<(nat, bool, nat)>, n: (nat, bool, nat))
    requires
        one_per_time(slog),
        closed_stays(slog),
        after_all(slog, n.0),
        forall|s: (nat, bool, nat)| #[trigger] slog.contains(s) && s.1 ==> n.1,
    ensures
        one_per_time(slog.insert(n)),
        closed_stays(slog.insert(n)),
{
    let post = slog.insert(n);
    assert forall|a: (nat, bool, nat), b: (nat, bool, nat)|
        #[trigger] post.contains(a) && #[trigger] post.contains(b) && a.0 == b.0 implies a == b by {
        if a != n {
            assert(slog.contains(a));
        }
        if b != n {
            assert(slog.contains(b));
        }
    }
    assert forall|a: (nat, bool, nat), b: (nat, bool, nat)|
        #[trigger] post.contains(a) && #[trigger] post.contains(b) && a.0 < b.0 && a.1 implies b.1 by {
        if b != n {
            assert(slog.contains(b));
        }
        if a != n {
            assert(slog.contains(a));
        }
    }
}

/// Every logged state is before `t`.
pub open spec fn after_all(slog: Set<(nat, bool, nat)>, t: nat) -> bool {
    forall|e: (nat, bool, nat)| #[trigger] slog.contains(e) ==> e.0 < t
}

/// The atomic's value for an abstract state.
pub open spec fn encode(closed: bool, count: nat) -> int {
    // The sign bit, `CLOSED`.
    if closed {
        i64::MIN as int + count as int
    } else {
        count as int
    }
}

pub(crate) proof fn lemma_or_closed(v: i64)
    ensures
        (v | CLOSED) as int == if v < 0 { v as int } else { v as int + CLOSED as int },
{
    assert((v | i64::MIN) == (if v < 0 { v } else { (v + i64::MIN) as i64 })) by (bit_vector);
}

// What the invariant holds about the atomic. `HistoryKey` is the atomic's location, the machine's instance and
// the first timestamp of its history. `HistoryParts` is the atomic's permission and the machine's variable parts.
pub(crate) type HistoryKey = (vstd::cell::CellId, vstd::tokens::InstanceId, nat);

pub(crate) type HistoryParts = (
    AtomicPointsTo<i64>,
    (
        CountMachine::closed,
        (CountMachine::count, (CountMachine::closed_log, CountMachine::state_log)),
    ),
);

pub(crate) struct HistoryPred;

// The history has a message for every timestamp from `t0` to `tm`, and none else.
pub open spec fn contiguous(h: AtomicHistory<i64>, t0: nat, tm: nat) -> bool {
    &&& t0 <= tm
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> (t0 <= t && t <= tm)
}

// Closed is never undone along the history.
pub open spec fn sign_monotone(h: AtomicHistory<i64>) -> bool {
    forall|t1: nat, t2: nat|
        #[trigger] h.contains_timestamp(t1) && #[trigger] h.contains_timestamp(t2) && t1 <= t2
            && h.value(t1) < 0 ==> h.value(t2) < 0
}

// Every logged read of a closed count is at a closed message, and its view has reached that message.
pub open spec fn log_ok(pt: AtomicPointsTo<i64>, log: Set<(nat, ThreadView)>) -> bool {
    forall|e: (nat, ThreadView)| #[trigger] log.contains(e) ==> {
        &&& pt.hist().contains_timestamp(e.0)
        &&& pt.hist().value(e.0) < 0
        &&& pt.get_timestamp(e.1) is Some
        &&& e.0 <= pt.get_timestamp(e.1).unwrap()
    }
}

// Every message has a state in the log that encodes to its value.
pub open spec fn states_total(h: AtomicHistory<i64>, slog: Set<(nat, bool, nat)>) -> bool {
    forall|t: nat| #[trigger] h.contains_timestamp(t) ==> exists|c: bool, n: nat|
        #[trigger] slog.contains((t, c, n)) && h.value(t) as int == encode(c, n) && n <= MAX_COUNT
}

// Every state in the log is the state of the message at its timestamp.
pub open spec fn states_match(h: AtomicHistory<i64>, slog: Set<(nat, bool, nat)>) -> bool {
    forall|e: (nat, bool, nat)| #[trigger] slog.contains(e) ==> {
        &&& h.contains_timestamp(e.0)
        &&& h.value(e.0) as int == encode(e.1, e.2)
    }
}

/// Every logged state is at a message of the history, so the timestamp after the newest is after all of them.
pub(crate) proof fn lemma_after_all(h: AtomicHistory<i64>, slog: Set<(nat, bool, nat)>, t0: nat, tm: nat)
    requires
        contiguous(h, t0, tm),
        states_match(h, slog),
    ensures
        after_all(slog, (tm + 1) as nat),
{
    assert forall|e: (nat, bool, nat)| #[trigger] slog.contains(e) implies e.0 < tm + 1 by {
        assert(h.contains_timestamp(e.0));
    }
}

/// A read-modify-write reads the newest value: the timestamp it loads is the last of the history.
pub(crate) proof fn lemma_newest(h: AtomicHistory<i64>, t0: nat, tm: nat, loaded: nat)
    requires
        contiguous(h, t0, tm),
        h.contains_timestamp(loaded),
        !h.contains_timestamp(loaded + 1),
    ensures
        loaded == tm,
{
    assert(t0 <= loaded && loaded <= tm);
    if loaded < tm {
        assert(h.contains_timestamp(loaded + 1));
    }
}

pub(crate) proof fn lemma_encode_inj(c1: bool, n1: nat, c2: bool, n2: nat)
    requires
        n1 <= MAX_COUNT,
        n2 <= MAX_COUNT,
        encode(c1, n1) == encode(c2, n2),
    ensures
        c1 == c2 && n1 == n2,
{
}

// The state logged for the newest message is the machine's own.
pub(crate) proof fn lemma_logged_state(
    h: AtomicHistory<i64>,
    slog: Set<(nat, bool, nat)>,
    t: nat,
    c: bool,
    n: nat,
)
    requires
        states_total(h, slog),
        h.contains_timestamp(t),
        n <= MAX_COUNT,
        h.value(t) as int == encode(c, n),
    ensures
        slog.contains((t, c, n)),
{
    let (c2, n2) = choose|c2: bool, n2: nat|
        #[trigger] slog.contains((t, c2, n2)) && h.value(t) as int == encode(c2, n2)
            && n2 <= MAX_COUNT;
    lemma_encode_inj(c, n, c2, n2);
}

// A value below zero is a closed count, and masking off the sign leaves the count.
pub(crate) proof fn lemma_decode(c: bool, n: nat, v: i64)
    requires
        n <= MAX_COUNT,
        v as int == encode(c, n),
    ensures
        (v < 0) == c,
        (v & i64::MAX) as int == n as int,
{
    if c {
        assert(v < 0);
        assert((v & i64::MAX) == (v - i64::MIN) as i64) by (bit_vector)
            requires v < 0;
    } else {
        assert(v >= 0);
        assert((v & i64::MAX) == v) by (bit_vector)
            requires v >= 0;
    }
}

pub(crate) proof fn lemma_extend(
    old: AtomicHistory<i64>,
    new: AtomicHistory<i64>,
    t0: nat,
    tm: nat,
    v: i64,
    mv: ThreadView,
)
    requires
        contiguous(old, t0, tm),
        sign_monotone(old),
        old.value(tm) < 0 ==> v < 0,
        new == old.insert((tm + 1) as nat, v, mv),
    ensures
        contiguous(new, t0, (tm + 1) as nat),
        new.value((tm + 1) as nat) == v,
        forall|t: nat|
            #[trigger] old.contains_timestamp(t) ==> new.contains_timestamp(t) && new.value(t)
                == old.value(t),
        sign_monotone(new),
{
    assert forall|t: nat| #[trigger] new.contains_timestamp(t) <==> (t0 <= t && t <= tm + 1) by {
        if t == tm + 1 {
        } else {
            assert(new.contains_timestamp(t) == old.contains_timestamp(t));
        }
    }
    assert forall|t: nat| #[trigger]
        old.contains_timestamp(t) implies new.contains_timestamp(t) && new.value(t) == old.value(
        t,
    ) by {
        assert(t != tm + 1);
    }
    assert forall|t1: nat, t2: nat|
        #[trigger] new.contains_timestamp(t1) && #[trigger] new.contains_timestamp(t2) && t1 <= t2
            && new.value(t1) < 0 implies new.value(t2) < 0 by {
        if t2 == tm + 1 {
            if t1 == tm + 1 {
            } else {
                assert(old.contains_timestamp(t1));
                assert(old.contains_timestamp(tm));
                assert(old.value(tm) < 0);
            }
        } else {
            assert(old.contains_timestamp(t1));
            assert(old.contains_timestamp(t2));
        }
    }
}

pub(crate) proof fn lemma_log_kept(
    old_pt: AtomicPointsTo<i64>,
    new_pt: AtomicPointsTo<i64>,
    log: Set<(nat, ThreadView)>,
)
    requires
        log_ok(old_pt, log),
        old_pt.loc() == new_pt.loc(),
        forall|t: nat|
            #[trigger] old_pt.hist().contains_timestamp(t) ==> new_pt.hist().contains_timestamp(t)
                && new_pt.hist().value(t) == old_pt.hist().value(t),
    ensures
        log_ok(new_pt, log),
{
    assert forall|e: (nat, ThreadView)| #[trigger] log.contains(e) implies {
        &&& new_pt.hist().contains_timestamp(e.0)
        &&& new_pt.hist().value(e.0) < 0
        &&& new_pt.get_timestamp(e.1) is Some
        &&& e.0 <= new_pt.get_timestamp(e.1).unwrap()
    } by {
        old_pt.get_timestamp_loc(new_pt, e.1);
    }
}

// A logged read of a closed count means the newest message is closed too.
pub(crate) proof fn lemma_logged_means_closed(
    pt: AtomicPointsTo<i64>,
    log: Set<(nat, ThreadView)>,
    t0: nat,
    tm: nat,
    e: (nat, ThreadView),
)
    requires
        log_ok(pt, log),
        log.contains(e),
        contiguous(pt.hist(), t0, tm),
        sign_monotone(pt.hist()),
    ensures
        pt.hist().value(tm) < 0,
{
    assert(pt.hist().contains_timestamp(e.0));
    assert(pt.hist().contains_timestamp(tm));
}

pub(crate) proof fn lemma_inv_intro(
    k: HistoryKey,
    tracked pt: &AtomicPointsTo<i64>,
    tracked closed: &CountMachine::closed,
    tracked count: &CountMachine::count,
    tracked log: &CountMachine::closed_log,
    tracked slog: &CountMachine::state_log,
    tn: nat,
)
    requires
        pt.loc() == k.0,
        closed.instance_id() == k.1,
        count.instance_id() == k.1,
        log.instance_id() == k.1,
        slog.instance_id() == k.1,
        contiguous(pt.hist(), k.2, tn),
        pt.hist().value(tn) as int == encode(closed.value(), count.value()),
        count.value() <= MAX_COUNT,
        sign_monotone(pt.hist()),
        log_ok(*pt, log.value()),
        states_total(pt.hist(), slog.value()),
        states_match(pt.hist(), slog.value()),
    ensures
        HistoryPred::inv(k, (*pt, (*closed, (*count, (*log, *slog))))),
{
}

// A modification adds one message at `tm + 1` and one state for it, and keeps everything else.
pub(crate) proof fn lemma_modify(
    k: HistoryKey,
    old_pt: AtomicPointsTo<i64>,
    old_slog: Set<(nat, bool, nat)>,
    tracked pt: &AtomicPointsTo<i64>,
    tracked closed: &CountMachine::closed,
    tracked count: &CountMachine::count,
    tracked log: &CountMachine::closed_log,
    tracked slog: &CountMachine::state_log,
    tm: nat,
    mv: ThreadView,
)
    requires
        old_pt.loc() == k.0,
        pt.loc() == k.0,
        closed.instance_id() == k.1,
        count.instance_id() == k.1,
        log.instance_id() == k.1,
        slog.instance_id() == k.1,
        contiguous(old_pt.hist(), k.2, tm),
        sign_monotone(old_pt.hist()),
        states_total(old_pt.hist(), old_slog),
        states_match(old_pt.hist(), old_slog),
        pt.hist() == old_pt.hist().insert((tm + 1) as nat, pt.hist().value((tm + 1) as nat), mv),
        old_pt.hist().value(tm) < 0 ==> pt.hist().value((tm + 1) as nat) < 0,
        pt.hist().value((tm + 1) as nat) as int == encode(closed.value(), count.value()),
        count.value() <= MAX_COUNT,
        slog.value() == old_slog.insert((((tm + 1) as nat), closed.value(), count.value())),
        log_ok(*pt, log.value()),
    ensures
        HistoryPred::inv(k, (*pt, (*closed, (*count, (*log, *slog))))),
{
    let tn = (tm + 1) as nat;
    lemma_extend(old_pt.hist(), pt.hist(), k.2, tm, pt.hist().value(tn), mv);
    assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t) implies exists|c: bool, n: nat|
        #[trigger] slog.value().contains((t, c, n)) && pt.hist().value(t) as int == encode(c, n)
            && n <= MAX_COUNT by {
        if t == tn {
            assert(slog.value().contains((tn, closed.value(), count.value())));
        } else {
            assert(old_pt.hist().contains_timestamp(t));
            let (c, n) = choose|c: bool, n: nat|
                #[trigger] old_slog.contains((t, c, n)) && old_pt.hist().value(t) as int == encode(c, n)
                    && n <= MAX_COUNT;
            assert(slog.value().contains((t, c, n)));
        }
    }
    assert forall|e: (nat, bool, nat)| #[trigger] slog.value().contains(e) implies {
        &&& pt.hist().contains_timestamp(e.0)
        &&& pt.hist().value(e.0) as int == encode(e.1, e.2)
    } by {
        if e == (tn, closed.value(), count.value()) {
        } else {
            assert(old_slog.contains(e));
        }
    }
    lemma_inv_intro(k, pt, closed, count, log, slog, tn);
}


impl InvariantPredicate<HistoryKey, HistoryParts> for HistoryPred {
    open spec fn inv(k: HistoryKey, v: HistoryParts) -> bool {
        let (pt, (closed, (count, (log, slog)))) = v;
        &&& pt.loc() == k.0
        &&& closed.instance_id() == k.1
        &&& count.instance_id() == k.1
        &&& log.instance_id() == k.1
        &&& slog.instance_id() == k.1
        &&& exists|tm: nat|
            #[trigger] contiguous(pt.hist(), k.2, tm) && pt.hist().value(tm) as int == encode(
                closed.value(),
                count.value(),
            )
        &&& count.value() <= MAX_COUNT
        &&& sign_monotone(pt.hist())
        &&& log_ok(pt, log.value())
        &&& states_total(pt.hist(), slog.value())
        &&& states_match(pt.hist(), slog.value())
    }
}

/// The cursor records the newest modification while there is just one update stream.
/// Giving up that stream leaves the same history evidence for arbitrary shared calls.
pub(crate) type CountAuthority = GhostVarAuth<Option<(nat, bool, nat)>>;
pub(crate) type K = (HistoryKey, Loc);
pub(crate) type V = (HistoryParts, CountAuthority);
pub(crate) struct Pred;

impl InvariantPredicate<K, V> for Pred {
    open spec fn inv(k: K, v: V) -> bool {
        let (history, authority) = v;
        &&& HistoryPred::inv(k.0, history)
        &&& authority.id() == k.1
        &&& authority@.is_some() ==> {
            let (stamp, closed, count) = authority@.unwrap();
            &&& contiguous(history.0.hist(), k.0.2, stamp)
            &&& closed == history.1.0.value()
            &&& count == history.1.1.0.value()
        }
    }
}

pub(crate) struct AuthorityPred;

impl InvariantPredicate<vstd::tokens::InstanceId, CountMachine::authority> for AuthorityPred {
    open spec fn inv(k: vstd::tokens::InstanceId, v: CountMachine::authority) -> bool {
        v.instance_id() == k
    }
}

pub(crate) struct IssuerPred;

impl InvariantPredicate<vstd::tokens::InstanceId, CountMachine::right_issuer> for IssuerPred {
    open spec fn inv(k: vstd::tokens::InstanceId, v: CountMachine::right_issuer) -> bool {
        v.instance_id() == k
    }
}

} // verus!

euhedral_weak_memory::objective_tokens!(CountMachine {
    closed,
    count,
    closed_log,
    state_log,
    authority,
    right_issuer,
    entries,
    closed_at,
    state_at,
    left,
    joined,
    close_if_empty_rights,
    closed_if_empty,
    enter_rights
});
