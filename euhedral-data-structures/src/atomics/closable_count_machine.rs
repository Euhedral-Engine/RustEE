//! The abstract state behind the closable count, which the proofs in `closable_count` use.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

#[cfg(verus_keep_ghost)]
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

/// Stand-ins for the state machine's tokens in the plain build, where the proofs are stripped. The
/// machine's expansion for a `count` field is not valid without Verus (it implements `CountToken`
/// methods that the plain `vstd` trait does not have), so it is built only when Verus runs. These
/// types carry no data and no code runs on them.
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_camel_case_types,
    reason = "the stand-ins take the names the state machine macro gives its tokens"
)]
pub(crate) mod CountMachine {
    pub struct Instance;
    pub struct closed;
    pub struct count;
    pub struct entries;
    pub struct closed_seen;
    pub struct left;
}

verus! {

/// The sign bit of the count: set once the count is closed.
pub(crate) const CLOSED: i64 = i64::MIN;

pub(crate) spec const MAX_COUNT: nat = 0x7fff_ffff_ffff_ffff;

// The abstract count. `closed` and `count` are the atomic's two parts; `entries` holds one token per
// entry that is in; `left` holds one token per entry that left, and only a leave makes one;
// `closed_seen` is a persistent proof that the count was closed.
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

        #[sharding(count)]
        pub left: nat,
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
            init left = 0;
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

    // Leaving needs the tokens of the entries left, so it cannot take off more than entered, and it
    // gives the receipt that only a leave makes.
    transition!{
        leave(n: nat) {
            remove entries -= (n);
            update count = (pre.count - n) as nat;
            add left += (n);
        }
    }

    transition!{
        no_entries() {
            add entries += (0);
        }
    }

    transition!{
        no_left() {
            add left += (0);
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

    #[inductive(no_left)]
    fn no_left_inductive(pre: Self, post: Self) {}

    #[inductive(observe_closed)]
    fn observe_closed_inductive(pre: Self, post: Self) {}

    #[inductive(close)]
    fn close_inductive(pre: Self, post: Self) {}

    #[inductive(close_if_empty)]
    fn close_if_empty_inductive(pre: Self, post: Self) {}
});

#[allow(dead_code, reason = "read only by the proofs")]
/// What the atomic's ghost state holds: the two variable parts of the machine.
pub(crate) tracked struct Parts {
    pub tracked closed: CountMachine::closed,
    pub tracked count: CountMachine::count,
}

/// The atomic's value for an abstract state.
pub(crate) open spec fn encode(closed: bool, count: nat) -> int {
    if closed {
        CLOSED as int + count as int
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

pub(crate) proof fn lemma_and_max(v: i64)
    ensures
        (v & i64::MAX) as int == if v < 0 { v as int - CLOSED as int } else { v as int },
{
    assert((v & i64::MAX) == (if v < 0 { (v - i64::MIN) as i64 } else { v })) by (bit_vector);
}

} // verus!
