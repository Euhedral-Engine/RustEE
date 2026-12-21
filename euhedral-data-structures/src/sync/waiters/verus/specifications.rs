// verus: trusted
//! Standard thread handles and their stable identity.

use super::same_thread;
use std::thread::{Thread, current};
use std::time::Instant;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExThread(Thread);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInstant(Instant);

pub assume_specification[current]() -> Thread;

pub uninterp spec fn thread_id(thread: Thread) -> int;

pub open spec fn same_thread_spec(left: Thread, right: Thread) -> bool {
    thread_id(left) == thread_id(right)
}

pub assume_specification[<Thread as Clone>::clone](thread: &Thread) -> (result: Thread)
    ensures result == *thread,
;

pub assume_specification[same_thread](left: &Thread, right: &Thread) -> (result: bool)
    ensures result == same_thread_spec(*left, *right),
    opens_invariants none
    no_unwind
;

} // verus!
