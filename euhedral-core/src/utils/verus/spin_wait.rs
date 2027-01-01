// verus: trusted
//! Thread scheduling calls can return without progress.

use std::time::Duration;
use vstd::prelude::*;

verus! {

pub assume_specification[std::thread::yield_now]();
pub assume_specification[std::thread::park_timeout](duration: Duration);

} // verus!
