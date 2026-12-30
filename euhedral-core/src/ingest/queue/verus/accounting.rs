// verus: proven
use vstd::prelude::*;

verus! {

pub(crate) open spec fn updated(add: bool, before: i64, amount: u64, after: i64) -> bool {
    let current = before as u64;
    let total = after as u64;
    if add {
        total as int == if current + amount <= u64::MAX { current + amount } else { u64::MAX as int }
    } else {
        total as int == if amount <= current { current - amount } else { 0 }
    }
}

}
