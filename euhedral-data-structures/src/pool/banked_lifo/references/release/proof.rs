// verus: proven
//! Predecessor checkout and count-release evidence.

mod verus;

pub(in crate::pool::banked_lifo) use verus::{
    DebtCountRelease, MemberDecrement, PredecessorPayment,
};
