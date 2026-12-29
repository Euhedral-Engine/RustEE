// verus: proven
//! Detached suffix proofs.

mod verus;

pub(in crate::pool::banked_lifo) use verus::{
    CursorStep, DetachedCheckout, DetachedPop, InstalledSuffix, SuffixUpdate,
};
