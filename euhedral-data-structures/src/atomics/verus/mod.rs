//! The ghost state and specifications the Verus proofs of this folder's atomics use. Only the proofs read them; the
//! plain build keeps the empty stand-ins the proved code's ghost fields name and the one accessor it calls.

pub(crate) mod closable_count;
pub(crate) mod padding;
