// verus: trusted
//! Fixed-size construction using the standard array initializer.

use super::{CachePadded, HeadBuilder, LifoHead};
use std::array;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(super) use super::super::value_slots::CreditIssuer as Issuer;
#[cfg(verus_keep_ghost)]
pub(super) use crate::pool::banked_lifo::trusted::{
    BankedReady as Ready, InitialHeadActors, LinkOwner as HeadOwner, RosterInvariant, RosterStartup,
};
#[cfg(not(verus_keep_ghost))]
pub(super) type InitialHeadActors = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type RosterStartup = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type RosterInvariant = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type Ready = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type HeadOwner = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type Issuer = ();

verus! {

#[verifier::external_body]
#[inline]
pub(super) fn heads<'a, const N: usize>(builder: &mut HeadBuilder<'a>)
    -> ((heads, steps): ([CachePadded<LifoHead>; N], Ghost<Seq<HeadBuilder<'a>>>))
    requires old(builder).wf(), old(builder).progress@.trace.len() == 0, old(builder).lifo.slot_head_count() == N,
    ensures
        HeadBuilder::records_steps(heads, steps@),
        steps@[0] == *old(builder),
        steps@[N as int] == *final(builder),
{
    let heads = array::from_fn(|_| builder.step());
    (heads, Ghost::assume_new())
}

} // verus!
