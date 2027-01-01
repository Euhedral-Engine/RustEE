// verus: proven

use super::RoutingPolicy;
#[cfg(not(verus_keep_ghost))]
use crate::utils::math::unsigned_multiply_high;
#[cfg(verus_keep_ghost)]
#[path = "../../utils/math/multiply_high.rs"]
mod multiply_high;
#[cfg(verus_keep_ghost)]
use multiply_high::unsigned_multiply_high;
use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn route_hash_index(hash: u64, size: usize) -> (index: usize)
    ensures
        index as int == hash as int * size as int / 0x1_0000_0000_0000_0000,
        size == 0 ==> index == 0,
        size > 0 ==> index < size,
{
    unsigned_multiply_high(hash, size as u64) as usize
}

#[inline]
pub(super) fn prefers_socket_origin(policy: RoutingPolicy) -> (prefer: bool)
    ensures prefer == (policy is SocketLocal || policy is CacheLocal),
{
    policy.level() > 0
}

#[inline]
pub(super) fn prefers_core_origin(policy: RoutingPolicy) -> (prefer: bool)
    ensures prefer == (policy is CacheLocal),
{
    policy.level() > 1
}

#[inline]
pub(super) fn route_core_hash_index(hash: u64, size: usize) -> (index: usize)
    ensures
        index as int == ((hash << 31u32) | (hash >> 33u32)) as int * size as int
            / 0x1_0000_0000_0000_0000,
        size == 0 ==> index == 0,
        size > 0 ==> index < size,
{
    route_hash_index(hash.rotate_left(31), size)
}

pub(super) fn apply_valid_mapping<M, R, E>(
    mapping: M,
    preflight: impl FnOnce(&M) -> Result<(), E>,
    apply: impl FnOnce(M) -> R,
) -> (result: Result<R, E>)
    requires
        preflight.requires((&mapping,)),
        preflight.ensures((&mapping,), Ok(())) ==> apply.requires((mapping,)),
    ensures match result {
        Ok(applied) => preflight.ensures((&mapping,), Ok(())) && apply.ensures((mapping,), applied),
        Err(error) => preflight.ensures((&mapping,), Err(error)),
    },
{
    preflight(&mapping)?;
    Ok(apply(mapping))
}

pub(super) fn materialize_routes<H, T>(
    mappings: &[usize],
    indexes: &mut [Option<usize>],
    handles: &mut [Option<H>],
    resolve: impl Fn(usize) -> (H, T),
) -> (dense: Vec<T>)
    requires
        old(indexes)@.len() == old(handles)@.len(),
        forall|id: int| 0 <= id < old(indexes)@.len() ==>
            #[trigger] old(indexes)@[id] == None && old(handles)@[id] == None,
        forall|slot: int| 0 <= slot < mappings@.len() ==>
            #[trigger] mappings@[slot] < old(indexes)@.len()
            && resolve.requires((mappings@[slot],)),
        forall|a: int, b: int| 0 <= a < b < mappings@.len() ==>
            #[trigger] mappings@[a] != #[trigger] mappings@[b],
    ensures
        final(indexes)@.len() == old(indexes)@.len(),
        final(handles)@.len() == old(handles)@.len(),
        dense@.len() == mappings@.len(),
        forall|id: int| 0 <= id < final(indexes)@.len() ==>
            match #[trigger] final(indexes)@[id] {
                Some(slot) => slot < mappings@.len() && mappings@[slot as int] == id,
                None => final(handles)@[id].is_none(),
            },
        forall|slot: int| 0 <= slot < mappings@.len() ==> {
            let id = #[trigger] mappings@[slot];
            &&& final(indexes)@[id as int] == Some(slot as usize)
            &&& final(handles)@[id as int].is_some()
            &&& resolve.ensures((id,), (final(handles)@[id as int].unwrap(), dense@[slot]))
        },
{
    let mut dense = Vec::with_capacity(mappings.len());
    let mut slot = 0;
    while slot < mappings.len()
        invariant
            slot <= mappings@.len(),
            indexes@.len() == old(indexes)@.len(),
            handles@.len() == old(handles)@.len(),
            indexes@.len() == handles@.len(),
            dense@.len() == slot,
            forall|i: int| 0 <= i < mappings@.len() ==>
                #[trigger] mappings@[i] < indexes@.len() && resolve.requires((mappings@[i],)),
            forall|a: int, b: int| 0 <= a < b < mappings@.len() ==>
                #[trigger] mappings@[a] != #[trigger] mappings@[b],
            forall|id: int| 0 <= id < indexes@.len() ==> match #[trigger] indexes@[id] {
                Some(i) => i < slot && mappings@[i as int] == id,
                None => handles@[id].is_none(),
            },
            forall|i: int| 0 <= i < slot ==> {
                let id = #[trigger] mappings@[i];
                &&& indexes@[id as int] == Some(i as usize)
                &&& handles@[id as int].is_some()
                &&& resolve.ensures((id,), (handles@[id as int].unwrap(), dense@[i]))
            },
        decreases mappings@.len() - slot,
    {
        let id = mappings[slot];
        let (handle, fast) = resolve(id);
        let ghost prior_indexes = indexes@;
        let ghost prior_handles = handles@;
        let ghost prior_dense = dense@;
        indexes[id] = Some(slot);
        handles[id] = Some(handle);
        dense.push(fast);
        assert forall|i: int| 0 <= i <= slot implies
            indexes@[(#[trigger] mappings@[i]) as int] == Some(i as usize)
            && handles@[mappings@[i] as int].is_some()
            && resolve.ensures((mappings@[i],), (handles@[mappings@[i] as int].unwrap(), dense@[i]))
        by {
            let mapped = mappings@[i] as int;
            if i < slot {
                assert(mapped != id);
                assert(indexes@[mapped] == prior_indexes[mapped]);
                assert(handles@[mapped] == prior_handles[mapped]);
                assert(dense@[i] == prior_dense[i]);
            }
        }
        slot += 1;
    }
    dense
}

#[inline(always)]
pub(super) fn active_slot<T>(slots: &[T], index: usize) -> (slot: Option<&T>)
    ensures
        index < slots@.len() ==> slot == Some(&slots@[index as int]),
        index >= slots@.len() ==> slot.is_none(),
{
    if index < slots.len() {
        Some(&slots[index])
    } else {
        None
    }
}

#[inline(always)]
pub(super) fn dispatch_slot<T, F>(
    route: Option<(&[T], usize)>,
    frame: F,
    dispatch: impl FnOnce(&T, F),
) -> (result: Result<(), F>)
    requires
        match route {
            Some((slots, index)) if index < slots@.len() =>
                dispatch.requires((&slots@[index as int], frame)),
            _ => true,
        },
    ensures match route {
        Some((slots, index)) if index < slots@.len() =>
            result == Ok(()) && dispatch.ensures((&slots@[index as int], frame), ()),
        _ => result == Err(frame),
    },
{
    let Some((slots, index)) = route else {
        return Err(frame);
    };
    let Some(handle) = active_slot(slots, index) else {
        return Err(frame);
    };
    dispatch(handle, frame);
    Ok(())
}

#[inline(always)]
pub(super) fn forward_placed_frame<F>(
    frame: F,
    redirect: bool,
    route: impl FnOnce(F) -> bool,
    record: impl FnOnce(bool),
    consume: impl FnOnce(F),
)
    requires
        redirect ==> route.requires((frame,)) && record.requires((true,)) && record.requires((false,)),
        !redirect ==> consume.requires((frame,)),
    ensures
        redirect ==> exists|routed: bool|
            #[trigger] route.ensures((frame,), routed) && record.ensures((routed,), ()),
        !redirect ==> consume.ensures((frame,), ()),
{
    if redirect {
        let routed = route(frame);
        record(routed);
    } else {
        consume(frame);
    }
}

} // verus!
