// verus: proven

use super::RoutingPolicy;
#[cfg(not(verus_keep_ghost))]
use crate::frames::decode_origin;
#[cfg(not(verus_keep_ghost))]
use crate::utils::math::unsigned_multiply_high;
#[cfg(verus_keep_ghost)]
use crate::verus::header_values::{NO_CPU, decode_origin};
#[cfg(verus_keep_ghost)]
use crate::verus::math::unsigned_multiply_high;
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

pub(super) const UNREGISTERED: u8 = 0;
pub(super) const REGISTERING: u8 = 1;
pub(super) const REGISTERED: u8 = 2;
pub(super) const COMPLETE: u8 = 3;

pub(super) fn complete_registration(owner: u8, remove: impl FnOnce()) -> (first: bool)
    requires owner == REGISTERED ==> remove.requires(()),
    ensures
        first == (owner != COMPLETE),
        owner == REGISTERED ==> remove.ensures((), ()),
{
    if owner == REGISTERED {
        remove();
    }
    owner != COMPLETE
}

pub(super) fn publish_registration<H>(
    handle: H,
    begin: impl FnOnce() -> bool,
    increment: impl FnOnce(),
    settle: impl FnOnce() -> bool,
    decrement: impl FnOnce(),
    publish: impl FnOnce(H),
) -> (published: bool)
    requires
        begin.requires(()),
        begin.ensures((), true) ==> increment.requires(()) && settle.requires(()),
        begin.ensures((), true) && settle.ensures((), true) ==> publish.requires((handle,)),
        begin.ensures((), true) && settle.ensures((), false) ==> decrement.requires(()),
    ensures
        published ==> begin.ensures((), true) && increment.ensures((), ())
            && settle.ensures((), true) && publish.ensures((handle,), ()),
        !published ==> begin.ensures((), false)
            || (begin.ensures((), true) && increment.ensures((), ())
                && settle.ensures((), false) && decrement.ensures((), ())),
{
    if !begin() {
        return false;
    }
    increment();
    if !settle() {
        decrement();
        return false;
    }
    publish(handle);
    true
}

pub(super) fn close_then<T, R>(
    closing: &[T],
    close: impl Fn(&T),
    after: impl FnOnce() -> R,
) -> (result: R)
    requires
        forall|index: int| 0 <= index < closing@.len() ==>
            #[trigger] close.requires((&closing@[index],)),
        after.requires(()),
    ensures
        forall|index: int| 0 <= index < closing@.len() ==>
            #[trigger] close.ensures((&closing@[index],), ()),
        after.ensures((), result),
{
    let mut index = 0;
    while index < closing.len()
        invariant
            index <= closing@.len(),
            forall|i: int| 0 <= i < closing@.len() ==> #[trigger] close.requires((&closing@[i],)),
            forall|i: int| 0 <= i < index ==> #[trigger] close.ensures((&closing@[i],), ()),
        decreases closing@.len() - index,
    {
        close(&closing[index]);
        index += 1;
    }
    after()
}

#[derive(PartialEq, Eq)]
pub(super) enum RoutingReservation {
    Acquired,
    Existing,
    Refused,
}

pub(super) fn reserve_routing<E>(
    edges: &[E],
    reserve: impl Fn(&E) -> RoutingReservation,
    release: impl Fn(&E),
) -> (accepted: bool)
    requires
        forall|i: int| 0 <= i < edges@.len() ==> #[trigger] reserve.requires((&edges@[i],)),
        forall|i: int| 0 <= i < edges@.len() ==> #[trigger] release.requires((&edges@[i],)),
    ensures
        accepted ==> forall|i: int| 0 <= i < edges@.len() ==>
            #[trigger] reserve.ensures((&edges@[i],), RoutingReservation::Acquired)
            || reserve.ensures((&edges@[i],), RoutingReservation::Existing),
        !accepted ==> exists|failed: int| 0 <= failed < edges@.len()
            && #[trigger] reserve.ensures((&edges@[failed],), RoutingReservation::Refused)
            && forall|i: int| 0 <= i < failed ==>
                #[trigger] reserve.ensures((&edges@[i],), RoutingReservation::Existing)
                || (reserve.ensures((&edges@[i],), RoutingReservation::Acquired)
                    && release.ensures((&edges@[i],), ())),
{
    let mut acquired = Vec::with_capacity(edges.len());
    let mut index = 0;
    while index < edges.len()
        invariant
            index <= edges@.len(),
            acquired@.len() == index,
            forall|i: int| 0 <= i < edges@.len() ==> #[trigger] reserve.requires((&edges@[i],)),
            forall|i: int| 0 <= i < edges@.len() ==> #[trigger] release.requires((&edges@[i],)),
            forall|i: int| 0 <= i < index ==>
                reserve.ensures((&edges@[i],),
                    if #[trigger] acquired@[i] { RoutingReservation::Acquired } else { RoutingReservation::Existing }),
        decreases edges@.len() - index,
    {
        match reserve(&edges[index]) {
            RoutingReservation::Acquired => acquired.push(true),
            RoutingReservation::Existing => acquired.push(false),
            RoutingReservation::Refused => {
                let mut cursor = index;
                while cursor > 0
                    invariant
                        cursor <= index < edges@.len(),
                        acquired@.len() == index,
                        forall|i: int| 0 <= i < index ==> #[trigger] release.requires((&edges@[i],)),
                        forall|i: int| cursor <= i < index && acquired@[i] ==>
                            #[trigger] release.ensures((&edges@[i],), ()),
                    decreases cursor,
                {
                    cursor -= 1;
                    if acquired[cursor] {
                        release(&edges[cursor]);
                    }
                }
                assert forall|i: int| 0 <= i < index implies
                    #[trigger] reserve.ensures((&edges@[i],), RoutingReservation::Existing)
                    || (reserve.ensures((&edges@[i],), RoutingReservation::Acquired)
                        && release.ensures((&edges@[i],), ()))
                by {
                    if acquired@[i] {
                        assert(release.ensures((&edges@[i],), ()));
                    }
                }
                assert(exists|failed: int| 0 <= failed < edges@.len()
                    && #[trigger] reserve.ensures((&edges@[failed],), RoutingReservation::Refused)
                    && forall|i: int| 0 <= i < failed ==>
                        #[trigger] reserve.ensures((&edges@[i],), RoutingReservation::Existing)
                        || (reserve.ensures((&edges@[i],), RoutingReservation::Acquired)
                            && release.ensures((&edges@[i],), ()))) by {
                    let failed = index as int;
                    assert(reserve.ensures((&edges@[failed],), RoutingReservation::Refused));
                }
                return false;
            }
        }
        index += 1;
    }
    assert forall|i: int| 0 <= i < edges@.len() implies
        #[trigger] reserve.ensures((&edges@[i],), RoutingReservation::Acquired)
        || reserve.ensures((&edges@[i],), RoutingReservation::Existing)
    by {
        if acquired@[i] {
            assert(reserve.ensures((&edges@[i],), RoutingReservation::Acquired));
        }
    }
    true
}

pub(super) struct RetirementGate {
    pending: usize,
    ready: bool,
}

impl RetirementGate {
    pub(super) const fn new() -> (gate: Self)
        ensures gate.pending_closes() == 0, !gate.is_ready(),
    {
        Self { pending: 0, ready: false }
    }

    pub(super) closed spec fn pending_closes(self) -> nat { self.pending as nat }

    pub(super) closed spec fn is_ready(self) -> bool { self.ready }

    pub(super) fn ready(&self) -> (ready: bool)
        ensures ready == self.is_ready(),
    {
        self.ready
    }

    pub(super) fn start_close(&mut self)
        requires old(self).pending_closes() < usize::MAX, !old(self).is_ready(),
        ensures
            final(self).pending_closes() == old(self).pending_closes() + 1,
            !final(self).is_ready(),
    {
        self.pending += 1;
    }

    pub(super) fn finish_close(&mut self)
        requires old(self).pending_closes() > 0, !old(self).is_ready(),
        ensures
            final(self).pending_closes() + 1 == old(self).pending_closes(),
            !final(self).is_ready(),
    {
        self.pending -= 1;
    }

    pub(super) fn release_waiters(&mut self, closed: bool, no_routes: bool) -> (release: bool)
        ensures
            release == (closed && no_routes && old(self).pending_closes() == 0 && !old(self).is_ready()),
            final(self).pending_closes() == old(self).pending_closes(),
            final(self).is_ready() == (old(self).is_ready() || release),
    {
        if closed && no_routes && self.pending == 0 && !self.ready {
            self.ready = true;
            return true;
        }
        false
    }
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

pub(super) enum RouteIndex<'a> {
    Hash(u64),
    Socket(&'a [Option<usize>], Option<(u16, u16, u8)>, u64),
    Core(&'a [Option<usize>], Option<(u16, u16, u8)>, u64),
    Custom(usize),
}

pub(super) open spec fn inverse_slot(indexes: &[Option<usize>], origin: Option<usize>) -> Option<usize> {
    match origin {
        Some(id) if id < indexes@.len() => indexes@[id as int],
        _ => None,
    }
}

pub(super) open spec fn hash_index(hash: u64, size: int) -> int {
    hash as int * size / 0x1_0000_0000_0000_0000
}

pub(super) open spec fn origin_id(origin: Option<(u16, u16, u8)>, core: bool) -> Option<usize> {
    match origin {
        Some((cpu, core_id, socket_id)) if cpu != NO_CPU =>
            Some(if core { core_id as usize } else { socket_id as usize }),
        _ => None,
    }
}

#[inline(always)]
fn decode_origin_id(origin: Option<(u16, u16, u8)>, core: bool) -> (id: Option<usize>)
    ensures id == origin_id(origin, core),
{
    let (cpu, core_id, socket_id) = origin?;
    let (_, core_id, socket_id) = decode_origin(cpu, core_id, socket_id)?;
    Some(if core { core_id } else { socket_id })
}

pub(super) open spec fn chosen_index(route: RouteIndex<'_>, size: int) -> int {
    match route {
        RouteIndex::Hash(hash) => hash_index(hash, size),
        RouteIndex::Socket(indexes, origin, hash) => match inverse_slot(indexes, origin_id(origin, false)) {
            Some(slot) => slot as int,
            None => hash_index(hash, size),
        },
        RouteIndex::Core(indexes, origin, hash) => match inverse_slot(indexes, origin_id(origin, true)) {
            Some(slot) => slot as int,
            None => hash_index((hash << 31u32) | (hash >> 33u32), size),
        },
        RouteIndex::Custom(slot) => slot as int,
    }
}

#[inline(always)]
fn origin_slot(indexes: &[Option<usize>], origin: Option<usize>) -> (slot: Option<usize>)
    ensures slot == inverse_slot(indexes, origin),
{
    let id = origin?;
    match active_slot(indexes, id) {
        Some(&slot) => slot,
        None => None,
    }
}

#[inline(always)]
pub(super) fn select_route<'a, T>(slots: &'a [T], route: RouteIndex<'_>) -> (slot: Option<&'a T>)
    ensures
        0 <= chosen_index(route, slots@.len() as int) < slots@.len() ==>
            slot == Some(&slots@[chosen_index(route, slots@.len() as int)]),
        !(0 <= chosen_index(route, slots@.len() as int) < slots@.len()) ==> slot.is_none(),
{
    let size = slots.len();
    let index = match route {
        RouteIndex::Hash(hash) => route_hash_index(hash, size),
        RouteIndex::Socket(indexes, origin, hash) => match origin_slot(indexes, decode_origin_id(origin, false)) {
            Some(slot) => slot,
            None => route_hash_index(hash, size),
        },
        RouteIndex::Core(indexes, origin, hash) => match origin_slot(indexes, decode_origin_id(origin, true)) {
            Some(slot) => slot,
            None => route_core_hash_index(hash, size),
        },
        RouteIndex::Custom(slot) => slot,
    };
    active_slot(slots, index)
}

#[inline(always)]
pub(super) fn route_nonempty<F>(
    slot_count: usize,
    frame: F,
    route: impl FnOnce(F) -> Result<(), F>,
) -> (result: Result<(), F>)
    requires slot_count > 0 ==> route.requires((frame,)),
    ensures
        slot_count == 0 ==> result == Err(frame),
        slot_count > 0 ==> route.ensures((frame,), result),
{
    if slot_count == 0 {
        return Err(frame);
    }
    route(frame)
}

#[inline(always)]
pub(super) fn dispatch_route<T, F>(
    route: Option<(&[T], RouteIndex<'_>)>,
    frame: F,
    dispatch: impl FnOnce(&T, F),
) -> (result: Result<(), F>)
    requires
        match route {
            Some((slots, route)) => {
                let index = chosen_index(route, slots@.len() as int);
                0 <= index < slots@.len() ==> dispatch.requires((&slots@[index], frame))
            },
            None => true,
        },
    ensures match route {
        Some((slots, route)) => {
            let index = chosen_index(route, slots@.len() as int);
            if 0 <= index < slots@.len() {
                result == Ok(()) && dispatch.ensures((&slots@[index], frame), ())
            } else {
                result == Err(frame)
            }
        },
        None => result == Err(frame),
    },
{
    let Some((slots, route)) = route else {
        return Err(frame);
    };
    let Some(handle) = select_route(slots, route) else {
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
