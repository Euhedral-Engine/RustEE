// verus: proven

#[cfg(verus_keep_ghost)]
use super::frame_ordering_receipts::{SwitchRead, SwitchWrite};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::std_bool::{
    _VERUS_VERIFIED_load_bool, _VERUS_VERIFIED_new_bool, _VERUS_VERIFIED_store_bool,
};
use euhedral_weak_memory::atomic_weak::std_bool::{AtomicBool, load_bool, new_bool, store_bool};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, load_acquire, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

pub(crate) const NO_CPU: u16 = u16::MAX;

#[inline]
pub(super) fn encode_origin(cpu: usize, core: usize, socket: usize) -> (out: (u16, u16, u8))
    ensures
        out.0 != NO_CPU,
        out.0 as usize == if cpu < NO_CPU as usize { cpu } else { (NO_CPU - 1) as usize },
        out.1 as usize == if core <= u16::MAX as usize { core } else { u16::MAX as usize },
        out.2 as usize == if socket <= u8::MAX as usize { socket } else { u8::MAX as usize },
{
    (
        cpu.min((NO_CPU - 1) as usize) as u16,
        core.min(u16::MAX as usize) as u16,
        socket.min(u8::MAX as usize) as u8,
    )
}

#[inline]
pub(crate) const fn decode_origin(cpu: u16, core: u16, socket: u8) -> (out: Option<(usize, usize, usize)>)
    ensures out == if cpu == NO_CPU { None } else { Some((cpu as usize, core as usize, socket as usize)) },
{
    if cpu == NO_CPU {
        None
    } else {
        Some((cpu as usize, core as usize, socket as usize))
    }
}

#[inline]
pub(super) fn route_with_mix(id_hash: u64, mixed: u64) -> (out: u64)
    ensures out == id_hash ^ mixed, (out == id_hash) == (mixed == 0),
{
    let out = id_hash ^ mixed;
    assert((out == id_hash) == (mixed == 0)) by (bit_vector)
        requires out == id_hash ^ mixed;
    out
}

#[inline]
pub(super) fn randomize_routing(id_hash: &u64, routing_hash: &mut u64, mixed: u64)
    requires mixed != 0,
    ensures *final(routing_hash) == *id_hash ^ mixed, *final(routing_hash) != *id_hash,
{
    *routing_hash = route_with_mix(*id_hash, mixed);
}

} // verus!

#[verus_verify]
#[inline]
#[verus_spec(switch =>
    with -> init: (Tracked<AtomicPointsTo<bool>>, Tracked<ViewSeen>, Ghost<nat>)
    ensures switch.loc() == init.0@.loc(),
        init.0@.hist().is_singleton(init.2@, (true, init.1@@)),
        init.0@.get_timestamp(init.1@@) == Some(init.2@),
)]
pub fn new_stopped_switch() -> AtomicBool {
    proof_decl! { let tracked points; let tracked view; let ghost first; }
    let switch = {
        proof_with! { => (Tracked(points), Tracked(view), Ghost(first)) }
        new_bool(true)
    };
    proof_with! { |= (Tracked(points), Tracked(view), Ghost(first)) }
    switch
}

#[verus_verify]
#[inline(always)]
#[verus_spec(alive =>
    with Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points): Tracked<Option<&AtomicPointsTo<bool>>>
        -> receipt: Ghost<Option<SwitchRead>>
    requires switch matches Some(s) ==> points.is_some() && s.loc() == points.unwrap().loc(),
    ensures
        switch.is_none() ==> alive && receipt@.is_none() && final(view)@ == old(view)@,
        switch matches Some(s) ==> receipt@ matches Some(read) &&
            read.location == s.loc() && read.stopped == !alive &&
            read.before == old(view)@ && read.after == final(view)@ &&
            read.load.order == Ordering::Acquire &&
            load_acquire(*points.unwrap(), read.before, read.after, read.stopped,
                read.load.timestamp, read.load.message_view),
)]
pub fn sample_liveness(switch: Option<&AtomicBool>) -> bool {
    if let Some(switch) = switch {
        proof_decl! {
            let tracked point = points.tracked_unwrap();
            let ghost before = view@;
        }
        proof_decl! { let ghost load; }
        let stopped = {
            proof_with! { Tracked(view), Tracked(point) => Ghost(load) }
            load_bool(switch, Ordering::Acquire)
        };
        proof_decl! {
            let ghost read = Some(SwitchRead {
                location: switch.loc(), stopped, before, after: view@, load,
            });
        }
        proof_with! { |= Ghost(read) }
        !stopped
    } else {
        proof_with! { |= Ghost(None) }
        true
    }
}

#[verus_verify]
#[inline(always)]
#[verus_spec(
    with Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(points): Tracked<&mut Option<AtomicPointsTo<bool>>>
        -> receipt: Ghost<Option<SwitchWrite>>
    requires switch matches Some(s) ==> old(points).is_some() && s.loc() == old(points).unwrap().loc(),
    ensures
        switch.is_none() ==> receipt@.is_none() && *final(points) == *old(points) &&
            final(view)@ == old(view)@,
        switch matches Some(s) ==> receipt@ matches Some(write) &&
            final(points).is_some() && write.location == s.loc() &&
            write.before == old(view)@ && write.after == final(view)@ &&
            write.store.order == Ordering::Release &&
            store_release(old(points).unwrap(), final(points).unwrap(), write.before, write.after,
                true, write.store.timestamp, write.store.message_view),
)]
#[allow(
    clippy::unused_unit,
    reason = "the proof receipt is paired with the unit result"
)]
pub fn stop_shared(switch: Option<&AtomicBool>) {
    if let Some(switch) = switch {
        proof_decl! {
            let tracked point = points.tracked_borrow_mut();
            let ghost before = view@;
        }
        proof_decl! { let ghost store; }
        {
            proof_with! { Tracked(view), Tracked(point) => Ghost(store) }
            store_bool(switch, true, Ordering::Release);
        }
        proof_decl! {
            let ghost write = Some(SwitchWrite {
                location: switch.loc(), before, after: view@, store,
            });
        }
        proof_with! { |= Ghost(write) }
        ()
    } else {
        proof_with! { |= Ghost(None) }
        ()
    }
}
