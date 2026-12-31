// verus: proven

use vstd::prelude::*;

verus! {

pub(super) const NO_CPU: u16 = u16::MAX;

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
pub(super) const fn decode_origin(cpu: u16, core: u16, socket: u8) -> (out: Option<(usize, usize, usize)>)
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

#[inline(always)]
pub(super) fn sample_liveness<T>(switch: Option<&T>, load: impl FnOnce(&T) -> bool) -> (alive: bool)
    requires switch matches Some(s) ==> load.requires((s,)),
    ensures switch is None ==> alive,
        switch matches Some(s) ==> load.ensures((s,), !alive),
{
    match switch {
        Some(switch) => !load(switch),
        None => true,
    }
}

#[inline(always)]
pub(super) fn stop_shared<T>(switch: Option<&T>, store: impl FnOnce(&T))
    requires switch matches Some(s) ==> store.requires((s,)),
    ensures switch matches Some(s) ==> store.ensures((s,), ()),
{
    if let Some(switch) = switch {
        store(switch);
    }
}

}
