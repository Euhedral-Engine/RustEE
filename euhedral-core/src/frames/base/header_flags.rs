// verus: proven

use super::header_values::NO_CPU;
use crate::flow_control::RoutingPolicy;
use vstd::prelude::*;

verus! {

pub(super) const POLICY_MASK: u8 = 0b0000_0011;
pub(super) const OWNER_POLICY_SHIFT: u8 = 2;
pub(super) const POLICY_MARKED_BIT: u8 = 0b0001_0000;
pub(super) const ORIGIN_MARKED_BIT: u8 = 0b0010_0000;
pub(super) const KILL_SWITCH_LENT_BIT: u8 = 0b0100_0000;
pub(super) const PLACEMENT_MASK: u8 = 0b0011_1100;

#[inline]
pub(super) const fn routing_policy_from_bits(bits: u8) -> (policy: RoutingPolicy)
    ensures policy.spec_level() == match bits & POLICY_MASK { 1 => 1nat, 2 => 2nat, _ => 0nat },
{
    match bits & POLICY_MASK {
        1 => RoutingPolicy::SocketLocal,
        2 => RoutingPolicy::CacheLocal,
        _ => RoutingPolicy::Anywhere,
    }
}

#[inline]
pub(super) fn write_origin(flags: u8) -> (updated: u8)
    ensures updated & ORIGIN_MARKED_BIT == 0,
        updated & !ORIGIN_MARKED_BIT == flags & !ORIGIN_MARKED_BIT,
{
    let updated = flags & !ORIGIN_MARKED_BIT;
    assert(updated & ORIGIN_MARKED_BIT == 0
        && updated & !ORIGIN_MARKED_BIT == flags & !ORIGIN_MARKED_BIT) by (bit_vector)
        requires updated == flags & !ORIGIN_MARKED_BIT;
    updated
}

#[inline]
pub(super) fn write_policy(flags: u8, level: u8) -> (updated: u8)
    requires level <= 2,
    ensures updated & POLICY_MASK == level,
        updated & POLICY_MARKED_BIT == 0,
        updated & !(POLICY_MASK | POLICY_MARKED_BIT) == flags & !(POLICY_MASK | POLICY_MARKED_BIT),
{
    let updated = (flags & !(POLICY_MASK | POLICY_MARKED_BIT)) | level;
    assert(updated & POLICY_MASK == level
        && updated & POLICY_MARKED_BIT == 0
        && updated & !(POLICY_MASK | POLICY_MARKED_BIT)
            == flags & !(POLICY_MASK | POLICY_MARKED_BIT)) by (bit_vector)
        requires POLICY_MASK == 3, POLICY_MARKED_BIT == 16, level <= 2,
            updated == (flags & !(POLICY_MASK | POLICY_MARKED_BIT)) | level;
    updated
}

#[inline]
pub(super) fn place(
    flags: u8,
    policy: u8,
    owner_policy: u8,
    policy_marked: bool,
    origin_marked: bool,
) -> (updated: u8)
    requires policy <= 2, owner_policy <= 2,
    ensures updated & POLICY_MASK == policy,
        (updated >> OWNER_POLICY_SHIFT) & POLICY_MASK == owner_policy,
        (updated & POLICY_MARKED_BIT != 0) == policy_marked,
        (updated & ORIGIN_MARKED_BIT != 0) == origin_marked,
        updated & KILL_SWITCH_LENT_BIT == flags & KILL_SWITCH_LENT_BIT,
{
    let updated = (flags & KILL_SWITCH_LENT_BIT)
        | policy
        | (owner_policy << OWNER_POLICY_SHIFT)
        | if policy_marked { POLICY_MARKED_BIT } else { 0 }
        | if origin_marked { ORIGIN_MARKED_BIT } else { 0 };
    assert(updated & POLICY_MASK == policy
        && (updated >> OWNER_POLICY_SHIFT) & POLICY_MASK == owner_policy
        && (updated & POLICY_MARKED_BIT != 0) == policy_marked
        && (updated & ORIGIN_MARKED_BIT != 0) == origin_marked
        && updated & KILL_SWITCH_LENT_BIT == flags & KILL_SWITCH_LENT_BIT) by (bit_vector)
        requires POLICY_MASK == 3, OWNER_POLICY_SHIFT == 2,
            POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32, KILL_SWITCH_LENT_BIT == 64,
            policy <= 2, owner_policy <= 2,
            updated == (flags & KILL_SWITCH_LENT_BIT)
                | policy
                | (owner_policy << OWNER_POLICY_SHIFT)
                | (if policy_marked { POLICY_MARKED_BIT } else { 0 })
                | (if origin_marked { ORIGIN_MARKED_BIT } else { 0 });
    updated
}

#[inline]
fn restore(flags: u8) -> (updated: u8)
    ensures updated & PLACEMENT_MASK == 0,
        updated & POLICY_MASK == if flags & POLICY_MARKED_BIT != 0 {
            (flags >> OWNER_POLICY_SHIFT) & POLICY_MASK
        } else {
            flags & POLICY_MASK
        },
        updated & !(PLACEMENT_MASK | POLICY_MASK) == flags & !(PLACEMENT_MASK | POLICY_MASK),
{
    let cleared = flags & !PLACEMENT_MASK;
    let updated = if flags & POLICY_MARKED_BIT != 0 {
        let owner_policy = (flags >> OWNER_POLICY_SHIFT) & POLICY_MASK;
        (cleared & !POLICY_MASK) | owner_policy
    } else {
        cleared
    };
    assert(updated & PLACEMENT_MASK == 0
        && updated & POLICY_MASK == (if flags & POLICY_MARKED_BIT != 0 {
            (flags >> OWNER_POLICY_SHIFT) & POLICY_MASK
        } else {
            flags & POLICY_MASK
        })
        && updated & !(PLACEMENT_MASK | POLICY_MASK)
            == flags & !(PLACEMENT_MASK | POLICY_MASK)) by (bit_vector)
        requires PLACEMENT_MASK == 60, POLICY_MARKED_BIT == 16, POLICY_MASK == 3,
            OWNER_POLICY_SHIFT == 2, cleared == flags & !PLACEMENT_MASK,
            updated == (if flags & POLICY_MARKED_BIT != 0 {
                (cleared & !POLICY_MASK) | ((flags >> OWNER_POLICY_SHIFT) & POLICY_MASK)
            } else {
                cleared
            });
    updated
}

#[inline]
pub(super) fn is_lent(flags: u8) -> (lent: bool)
    ensures lent == (flags & KILL_SWITCH_LENT_BIT != 0),
{
    flags & KILL_SWITCH_LENT_BIT != 0
}

#[inline]
fn can_lend(flags: u8, has_switch: bool) -> (accepted: bool)
    ensures accepted == (!has_switch || flags & KILL_SWITCH_LENT_BIT != 0),
{
    !has_switch || is_lent(flags)
}

#[inline]
fn mark_lent(flags: u8) -> (updated: u8)
    ensures updated & KILL_SWITCH_LENT_BIT != 0,
        updated & !KILL_SWITCH_LENT_BIT == flags & !KILL_SWITCH_LENT_BIT,
{
    let updated = flags | KILL_SWITCH_LENT_BIT;
    assert(updated & KILL_SWITCH_LENT_BIT != 0
        && updated & !KILL_SWITCH_LENT_BIT == flags & !KILL_SWITCH_LENT_BIT) by (bit_vector)
        requires updated == flags | KILL_SWITCH_LENT_BIT, KILL_SWITCH_LENT_BIT != 0;
    updated
}

#[inline]
fn clear_lent(flags: u8) -> (updated: u8)
    ensures updated & KILL_SWITCH_LENT_BIT == 0,
        updated & !KILL_SWITCH_LENT_BIT == flags & !KILL_SWITCH_LENT_BIT,
{
    let updated = flags & !KILL_SWITCH_LENT_BIT;
    assert(updated & KILL_SWITCH_LENT_BIT == 0
        && updated & !KILL_SWITCH_LENT_BIT == flags & !KILL_SWITCH_LENT_BIT) by (bit_vector)
        requires updated == flags & !KILL_SWITCH_LENT_BIT;
    updated
}

#[inline]
pub(super) fn lend_switch<T>(flags: &mut u8, slot: &mut Option<T>, switch: T) -> (lent: bool)
    ensures
        lent == (old(slot).is_none() || *old(flags) & KILL_SWITCH_LENT_BIT != 0),
        !lent ==> *final(slot) == *old(slot) && *final(flags) == *old(flags),
        lent ==> *final(slot) == Some(switch)
            && *final(flags) & KILL_SWITCH_LENT_BIT != 0
            && *final(flags) & !KILL_SWITCH_LENT_BIT == *old(flags) & !KILL_SWITCH_LENT_BIT,
{
    if !can_lend(*flags, slot.is_some()) {
        return false;
    }
    *slot = Some(switch);
    *flags = mark_lent(*flags);
    true
}

#[inline]
pub(super) fn return_switch<T>(flags: &mut u8, slot: &mut Option<T>)
    ensures
        *old(flags) & KILL_SWITCH_LENT_BIT == 0 ==>
            *final(slot) == *old(slot) && *final(flags) == *old(flags),
        *old(flags) & KILL_SWITCH_LENT_BIT != 0 ==>
            *final(slot) is None && *final(flags) & KILL_SWITCH_LENT_BIT == 0
                && *final(flags) & !KILL_SWITCH_LENT_BIT == *old(flags) & !KILL_SWITCH_LENT_BIT,
{
    if is_lent(*flags) {
        *slot = None;
        *flags = clear_lent(*flags);
    }
}

#[inline]
pub(super) fn detach_switch<T>(flags: &mut u8, slot: &mut Option<T>, replacement: T)
    requires *old(flags) & KILL_SWITCH_LENT_BIT != 0,
    ensures
        *final(slot) == Some(replacement),
        *final(flags) & KILL_SWITCH_LENT_BIT == 0,
        *final(flags) & !KILL_SWITCH_LENT_BIT == *old(flags) & !KILL_SWITCH_LENT_BIT,
{
    *slot = Some(replacement);
    *flags = clear_lent(*flags);
}

#[inline]
fn has_placement(flags: u8) -> (marked: bool)
    ensures marked == (flags & POLICY_MARKED_BIT != 0 || flags & ORIGIN_MARKED_BIT != 0),
{
    let marked = flags & (POLICY_MARKED_BIT | ORIGIN_MARKED_BIT) != 0;
    assert(marked == (flags & POLICY_MARKED_BIT != 0 || flags & ORIGIN_MARKED_BIT != 0))
        by (bit_vector) requires marked == (flags & (POLICY_MARKED_BIT | ORIGIN_MARKED_BIT) != 0);
    marked
}

#[inline]
pub(super) fn restore_placement(flags: &mut u8, saved_cpu: &mut u16) -> (resolve: Option<u16>)
    ensures
        *old(flags) & POLICY_MARKED_BIT == 0 && *old(flags) & ORIGIN_MARKED_BIT == 0 ==>
            *final(flags) == *old(flags) && *final(saved_cpu) == *old(saved_cpu),
        *old(flags) & POLICY_MARKED_BIT != 0 || *old(flags) & ORIGIN_MARKED_BIT != 0 ==>
            *final(flags) & PLACEMENT_MASK == 0 && *final(saved_cpu) == NO_CPU,
        *final(flags) & !(PLACEMENT_MASK | POLICY_MASK)
            == *old(flags) & !(PLACEMENT_MASK | POLICY_MASK),
        *final(flags) & POLICY_MASK == if *old(flags) & POLICY_MARKED_BIT != 0 {
            (*old(flags) >> OWNER_POLICY_SHIFT) & POLICY_MASK
        } else {
            *old(flags) & POLICY_MASK
        },
        resolve == if *old(flags) & ORIGIN_MARKED_BIT != 0 { Some(*old(saved_cpu)) } else { None },
{
    let previous = *flags;
    if !has_placement(previous) {
        return None;
    }
    let cpu = *saved_cpu;
    *saved_cpu = NO_CPU;
    *flags = restore(previous);
    if previous & ORIGIN_MARKED_BIT != 0 {
        Some(cpu)
    } else {
        None
    }
}

}
