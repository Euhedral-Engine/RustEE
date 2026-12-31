// verus: proven

use super::header_flags::{
    ORIGIN_MARKED_BIT, OWNER_POLICY_SHIFT, POLICY_MARKED_BIT, POLICY_MASK, place,
    restore_placement, write_origin, write_policy,
};
use vstd::prelude::*;

verus! {

proof fn edits_control_restoration(
    flags: u8,
    saved_policy: u8,
    placed_policy: u8,
    replacement_policy: u8,
    saved_cpu: u16,
    current_cpu: u16,
    edit_origin: bool,
    edit_policy: bool,
    marked: u8,
    after_origin: u8,
    edited: u8,
    restored_flags: &&mut u8,
    restored_cpu: &&mut u16,
    resolve: Option<u16>,
)
    requires
        saved_policy <= 2, placed_policy <= 2, replacement_policy <= 2,
        saved_cpu != current_cpu,
        call_ensures(place, (flags, placed_policy, saved_policy, true, true), marked),
        if edit_origin { call_ensures(write_origin, (marked,), after_origin) }
            else { after_origin == marked },
        if edit_policy { call_ensures(write_policy, (after_origin, replacement_policy), edited) }
            else { edited == after_origin },
        mut_ref_current(*restored_flags) == edited,
        mut_ref_current(*restored_cpu) == saved_cpu,
        call_ensures(restore_placement, (*restored_flags, *restored_cpu), resolve),
{
    assert(call_requires(place, (flags, placed_policy, saved_policy, true, true)));
    assert(call_requires(write_origin, (marked,)));
    assert(call_requires(write_policy, (after_origin, replacement_policy)));
    assert(call_requires(restore_placement, (*restored_flags, *restored_cpu)));
    assert(after_origin & !ORIGIN_MARKED_BIT == marked & !ORIGIN_MARKED_BIT);
    assert((after_origin & ORIGIN_MARKED_BIT != 0) == !edit_origin);
    assert(edited & !(POLICY_MASK | POLICY_MARKED_BIT)
        == after_origin & !(POLICY_MASK | POLICY_MARKED_BIT));
    assert((edited & ORIGIN_MARKED_BIT != 0) == !edit_origin) by (bit_vector)
        requires edited & !(POLICY_MASK | POLICY_MARKED_BIT)
                == after_origin & !(POLICY_MASK | POLICY_MARKED_BIT),
            (after_origin & ORIGIN_MARKED_BIT != 0) == !edit_origin,
            POLICY_MASK == 3, POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32;
    if edit_policy {
        assert(edited & POLICY_MARKED_BIT == 0);
        assert(mut_ref_future(*restored_flags) & POLICY_MASK == replacement_policy);
    } else {
        assert(edited & POLICY_MARKED_BIT != 0
            && (edited >> OWNER_POLICY_SHIFT) & POLICY_MASK == saved_policy) by (bit_vector)
            requires edited & !ORIGIN_MARKED_BIT == marked & !ORIGIN_MARKED_BIT,
                marked & POLICY_MARKED_BIT != 0,
                (marked >> OWNER_POLICY_SHIFT) & POLICY_MASK == saved_policy,
                POLICY_MASK == 3, POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32,
                OWNER_POLICY_SHIFT == 2;
        assert(mut_ref_future(*restored_flags) & POLICY_MASK == saved_policy);
    }
    if edit_origin {
        assert(resolve.is_none());
    } else {
        assert(resolve == Some(saved_cpu) && resolve != Some(current_cpu));
    }
    if edit_origin && edit_policy {
        assert(mut_ref_future(*restored_flags) == edited);
        assert(mut_ref_future(*restored_cpu) == saved_cpu);
    }
}

proof fn unmarked_placement_is_unchanged_on_restoration(
    flags: u8,
    policy: u8,
    saved_policy: u8,
    saved_cpu: u16,
    marked: u8,
    restored_flags: &&mut u8,
    restored_cpu: &&mut u16,
    resolve: Option<u16>,
)
    requires
        policy <= 2, saved_policy <= 2,
        call_ensures(place, (flags, policy, saved_policy, false, false), marked),
        mut_ref_current(*restored_flags) == marked,
        mut_ref_current(*restored_cpu) == saved_cpu,
        call_ensures(restore_placement, (*restored_flags, *restored_cpu), resolve),
{
    assert(call_requires(place, (flags, policy, saved_policy, false, false)));
    assert(call_requires(restore_placement, (*restored_flags, *restored_cpu)));
    assert(resolve.is_none());
    assert(mut_ref_future(*restored_flags) == marked);
    assert(mut_ref_future(*restored_cpu) == saved_cpu);
}

} // verus!
