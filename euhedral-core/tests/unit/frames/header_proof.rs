// verus: proven

use super::header_flags::{
    ORIGIN_MARKED_BIT, OWNER_POLICY_SHIFT, POLICY_MARKED_BIT, POLICY_MASK, place, restore,
    write_origin, write_policy,
};
use vstd::prelude::*;

verus! {

fn owner_edits_control_restoration(flags: u8, owner: u8, placed: u8, replacement: u8)
    requires owner <= 2, placed <= 2, replacement <= 2,
{
    let marked = place(flags, placed, owner, true, true);
    let edited_policy = write_policy(marked, replacement);
    assert(edited_policy & ORIGIN_MARKED_BIT != 0) by (bit_vector)
        requires
            edited_policy & !(POLICY_MASK | POLICY_MARKED_BIT)
                == marked & !(POLICY_MASK | POLICY_MARKED_BIT),
            marked & ORIGIN_MARKED_BIT != 0,
            POLICY_MASK == 3, POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32;
    let restored_origin_only = restore(edited_policy);
    assert(restored_origin_only & POLICY_MASK == replacement);

    let edited_origin = write_origin(marked);
    assert(edited_origin & POLICY_MARKED_BIT != 0
        && (edited_origin >> OWNER_POLICY_SHIFT) & POLICY_MASK == owner) by (bit_vector)
        requires edited_origin & !ORIGIN_MARKED_BIT == marked & !ORIGIN_MARKED_BIT,
            marked & POLICY_MARKED_BIT != 0,
            (marked >> OWNER_POLICY_SHIFT) & POLICY_MASK == owner,
            POLICY_MASK == 3, POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32,
            OWNER_POLICY_SHIFT == 2;
    let restored_policy_only = restore(edited_origin);
    assert(restored_policy_only & POLICY_MASK == owner);
}

}
