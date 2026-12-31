// verus: proven

use super::header_flags::{
    ORIGIN_MARKED_BIT, OWNER_POLICY_SHIFT, POLICY_MARKED_BIT, POLICY_MASK, place,
    restore_placement, write_origin, write_policy,
};
use vstd::prelude::*;

verus! {

fn owner_edits_control_restoration(
    flags: u8, owner: u8, placed: u8, replacement: u8, saved_cpu: u16, current_cpu: u16,
)
    requires owner <= 2, placed <= 2, replacement <= 2, saved_cpu != current_cpu,
{
    let marked = place(flags, placed, owner, true, true);
    let mut edited_policy = write_policy(marked, replacement);
    assert(edited_policy & ORIGIN_MARKED_BIT != 0) by (bit_vector)
        requires
            edited_policy & !(POLICY_MASK | POLICY_MARKED_BIT)
                == marked & !(POLICY_MASK | POLICY_MARKED_BIT),
            marked & ORIGIN_MARKED_BIT != 0,
            POLICY_MASK == 3, POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32;
    let mut owner_cpu = saved_cpu;
    let resolve = restore_placement(&mut edited_policy, &mut owner_cpu);
    assert(edited_policy & POLICY_MASK == replacement);
    assert(resolve == Some(saved_cpu) && resolve != Some(current_cpu));

    let mut edited_origin = write_origin(marked);
    assert(edited_origin & POLICY_MARKED_BIT != 0
        && (edited_origin >> OWNER_POLICY_SHIFT) & POLICY_MASK == owner) by (bit_vector)
        requires edited_origin & !ORIGIN_MARKED_BIT == marked & !ORIGIN_MARKED_BIT,
            marked & POLICY_MARKED_BIT != 0,
            (marked >> OWNER_POLICY_SHIFT) & POLICY_MASK == owner,
            POLICY_MASK == 3, POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32,
            OWNER_POLICY_SHIFT == 2;
    let mut owner_cpu = saved_cpu;
    let resolve = restore_placement(&mut edited_origin, &mut owner_cpu);
    assert(edited_origin & POLICY_MASK == owner && resolve is None);

    let origin_written = write_origin(marked);
    let mut both_edits = write_policy(origin_written, replacement);
    assert(both_edits & ORIGIN_MARKED_BIT == 0) by (bit_vector)
        requires origin_written & ORIGIN_MARKED_BIT == 0,
            both_edits & !(POLICY_MASK | POLICY_MARKED_BIT)
                == origin_written & !(POLICY_MASK | POLICY_MARKED_BIT),
            POLICY_MASK == 3, POLICY_MARKED_BIT == 16, ORIGIN_MARKED_BIT == 32;
    let mut owner_cpu = saved_cpu;
    let resolve = restore_placement(&mut both_edits, &mut owner_cpu);
    assert(both_edits & POLICY_MASK == replacement && resolve is None);
    assert(owner_cpu == saved_cpu);

    let mut unedited = marked;
    let mut owner_cpu = saved_cpu;
    let resolve = restore_placement(&mut unedited, &mut owner_cpu);
    assert(unedited & POLICY_MASK == owner && resolve == Some(saved_cpu));
    assert(resolve != Some(current_cpu));

    let mut unmarked = place(flags, placed, owner, false, false);
    let original = unmarked;
    let mut owner_cpu = saved_cpu;
    let resolve = restore_placement(&mut unmarked, &mut owner_cpu);
    assert(resolve is None && unmarked == original && owner_cpu == saved_cpu);
}

}
