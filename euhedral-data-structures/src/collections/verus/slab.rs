// verus: proven
use super::super::slab::{NONE, Slot};
use vstd::prelude::*;

verus! {

pub(in crate::collections) open spec fn first_free(free: Seq<usize>) -> usize {
    if free.len() == 0 { NONE } else { free[0] }
}

pub(in crate::collections) open spec fn next_free(free: Seq<usize>, i: int) -> usize {
    if i + 1 == free.len() { NONE } else { free[i + 1] }
}

pub(in crate::collections) open spec fn coherent<T>(
    slots: Seq<Slot<T>>,
    free: Seq<usize>,
    len: usize,
    head: usize,
) -> bool {
    &&& free.len() + len == slots.len()
    &&& first_free(free) == head
    &&& free.no_duplicates()
    &&& forall|i: int| 0 <= i < free.len() ==> {
        let slot = #[trigger] free[i];
        slot < slots.len() && slots[slot as int] == Slot::<T>::Vacant { next_free: next_free(free, i) }
    }
    &&& forall|i: int| 0 <= i < slots.len() && (#[trigger] slots[i]) is Vacant
        ==> free.contains(i as usize)
}

pub(in crate::collections) proof fn inserted<T>(
    slots: Seq<Slot<T>>,
    free: Seq<usize>,
    len: usize,
    head: usize,
    value: T,
)
    requires
        coherent(slots, free, len, head),
        slots.len() <= usize::MAX,
        len < usize::MAX,
        head != NONE ==> free.len() > 0,
        head == NONE ==> free.len() == 0,
    ensures
        if head == NONE {
            coherent(slots.push(Slot::Occupied(value)), free, (len + 1) as usize, head)
        } else {
            coherent(
                slots.update(head as int, Slot::Occupied(value)),
                free.skip(1),
                (len + 1) as usize,
                next_free(free, 0),
            )
        },
{
    if head == NONE {
        let new_slots = slots.push(Slot::Occupied(value));
        assert forall|i: int| 0 <= i < new_slots.len() && (#[trigger] new_slots[i]) is Vacant
            implies free.contains(i as usize) by {
            assert(i < slots.len());
            assert(new_slots[i] == slots[i]);
        }
    } else {
        let new_slots = slots.update(head as int, Slot::Occupied(value));
        let new_free = free.skip(1);
        assert forall|i: int| 0 <= i < new_free.len() implies {
            let slot = #[trigger] new_free[i];
            slot < new_slots.len()
                && new_slots[slot as int] == Slot::<T>::Vacant { next_free: next_free(new_free, i) }
        } by {
            assert(new_free[i] == free[i + 1]);
            assert(new_free[i] != head);
            assert(next_free(new_free, i) == next_free(free, i + 1));
        }
        assert forall|i: int| 0 <= i < new_slots.len() && (#[trigger] new_slots[i]) is Vacant
            implies new_free.contains(i as usize) by {
            assert(i != head);
            assert(new_slots[i] == slots[i]);
            let at = choose|at: int| 0 <= at < free.len() && free[at] == i;
            assert(at > 0);
            assert(new_free[at - 1] == i);
        }
    }
}

#[verifier::rlimit(12)]
pub(in crate::collections) proof fn removed<T>(
    slots: Seq<Slot<T>>,
    free: Seq<usize>,
    len: usize,
    head: usize,
    index: usize,
)
    requires
        coherent(slots, free, len, head),
        len > 0,
        slots.len() <= usize::MAX,
        index < slots.len(),
        slots[index as int] is Occupied,
    ensures
        coherent(
            slots.update(index as int, Slot::Vacant { next_free: head }),
            seq![index] + free,
            (len - 1) as usize,
            index,
        ),
{
    let new_slots = slots.update(index as int, Slot::Vacant { next_free: head });
    let new_free = seq![index] + free;
    assert(new_free[0] == index);
    assert(first_free(new_free) == index);
    assert(!free.contains(index)) by {
        if free.contains(index) {
            let at = choose|at: int| 0 <= at < free.len() && free[at] == index;
            assert(slots[free[at] as int] is Vacant);
        }
    }
    assert(new_free.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < new_free.len()
            implies new_free[i] != new_free[j] by {
            if i == 0 {
                assert(free[j - 1] != index);
            } else {
                assert(free[i - 1] != free[j - 1]);
            }
        }
    }
    assert forall|i: int| 0 <= i < new_free.len() implies {
        let slot = #[trigger] new_free[i];
        slot < new_slots.len()
            && new_slots[slot as int] == Slot::<T>::Vacant { next_free: next_free(new_free, i) }
    } by {
        if i == 0 {
            assert(next_free(new_free, 0) == head);
        } else {
            assert(new_free[i] == free[i - 1]);
            assert(new_free[i] != index);
            assert(next_free(new_free, i) == next_free(free, i - 1));
        }
    }
    assert forall|i: int| 0 <= i < new_slots.len() && (#[trigger] new_slots[i]) is Vacant
        implies new_free.contains(i as usize) by {
        if i == index {
            assert(new_free[0] == index);
        } else {
            assert(new_slots[i] == slots[i]);
            assert(i == i as usize as int);
            let at = choose|at: int| 0 <= at < free.len() && free[at] == i as usize;
            assert(new_free[at + 1] == i);
        }
    }
}

} // verus!
