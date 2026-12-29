// verus: proven
use super::super::slab::{NONE, SlabDrain, SlabIter, SlabIterMut, Slot};
use vstd::prelude::*;
use vstd::std_specs::iter::ExactSizeIteratorSpecImpl;
use vstd::std_specs::iter::IteratorSpecImpl;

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


pub(in crate::collections) open spec fn occupied_items<T>(slots: Seq<Slot<T>>, index: nat)
    -> Seq<(usize, T)>
    decreases slots.len(),
{
    if slots.len() == 0 {
        Seq::empty()
    } else {
        let tail = occupied_items(slots.skip(1), index + 1);
        match slots[0] {
            Slot::Occupied(value) => seq![(index as usize, value)] + tail,
            Slot::Vacant { .. } => tail,
        }
    }
}

proof fn count_occupied<T>(slots: Seq<Slot<T>>, index: nat, vacancies: Seq<usize>)
    requires
        index + slots.len() <= usize::MAX,
        vacancies.no_duplicates(),
        forall|j: int| 0 <= j < vacancies.len() ==>
            index <= #[trigger] vacancies[j] < index + slots.len(),
        forall|i: int| 0 <= i < slots.len() ==>
            ((#[trigger] slots[i]) is Vacant) == vacancies.contains((index + i) as usize),
    ensures occupied_items(slots, index).len() + vacancies.len() == slots.len(),
    decreases slots.len(),
{
    if slots.len() == 0 {
        if vacancies.len() > 0 {
            let first = vacancies[0];
            assert(index <= first < index + slots.len());
            assert(false);
        }
        return;
    }
    let rest = slots.skip(1);
    if slots[0] is Vacant {
        let vacancy = choose|j: int| 0 <= j < vacancies.len() && vacancies[j] == index;
        let tail_vacancies = vacancies.remove(vacancy);
        assert forall|j: int| 0 <= j < tail_vacancies.len() implies
            index + 1 <= #[trigger] tail_vacancies[j] < index + slots.len() by {
            let prior = if j < vacancy { j } else { j + 1 };
            assert(tail_vacancies[j] == vacancies[prior]);
            assert(vacancies[prior] != vacancies[vacancy]);
        }
        assert forall|i: int| 0 <= i < rest.len() implies
            ((#[trigger] rest[i]) is Vacant) == tail_vacancies.contains((index + 1 + i) as usize) by {
            let slot_index = (index + 1 + i) as usize;
            assert(rest[i] == slots[i + 1]);
            if rest[i] is Vacant {
                let prior = choose|j: int| 0 <= j < vacancies.len() && vacancies[j] == slot_index;
                assert(prior != vacancy);
                let moved = if prior < vacancy { prior } else { prior - 1 };
                assert(tail_vacancies[moved] == slot_index);
            } else if tail_vacancies.contains(slot_index) {
                let moved = choose|j: int| 0 <= j < tail_vacancies.len() && tail_vacancies[j] == slot_index;
                let prior = if moved < vacancy { moved } else { moved + 1 };
                assert(vacancies[prior] == slot_index);
            }
        }
        assert(tail_vacancies.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < tail_vacancies.len()
                implies tail_vacancies[i] != tail_vacancies[j] by {
                let old_i = if i < vacancy { i } else { i + 1 };
                let old_j = if j < vacancy { j } else { j + 1 };
                assert(tail_vacancies[i] == vacancies[old_i]);
                assert(tail_vacancies[j] == vacancies[old_j]);
            }
        }
        count_occupied(rest, index + 1, tail_vacancies);
    } else {
        assert forall|j: int| 0 <= j < vacancies.len() implies
            index + 1 <= #[trigger] vacancies[j] < index + slots.len() by {
            if vacancies[j] == index {
                assert(vacancies.contains(index as usize));
            }
        }
        assert forall|i: int| 0 <= i < rest.len() implies
            ((#[trigger] rest[i]) is Vacant) == vacancies.contains((index + 1 + i) as usize) by {
            assert(rest[i] == slots[i + 1]);
        }
        count_occupied(rest, index + 1, vacancies);
    }
}

#[verifier::rlimit(16)]
pub(in crate::collections) proof fn coherent_occupied_count<T>(
    slots: Seq<Slot<T>>,
    free: Seq<usize>,
    len: usize,
    head: usize,
)
    requires coherent(slots, free, len, head), slots.len() <= usize::MAX,
    ensures occupied_items(slots, 0).len() == len,
{
    assert forall|i: int| 0 <= i < slots.len() implies
        ((#[trigger] slots[i]) is Vacant) == free.contains(i as usize) by {
        if free.contains(i as usize) {
            let position = choose|j: int| 0 <= j < free.len() && free[j] == i;
            assert(slots[i] == Slot::<T>::Vacant { next_free: next_free(free, position) });
        }
    }
    count_occupied(slots, 0, free);
}

pub(in crate::collections) open spec fn occupied_refs<'a, T>(slots: Seq<&'a Slot<T>>, index: nat)
    -> Seq<(usize, &'a T)>
    decreases slots.len(),
{
    if slots.len() == 0 {
        Seq::empty()
    } else {
        let tail = occupied_refs(slots.skip(1), index + 1);
        match slots[0] {
            Slot::Occupied(value) => seq![(index as usize, value)] + tail,
            Slot::Vacant { .. } => tail,
        }
    }
}

pub(in crate::collections) proof fn occupied_refs_values<T>(slots: Seq<&Slot<T>>, index: nat)
    ensures occupied_refs(slots, index).map_values(|item: (usize, &T)| (item.0, *item.1))
        == occupied_items(slots.unref(), index),
    decreases slots.len(),
{
    if slots.len() > 0 {
        let tail = slots.skip(1);
        occupied_refs_values(tail, index + 1);
        assert(tail.unref() =~= slots.unref().skip(1));
        assert(*slots[0] == slots.unref()[0]);
        assert(occupied_refs(slots, index).map_values(|item: (usize, &T)| (item.0, *item.1))
            =~= occupied_items(slots.unref(), index));
    }
}

impl<'a, T> IteratorSpecImpl for SlabIter<'a, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }

    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<Self::Item> { self.remaining_pairs() }

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(self.remaining_pairs().len(), |_: int| true)
    }

    open spec fn decrease(&self) -> Option<nat> { Some(self.reported_len() as nat) }

    #[verifier::prophetic]
    open spec fn peek(&self, _index: int) -> Option<Self::Item> { None }
}

impl<'a, T> IteratorSpecImpl for SlabDrain<'a, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }

    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<Self::Item> { self.items() }

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(self.items().len(), |_: int| true)
    }

    open spec fn decrease(&self) -> Option<nat> { Some(self.reported_len() as nat) }

    #[verifier::prophetic]
    open spec fn peek(&self, _index: int) -> Option<Self::Item> { None }
}

// The concrete methods specify values, the exact size, and the effect of the returned mutable
// borrow. Verus's generic iterator law describes a sequence of projected mutable references.
impl<'a, T> IteratorSpecImpl for SlabIterMut<'a, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }

    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<Self::Item> { Seq::empty() }

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> { Seq::empty() }

    open spec fn decrease(&self) -> Option<nat> { Some(self.reported_len() as nat) }

    #[verifier::prophetic]
    open spec fn peek(&self, _index: int) -> Option<Self::Item> { None }
}

impl<'a, T> ExactSizeIteratorSpecImpl for SlabIter<'a, T> {
    open spec fn exact_len(&self) -> usize { self.reported_len() }
}

impl<'a, T> ExactSizeIteratorSpecImpl for SlabDrain<'a, T> {
    open spec fn exact_len(&self) -> usize { self.reported_len() }
}

impl<'a, T> ExactSizeIteratorSpecImpl for SlabIterMut<'a, T> {
    open spec fn exact_len(&self) -> usize { self.reported_len() }
}

} // verus!
