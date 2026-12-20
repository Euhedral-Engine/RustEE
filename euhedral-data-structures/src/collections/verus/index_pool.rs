// verus: proven
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;

verus! {

pub(in crate::collections) open spec fn word_index(index: usize) -> int {
    (index >> 6) as int
}

pub(in crate::collections) open spec fn bit_mask(index: usize) -> u64 {
    1u64 << (index & 63) as u64
}

pub(in crate::collections) open spec fn occupied(words: Seq<u64>, index: usize) -> bool {
    words[word_index(index)] & bit_mask(index) != 0
}

pub(in crate::collections) open spec fn descending(free: Seq<usize>, capacity: nat) -> bool {
    forall|i: int| 0 <= i < free.len() ==> #[trigger] free[i] == capacity - 1 - i
}

pub(in crate::collections) open spec fn valid(
    free: Seq<usize>,
    words: Seq<u64>,
    capacity: usize,
) -> bool {
    &&& free.len() <= capacity
    &&& words.len() == (capacity as nat + 63) / 64
    &&& free.no_duplicates()
    &&& forall|i: int| 0 <= i < free.len() ==> #[trigger] free[i] < capacity
    &&& forall|index: usize| index < capacity ==> #[trigger] occupied(words, index)
        == !free.contains(index)
}

pub(in crate::collections) proof fn locate(index: usize, capacity: usize)
    requires index < capacity,
    ensures
        0 <= word_index(index) < (capacity as nat + 63) / 64,
        bit_mask(index) != 0,
        (index & 63) < 64,
{
    assert((index >> 6) == index / 64) by (bit_vector);
    assert(bit_mask(index) != 0) by (bit_vector);
    assert((index & 63) < 64) by (bit_vector);
}

pub(in crate::collections) proof fn initialized(
    free: Seq<usize>,
    words: Seq<u64>,
    capacity: usize,
)
    requires
        free.len() == capacity,
        words.len() == (capacity as nat + 63) / 64,
        descending(free, capacity as nat),
        forall|i: int| 0 <= i < words.len() ==> #[trigger] words[i] == 0,
    ensures valid(free, words, capacity),
{
    assert forall|index: usize| index < capacity implies #[trigger] occupied(words, index)
        == !free.contains(index) by {
        locate(index, capacity);
        let i = capacity as int - 1 - index as int;
        assert(free[i] == index);
        let word = words[word_index(index)];
        let bit = bit_mask(index);
        assert(word & bit == 0) by (bit_vector)
            requires word == 0;
    }
}

pub(in crate::collections) proof fn room_to_release(
    free: Seq<usize>,
    capacity: usize,
    index: usize,
)
    requires
        free.no_duplicates(),
        forall|i: int| 0 <= i < free.len() ==> #[trigger] free[i] < capacity,
        index < capacity,
        !free.contains(index),
    ensures free.len() < capacity,
{
    let all = Set::<usize>::range(0, capacity);
    range_set_properties(0usize, capacity);
    free.unique_seq_to_set();
    assert(free.to_set().subset_of(all));
    free.to_set().lemma_subset_not_in_lt(all, index);
}

pub(in crate::collections) proof fn update_bit(
    previous: Seq<u64>,
    updated: Seq<u64>,
    index: usize,
    other: usize,
    set: bool,
)
    requires
        0 <= word_index(index) < previous.len(),
        0 <= word_index(other) < previous.len(),
        updated == previous.update(word_index(index),
            if set { previous[word_index(index)] | bit_mask(index) }
            else { previous[word_index(index)] & !bit_mask(index) }),
    ensures
        occupied(updated, other) == if index == other { set } else { occupied(previous, other) },
{
    if word_index(index) == word_index(other) {
        let word = previous[word_index(index)];
        let mask = bit_mask(index);
        let other_mask = bit_mask(other);
        if index == other {
            assert(mask != 0) by (bit_vector)
                requires mask == bit_mask(index);
            assert((word | mask) & mask != 0) by (bit_vector)
                requires mask != 0;
            assert((word & !mask) & mask == 0) by (bit_vector);
        } else {
            assert((index & 63) != (other & 63)) by (bit_vector)
                requires index != other, (index >> 6) == (other >> 6);
            assert(mask & other_mask == 0) by (bit_vector)
                requires mask == bit_mask(index), other_mask == bit_mask(other),
                    (index & 63) != (other & 63);
            assert((word | mask) & other_mask == word & other_mask) by (bit_vector)
                requires mask & other_mask == 0;
            assert((word & !mask) & other_mask == word & other_mask) by (bit_vector)
                requires mask & other_mask == 0;
        }
    }
}

} // verus!
