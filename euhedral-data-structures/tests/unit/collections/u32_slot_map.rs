use super::*;
use std::collections::{HashMap, HashSet};

/// Verifies every structural invariant of `map` and exact equivalence with `expected`.
fn assert_invariants(map: &U32SlotMap, expected: &HashMap<u32, usize>) {
    let cap = map.table_capacity();
    assert!(cap.is_power_of_two());
    assert_eq!(map.mask, cap - 1);
    assert!(map.len() <= map.max_entries());
    assert!(map.max_entries() * 2 <= cap);
    assert_eq!(map.len(), expected.len());
    assert_eq!(map.is_empty(), expected.is_empty());

    let mut seen_keys = HashSet::with_capacity(map.len());
    let mut occupied_count = 0usize;

    for (idx, slot) in map.slots.iter().enumerate() {
        if !slot.occupied {
            continue;
        }
        occupied_count += 1;
        assert!(
            seen_keys.insert(slot.key),
            "duplicate key {} found at slot {idx}",
            slot.key
        );
        assert_eq!(
            expected.get(&slot.key).copied(),
            Some(slot.value),
            "slot {idx} holds ({}, {}), expected {:?}",
            slot.key,
            slot.value,
            expected.get(&slot.key)
        );

        // Probe-chain contiguity invariant: no empty slot may lie between `home` and `idx`.
        let home = map.bucket_index(slot.key);
        let mut cursor = home;
        while cursor != idx {
            assert!(
                map.slots[cursor].occupied,
                "broken probe chain for key {} (home={home}, slot={idx}): gap at {cursor}",
                slot.key
            );
            cursor = (cursor + 1) & map.mask;
        }
    }

    assert_eq!(occupied_count, map.len());
    assert!(
        occupied_count < cap,
        "at least one slot must remain unoccupied"
    );

    for (&key, &val) in expected {
        assert_eq!(map.get(key), Some(val), "missing key {key}");
        assert!(map.contains_key(key), "contains_key false for {key}");
    }

    let iter = map.iter();
    assert_eq!(iter.len(), expected.len());
    let collected: HashMap<u32, usize> = iter.collect();
    assert_eq!(collected, *expected);
}

/// Finds `count` distinct `u32` keys starting from `start` whose home bucket equals `target`.
fn keys_for_bucket(map: &U32SlotMap, target: usize, count: usize, start: u32) -> Vec<u32> {
    let mut found = Vec::with_capacity(count);
    let mut candidate = start;
    while found.len() < count {
        if map.bucket_index(candidate) == target {
            found.push(candidate);
        }
        candidate = candidate.wrapping_add(1);
    }
    found
}

/// Generates all permutations of `items` deterministically (Heap's algorithm).
fn permutations<T: Copy>(items: &[T]) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    let mut arr = items.to_vec();
    let n = arr.len();
    let mut c = vec![0usize; n];
    out.push(arr.clone());
    let mut i = 0;
    while i < n {
        if c[i] < i {
            if i % 2 == 0 {
                arr.swap(0, i);
            } else {
                arr.swap(c[i], i);
            }
            out.push(arr.clone());
            c[i] += 1;
            i = 0;
        } else {
            c[i] = 0;
            i += 1;
        }
    }
    out
}

struct Xorshift64(u64);

impl Xorshift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

#[test]
fn slot_layout_is_compact() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(size_of::<Slot>(), 16);
        assert_eq!(size_of::<Result<Option<usize>, SlotMapFull>>(), 16);
    }
    #[cfg(target_pointer_width = "32")]
    {
        assert_eq!(size_of::<Slot>(), 12);
    }
}

#[test]
fn with_max_entries_validates_bounds_and_sizes_power_of_two() {
    let zero_err = U32SlotMap::with_max_entries(0).unwrap_err();
    assert_eq!(zero_err, SlotMapCapacityError::Zero);
    assert!(zero_err.to_string().contains('0'));

    for bad in [
        U32SlotMap::MAX_ENTRIES + 1,
        usize::MAX / 2,
        usize::MAX / 2 + 1,
        usize::MAX,
    ] {
        let err = U32SlotMap::with_max_entries(bad).unwrap_err();
        assert_eq!(
            err,
            SlotMapCapacityError::TooLarge {
                requested: bad,
                max: U32SlotMap::MAX_ENTRIES,
            }
        );
        assert!(err.to_string().contains(&bad.to_string()));
    }

    for (max_entries, expected_cap) in [
        (1, 2),
        (2, 4),
        (3, 8),
        (4, 8),
        (5, 16),
        (8, 16),
        (9, 32),
        (100, 256),
        (128, 256),
        (129, 512),
    ] {
        let map = U32SlotMap::with_max_entries(max_entries).unwrap();
        assert_eq!(map.max_entries(), max_entries);
        assert_eq!(map.table_capacity(), expected_cap);
        assert!(map.table_capacity().is_power_of_two());
        assert!(map.table_capacity() >= 2 * max_entries);
        assert_eq!(map.len(), 0);
        assert!(map.is_empty());
    }
}

#[test]
fn crud_full_domain_updates_at_capacity_and_refuses_when_full() {
    let mut map = U32SlotMap::with_max_entries(4).unwrap();
    let mut expected = HashMap::new();

    // Empty lookups, removals, and idempotent clear.
    assert_eq!(map.get(0), None);
    assert_eq!(map.get(u32::MAX), None);
    assert!(!map.contains_key(0));
    assert_eq!(map.remove(0), None);
    map.clear();
    assert_invariants(&map, &expected);

    // Full u32 key domain (including 0 and u32::MAX) and full usize value domain (0 and usize::MAX).
    let pairs = [
        (0u32, 0usize),
        (1u32, usize::MAX),
        (u32::MAX - 1, 42usize),
        (u32::MAX, usize::MAX - 1),
    ];
    for (k, v) in pairs {
        assert_eq!(map.insert(k, v), Ok(None));
        expected.insert(k, v);
        assert_invariants(&map, &expected);
    }

    // Updating existing keys succeeds even when at max_entries.
    assert_eq!(map.insert(0, usize::MAX), Ok(Some(0)));
    expected.insert(0, usize::MAX);
    assert_eq!(map.insert(u32::MAX, 0), Ok(Some(usize::MAX - 1)));
    expected.insert(u32::MAX, 0);
    assert_invariants(&map, &expected);

    // Inserting a new key at max_entries refuses cleanly with zero mutation.
    let full_err = map.insert(7, 999).unwrap_err();
    assert_eq!(full_err, SlotMapFull);
    assert!(!full_err.to_string().is_empty());
    assert!(!map.contains_key(7));
    assert_eq!(map.get(7), None);
    assert_invariants(&map, &expected);

    // Removing an absent key is a no-op.
    assert_eq!(map.remove(7), None);
    assert_invariants(&map, &expected);

    // Remove one entry, then insert a new key into the freed capacity.
    assert_eq!(map.remove(1), Some(usize::MAX));
    expected.remove(&1);
    assert_eq!(map.remove(1), None);
    assert_invariants(&map, &expected);

    assert_eq!(map.insert(7, 999), Ok(None));
    expected.insert(7, 999);
    assert_invariants(&map, &expected);

    // Debug, Clone, and IntoIterator for &U32SlotMap.
    let cloned = map.clone();
    assert_invariants(&cloned, &expected);
    let debug_text = format!("{map:?}");
    assert!(debug_text.contains("U32SlotMap"));
    assert!(debug_text.contains("max_entries: 4"));
    let via_into_iter: HashMap<u32, usize> = (&map).into_iter().collect();
    assert_eq!(via_into_iter, expected);

    // ExactSizeIterator, mid-iteration Clone, and FusedIterator checks.
    let mut iter = map.iter();
    assert_eq!(iter.len(), 4);
    let first = iter.next().unwrap();
    assert_eq!(iter.len(), 3);
    let second = iter.next().unwrap();
    assert_eq!(iter.len(), 2);

    let mid_clone = iter.clone();
    assert_eq!(mid_clone.len(), 2);
    let remaining_from_clone: Vec<(u32, usize)> = mid_clone.collect();

    let mut remaining_from_orig = Vec::with_capacity(2);
    for expected_remaining in [1usize, 0] {
        remaining_from_orig.push(iter.next().unwrap());
        assert_eq!(iter.len(), expected_remaining);
    }
    assert_eq!(remaining_from_clone, remaining_from_orig);

    let mut combined = vec![first, second];
    combined.extend(remaining_from_orig);
    assert_eq!(
        combined.into_iter().collect::<HashMap<u32, usize>>(),
        expected
    );
    assert_eq!(iter.next(), None);
    assert_eq!(iter.next(), None);

    // Clear resets and allows immediate reuse without losing capacity.
    map.clear();
    expected.clear();
    assert_invariants(&map, &expected);
    assert_eq!(map.insert(0, 123), Ok(None));
    expected.insert(0, 123);
    assert_invariants(&map, &expected);
}

#[test]
fn single_entry_map_handles_collisions_and_wraparound() {
    let mut map = U32SlotMap::with_max_entries(1).unwrap();
    assert_eq!(map.table_capacity(), 2);

    let k0 = keys_for_bucket(&map, 0, 2, 0);
    let k1 = keys_for_bucket(&map, 1, 2, 0);

    for (first, second) in [(k0[0], k0[1]), (k1[0], k1[1]), (k1[0], k0[0])] {
        assert_eq!(map.insert(first, 10), Ok(None));
        assert_eq!(map.insert(first, 20), Ok(Some(10)));
        assert_eq!(map.insert(second, 30), Err(SlotMapFull));
        assert_eq!(map.get(first), Some(20));
        assert_eq!(map.get(second), None);
        assert_eq!(map.remove(second), None);
        assert_eq!(map.remove(first), Some(20));
        assert!(map.is_empty());
    }
}

#[test]
fn backward_shift_wraparound_all_deletion_orders_preserve_invariants() {
    let base = U32SlotMap::with_max_entries(4).unwrap();
    assert_eq!(base.table_capacity(), 8);

    let b6 = keys_for_bucket(&base, 6, 4, 0);
    let b7 = keys_for_bucket(&base, 7, 4, 100);
    let b0 = keys_for_bucket(&base, 0, 4, 200);
    let b1 = keys_for_bucket(&base, 1, 4, 300);

    // Scenarios that force clusters to wrap across index 7 -> 0 -> 1 -> 2:
    // 1. All four keys hash to bucket 7 (occupying 7, 0, 1, 2).
    // 2. Keys with homes [6, 7, 7, 0] (occupying 6, 7, 0, 1).
    // 3. Keys with homes [7, 0, 7, 1] (unmoved home=0 sits between hole=7 and home=7 at slot 2).
    // 4. Keys with homes [7, 7, 0, 1] (displaced home=7 wraps to 0, pushing home=0 and home=1).
    // 5. Keys with homes [6, 6, 7, 1] (two clusters meet across wraparound).
    let scenarios: [[u32; 4]; 5] = [
        [b7[0], b7[1], b7[2], b7[3]],
        [b6[0], b7[0], b7[1], b0[0]],
        [b7[0], b0[0], b7[1], b1[0]],
        [b7[0], b7[1], b0[0], b1[0]],
        [b6[0], b6[1], b7[0], b1[0]],
    ];

    for scenario in scenarios {
        for order in permutations(&scenario) {
            let mut map = U32SlotMap::with_max_entries(4).unwrap();
            let mut expected = HashMap::new();
            for (val, &key) in scenario.iter().enumerate() {
                assert_eq!(map.insert(key, val), Ok(None));
                expected.insert(key, val);
                assert_invariants(&map, &expected);
            }

            for key in order {
                let removed = map.remove(key);
                assert_eq!(removed, expected.remove(&key));
                assert_invariants(&map, &expected);
            }
            assert!(map.is_empty());
        }
    }
}

#[test]
fn backward_shift_wraparound_interleaved_insert_and_delete() {
    let mut map = U32SlotMap::with_max_entries(8).unwrap();
    assert_eq!(map.table_capacity(), 16);

    let b14 = keys_for_bucket(&map, 14, 3, 0);
    let b15 = keys_for_bucket(&map, 15, 4, 1_000);
    let b0 = keys_for_bucket(&map, 0, 3, 2_000);
    let b1 = keys_for_bucket(&map, 1, 3, 3_000);
    let b2 = keys_for_bucket(&map, 2, 2, 4_000);

    let mut expected = HashMap::new();
    // Build an 8-slot contiguous cluster spanning indices 14, 15, 0, 1, 2, 3, 4, 5.
    let initial = [
        (b14[0], 10),
        (b15[0], 20),
        (b0[0], 30),
        (b15[1], 40),
        (b1[0], 50),
        (b14[1], 60),
        (b2[0], 70),
        (b15[2], 80),
    ];
    for (k, v) in initial {
        assert_eq!(map.insert(k, v), Ok(None));
        expected.insert(k, v);
        assert_invariants(&map, &expected);
    }
    assert_eq!(map.insert(b0[1], 999), Err(SlotMapFull));
    assert_invariants(&map, &expected);

    // Delete head, middle, and tail entries while re-inserting colliding keys across wraparound.
    let ops: [(bool, u32, usize); 14] = [
        (false, b14[0], 0), // head before wrap
        (true, b15[3], 90),
        (false, b0[0], 0), // right after wrap
        (true, b0[1], 100),
        (false, b15[0], 0), // exactly at table_capacity - 1
        (true, b1[1], 110),
        (false, b15[2], 0), // tail of wrapped cluster
        (true, b14[2], 120),
        (false, b1[0], 0),
        (true, b2[1], 130),
        (false, b14[1], 0),
        (false, b2[0], 0),
        (true, b0[2], 140),
        (true, b1[2], 150),
    ];

    for (is_insert, key, val) in ops {
        if is_insert {
            let prev = expected.insert(key, val);
            assert_eq!(map.insert(key, val), Ok(prev));
        } else {
            let prev = expected.remove(&key);
            assert_eq!(map.remove(key), prev);
        }
        assert_invariants(&map, &expected);
    }
}

#[test]
fn model_check_against_hashmap() {
    let mut rng = Xorshift64(0x9E37_79B9_7F4A_7C15);
    let steps = if cfg!(miri) { 250 } else { 8_000 };

    for max_entries in [1usize, 3, 7, 16, 64] {
        let mut map = U32SlotMap::with_max_entries(max_entries).unwrap();
        let mut model: HashMap<u32, usize> = HashMap::new();
        let key_span = (max_entries as u32) * 3;
        let check_every = if max_entries <= 16 { 1 } else { 64 };

        for step in 0..steps {
            let roll = rng.next_u64() % 100;
            // Mix dense keys, sequential odd/even stream IDs, and extreme u32 edge keys.
            let key = match rng.next_u64() % 16 {
                0 => 0,
                1 => u32::MAX,
                2 => 1 + 2 * ((rng.next_u64() as u32) % key_span),
                3 => 2 + 2 * ((rng.next_u64() as u32) % key_span),
                _ => (rng.next_u64() as u32) % key_span,
            };

            if roll < 45 {
                let value = match rng.next_u64() % 8 {
                    0 => 0,
                    1 => usize::MAX,
                    _ => rng.next_u64() as usize,
                };
                if model.contains_key(&key) || model.len() < max_entries {
                    let prev = model.insert(key, value);
                    assert_eq!(map.insert(key, value), Ok(prev));
                } else {
                    assert_eq!(map.insert(key, value), Err(SlotMapFull));
                }
            } else if roll < 80 {
                let prev = model.remove(&key);
                assert_eq!(map.remove(key), prev);
            } else if roll < 97 {
                assert_eq!(map.get(key), model.get(&key).copied());
                assert_eq!(map.contains_key(key), model.contains_key(&key));
            } else {
                map.clear();
                model.clear();
            }

            if step % check_every == 0 {
                assert_invariants(&map, &model);
            }
        }
        assert_invariants(&map, &model);
    }
}

#[test]
fn sequential_odd_and_even_keys_distribute_across_all_buckets() {
    let map = U32SlotMap::with_max_entries(32).unwrap();
    let cap = map.table_capacity();
    assert_eq!(cap, 64);

    for start in [1u32, 2u32] {
        let mut hits = vec![0usize; cap];
        for i in 0..2_048u32 {
            let key = start + i * 2;
            hits[map.bucket_index(key)] += 1;
        }
        for (bucket, &count) in hits.iter().enumerate() {
            assert!(
                count > 0,
                "sequential keys starting at {start} never hit bucket {bucket}"
            );
        }
    }
}

#[test]
fn iterator_follows_slot_order_after_a_wrapped_deletion() {
    let mut map = U32SlotMap::with_max_entries(4).unwrap();
    let wrapping = keys_for_bucket(&map, 7, 2, 0);
    let home_zero = keys_for_bucket(&map, 0, 1, 0)[0];
    let home_one = keys_for_bucket(&map, 1, 1, 0)[0];

    for (key, value) in [
        (wrapping[0], 10),
        (home_zero, 20),
        (wrapping[1], 30),
        (home_one, 40),
    ] {
        assert_eq!(map.insert(key, value), Ok(None));
    }
    assert_eq!(
        map.iter().collect::<Vec<_>>(),
        [
            (home_zero, 20),
            (wrapping[1], 30),
            (home_one, 40),
            (wrapping[0], 10)
        ]
    );
    assert_eq!(map.remove(wrapping[0]), Some(10));

    let mut entries = (&map).into_iter();
    assert_eq!(entries.size_hint(), (3, Some(3)));
    assert_eq!(entries.next(), Some((home_zero, 20)));
    assert_eq!(entries.size_hint(), (2, Some(2)));
    assert_eq!(
        entries.clone().collect::<Vec<_>>(),
        [(home_one, 40), (wrapping[1], 30)]
    );
    assert_eq!(entries.next(), Some((home_one, 40)));
    assert_eq!(entries.next(), Some((wrapping[1], 30)));
    assert_eq!(entries.size_hint(), (0, Some(0)));
    assert_eq!(entries.next(), None);
    assert_eq!(entries.next(), None);
}
