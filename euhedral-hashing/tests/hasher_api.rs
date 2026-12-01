use euhedral_hashing::hasher_api::{
    BASE_SEED, BASE_SEED32, combine, hash_bytes, hash_bytes_pair, hash_bytes_with_seed, hash_str,
    hash_str_pair, hash_str_with_seed, mix, mix_with_zero_check, mix32, mix32_with_zero_check,
};

fn utf16le_bytes(s: &str) -> Vec<u8> {
    s.encode_utf16().flat_map(u16::to_le_bytes).collect()
}

fn pattern(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i * 31 + 7) as u8).collect()
}

#[test]
fn same_input_produces_same_hash() {
    let input = "shard-routing-key-123";
    assert_eq!(hash_str(input), hash_str(input));
}

#[test]
fn nearby_inputs_produce_different_hashes() {
    assert_ne!(hash_str("user_1000"), hash_str("user_1001"));
}

#[test]
fn string_and_utf16le_byte_hashes_are_equal() {
    let input = "test-vector";
    let bytes = utf16le_bytes(input);

    assert_ne!(hash_str(input), 0);
    assert_ne!(hash_bytes(&bytes), 0);
    assert_eq!(hash_str(input), hash_bytes(&bytes));
}

#[test]
fn different_seeds_produce_different_hashes() {
    let input = "same-data";
    assert_ne!(
        hash_str_with_seed(input, 0x12345),
        hash_str_with_seed(input, 0x67890),
        "Different seeds must produce different hashes"
    );
}

#[test]
fn multi_part_hashing_is_chainable() {
    let (part1, part2) = ("namespace", "entityId");

    let manual = hash_str_with_seed(part2, hash_str(part1));
    let helper = hash_str_pair(part1, part2);

    assert_eq!(manual, helper);
    assert_eq!(helper, 0x41d2a58fd17ec22a);
}

#[test]
fn byte_pair_hashing_is_chainable_and_ordered() {
    let (x, y) = (pattern(13), pattern(40));

    assert_eq!(
        hash_bytes_pair(&x, &y),
        hash_bytes_with_seed(&y, hash_bytes(&x))
    );
    assert_ne!(hash_bytes_pair(&x, &y), hash_bytes_pair(&y, &x));
}

#[test]
fn byte_hashing_matches_upstream_at_every_tail_boundary() {
    // Upstream asserts ByteHasher == BufferHasher at these lengths; both produced these values.
    let expected: &[(usize, u64)] = &[
        (0, 0xc4349fc93c010000),
        (1, 0x585882422a6165e7),
        (3, 0x5acb303e78133c22),
        (4, 0x7d51d5e2461732b3),
        (7, 0x2ce9adec2b2c8104),
        (8, 0x758848f033fa76a2),
        (15, 0xa18d5c90d722cee3),
        (16, 0xe3594f9058b426e7),
        (31, 0x8137041f5af88413),
        (32, 0x184ebcf3745cd46c),
        (33, 0x52fac3c981f3cc2e),
        (63, 0x64ef99a2e94cc7bd),
        (64, 0xf7f22435fe1ab128),
        (65, 0x7a0b76a812617c73),
    ];
    for &(len, hash) in expected {
        assert_eq!(hash_bytes(&pattern(len)), hash, "length {len}");
    }
}

#[test]
fn default_seed_is_the_golden_ratio_constant() {
    assert_eq!(BASE_SEED, 0x9e3779b97f4a7c15);
    assert_eq!(hash_bytes(b"abc"), hash_bytes_with_seed(b"abc", BASE_SEED));
}

#[test]
fn mix_with_zero_check_never_returns_zero() {
    assert_ne!(mix_with_zero_check(0), 0);
    assert_ne!(mix_with_zero_check(i64::MAX as u64), 0);
}

#[test]
fn mix_with_zero_check_replaces_a_zero_mix_with_the_base_seed() {
    // mix is a bijection with mix(0) == 0, so zero is the only input that needs the fallback.
    assert_eq!(mix(0), 0);
    assert_eq!(mix_with_zero_check(0), BASE_SEED);
}

#[test]
fn mix_with_zero_check_equals_mix_for_nonzero_results() {
    for input in [
        1,
        u64::MAX,
        i64::MAX as u64,
        i64::MIN as u64,
        0x123456789abcdef0,
    ] {
        assert_eq!(mix_with_zero_check(input), mix(input));
    }
}

#[test]
fn mix_and_combine_match_upstream_through_the_public_api() {
    assert_eq!(mix(1), 0x283a72a5b9ab93d3);
    assert_eq!(mix(0x123456789abcdef0), 0xf3f28b660e840ce1);
    assert_eq!(combine(1, 2), 0x653da2852392b6ee);
    assert_eq!(combine(2, 1), 0x3644b2eb76fefa1c);
}

#[test]
fn base_seed32_is_the_nonzero_32bit_golden_ratio_constant() {
    assert_eq!(BASE_SEED32, 0x9E37_79B9);
    assert_ne!(BASE_SEED32, 0);
}

#[test]
fn mix32_matches_known_answer_vectors_through_the_public_api() {
    const ZERO: u32 = mix32(0);
    const ONE: u32 = mix32(1);
    assert_eq!(ZERO, 0);
    assert_eq!(ONE, 0x606d_18a8);
    assert_eq!(mix32(u32::MAX), 0x0173_fb23);
    assert_eq!(mix32(0x1234_5678), 0x7979_f230);
}

#[test]
fn mix32_with_zero_check_replaces_zero_and_matches_mix32_for_nonzero() {
    const ZERO_CHECKED: u32 = mix32_with_zero_check(0);
    assert_eq!(mix32(0), 0);
    assert_eq!(ZERO_CHECKED, BASE_SEED32);
    assert_ne!(ZERO_CHECKED, 0);

    for input in [
        1,
        u32::MAX,
        i32::MAX as u32,
        i32::MIN as u32,
        0x1234_5678,
        BASE_SEED32,
    ] {
        let mixed = mix32_with_zero_check(input);
        assert_ne!(mixed, 0);
        assert_eq!(mixed, mix32(input));
    }
}

#[test]
fn mix32_disperses_sequential_and_odd_keys_across_power_of_two_buckets() {
    const BUCKETS: usize = 256;
    const MASK: usize = BUCKETS - 1;

    let mut seq_counts = [0usize; BUCKETS];
    for key in 0..1024u32 {
        seq_counts[(mix32(key) as usize) & MASK] += 1;
    }
    let seq_occupied = seq_counts.iter().filter(|&&c| c > 0).count();
    let seq_max = *seq_counts.iter().max().expect("non-empty buckets");
    assert!(
        seq_occupied >= 240,
        "sequential keys should hit nearly all 256 buckets, hit {seq_occupied}"
    );
    assert!(
        seq_max <= 16,
        "sequential keys should not pile up in one bucket, max {seq_max}"
    );

    let mut odd_counts = [0usize; BUCKETS];
    for i in 0..1024u32 {
        let key = i * 2 + 1;
        odd_counts[(mix32(key) as usize) & MASK] += 1;
    }
    let odd_occupied = odd_counts.iter().filter(|&&c| c > 0).count();
    let odd_even_buckets = odd_counts
        .iter()
        .enumerate()
        .filter(|&(idx, &c)| idx % 2 == 0 && c > 0)
        .count();
    let odd_max = *odd_counts.iter().max().expect("non-empty buckets");
    assert!(
        odd_occupied >= 240,
        "odd keys should hit nearly all 256 buckets, hit {odd_occupied}"
    );
    assert!(
        odd_even_buckets >= 115,
        "odd keys must disperse into even buckets as well, hit {odd_even_buckets}"
    );
    assert!(
        odd_max <= 16,
        "odd keys should not pile up in one bucket, max {odd_max}"
    );
}
