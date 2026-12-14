use euhedral_hashing::hasher_api::{self, hash_bytes_with_seed};
use euhedral_hashing::primitives::{
    BASE_SEED, BASE_SEED32, P1, P2, P3, P4, P5, P32_2, P32_3, combine, merge, mix, mix32, round,
    tail1, tail2, tail3,
};

#[test]
fn xxhash_constants_match_specification() {
    const {
        assert!(BASE_SEED == 0x9e37_79b9_7f4a_7c15);
        assert!(BASE_SEED32 == 0x9E37_79B9);
        assert!(P1 == 0x9E37_79B1_85EB_CA87);
        assert!(P2 == 0xC2B2_AE3D_27D4_EB4F);
        assert!(P3 == 0x1656_67B1_9E37_79F9);
        assert!(P4 == 0x85EB_CA77_C2B2_AE63);
        assert!(P5 == 0x27D4_EB2F_1656_67C5);
        assert!(P32_2 == 0x85EB_CA77);
        assert!(P32_3 == 0xC2B2_AE3D);
    }
}

#[test]
fn primitives_compose_into_exact_xxh64_over_stripe_and_all_tails() {
    // 45 bytes = 32-byte stripe + 8-byte tail1 + 4-byte tail2 + 1-byte tail3.
    let input: Vec<u8> = (0u8..45)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect();
    let seed = BASE_SEED;

    let read_u64 = |offset: usize| -> u64 {
        u64::from_le_bytes(input[offset..offset + 8].try_into().unwrap())
    };
    let read_u32 = |offset: usize| -> u64 {
        u32::from_le_bytes(input[offset..offset + 4].try_into().unwrap()) as u64
    };

    let v1 = round(seed.wrapping_add(P1).wrapping_add(P2), read_u64(0));
    let v2 = round(seed.wrapping_add(P2), read_u64(8));
    let v3 = round(seed, read_u64(16));
    let v4 = round(seed.wrapping_sub(P1), read_u64(24));

    let mut h64 = merge(v1, v2, v3, v4).wrapping_add(input.len() as u64);
    h64 = tail1(h64, read_u64(32));
    h64 = tail2(h64, read_u32(40));
    h64 = tail3(h64, input[44] as u64);
    let manual = mix(h64);

    assert_eq!(manual, hash_bytes_with_seed(&input, seed));
}

#[test]
fn mix_mix32_and_combine_match_hasher_api() {
    assert_eq!(mix(0), 0);
    assert_eq!(mix(42), hasher_api::mix(42));
    assert_eq!(mix32(0), 0);
    assert_eq!(mix32(42), hasher_api::mix32(42));
    assert_eq!(combine(11, 29), hasher_api::combine(11, 29));
    assert_ne!(combine(11, 29), combine(29, 11));
}
