use super::*;

#[test]
fn constants_match_xxhash64_primes_and_base_seed() {
    assert_eq!(P1, 11400714785074694791);
    assert_eq!(P2, 14029467366897019727);
    assert_eq!(P3, 1609587929392839161);
    assert_eq!(P4, 9650029242287828579);
    assert_eq!(P5, 2870177450012600261);
    assert_eq!(BASE_SEED, 11400714819323198485);
}

#[test]
fn round_matches_upstream_vectors() {
    assert_eq!(round(0, 0), 0);
    assert_eq!(round(0, 1), 0x7f0e345be3649cd2);
    assert_eq!(
        round(0x0123456789abcdef, 0xfedcba9876543210),
        0x9e9fa3bea5c7bcd2
    );
    assert_eq!(round(u64::MAX, 0x8000000000000000), 0x004d93acba143579);
}

#[test]
fn round_accumulates_into_acc() {
    assert_ne!(round(1, 5), round(0, 5));
}

#[test]
fn merge_matches_upstream_vectors() {
    assert_eq!(merge(1, 2, 3, 4), 0xcbd45f8da9d14190);
    assert_eq!(merge(0, 0, 0, 0), 0x39a1c7c279a349b0);
    assert_eq!(
        merge(
            u64::MAX,
            0x8000000000000000,
            0x7fffffffffffffff,
            0x0123456789abcdef
        ),
        0xa5141b67d5933951
    );
}

#[test]
fn tail1_matches_upstream_vectors() {
    assert_eq!(tail1(0, 0), 0x85ebca77c2b2ae63);
    assert_eq!(tail1(0, 1), 0x652e3bed4e166ed1);
    assert_eq!(
        tail1(0x0123456789abcdef, 0xfedcba9876543210),
        0x1c861d5b0f222540
    );
    assert_eq!(tail1(u64::MAX, 0x8000000000000000), 0x8903e078faa5a249);
}

#[test]
fn tail2_matches_upstream_vectors_and_uses_only_low_32_bits() {
    let h = 0x0123456789abcdef;
    assert_eq!(tail2(h, 0x00000000deadbeef), 0x1937a47a5efb15cb);
    assert_eq!(tail2(h, 0xffffffffdeadbeef), 0x1937a47a5efb15cb);
    assert_eq!(tail2(h, 0xab), 0x3d52d62b2abc6f53);
    assert_eq!(tail2(h, 0x1234567812345fab), 0x2a040262f3a1cd8e);
    assert_eq!(tail2(0, u64::MAX), 0xc412dd1a87da8451);
}

#[test]
fn tail3_matches_upstream_vectors_and_uses_only_low_8_bits() {
    let h = 0x0123456789abcdef;
    assert_eq!(tail3(h, 0x00000000deadbeef), 0x7a8263d9ab8e8bc1);
    assert_eq!(tail3(h, 0xffffffffdeadbeef), 0x7a8263d9ab8e8bc1);
    assert_eq!(tail3(h, 0xab), 0xa08358087c90e9b0);
    assert_eq!(tail3(h, 0x1234567812345fab), 0xa08358087c90e9b0);
    assert_eq!(tail3(0, u64::MAX), 0x6f974583107fd1d8);
}

#[test]
fn mix_matches_upstream_vectors() {
    assert_eq!(mix(0), 0);
    assert_eq!(mix(1), 0x283a72a5b9ab93d3);
    assert_eq!(mix(u64::MAX), 0x100ab62daadd9289);
    assert_eq!(mix(i64::MAX as u64), 0x88055b16556ec944);
    assert_eq!(mix(i64::MIN as u64), 0x21bccfd08328a27e);
    assert_eq!(mix(0x123456789abcdef0), 0xf3f28b660e840ce1);
}

#[test]
fn combine_matches_upstream_vectors_and_is_order_sensitive() {
    assert_eq!(combine(1, 2), 0x653da2852392b6ee);
    assert_eq!(combine(2, 1), 0x3644b2eb76fefa1c);
    assert_eq!(combine(u64::MAX, i64::MIN as u64), 0x88055b16556ec944);
}

#[test]
fn constants_match_xxhash32_primes_and_base_seed() {
    assert_eq!(P32_2, 2_246_822_519);
    assert_eq!(P32_3, 3_266_489_917);
    assert_eq!(BASE_SEED32, 2_654_435_769);
    assert_eq!(BASE_SEED32, (BASE_SEED >> 32) as u32);
}

#[test]
fn mix32_matches_known_answer_vectors() {
    const ZERO: u32 = mix32(0);
    const ONE: u32 = mix32(1);
    assert_eq!(ZERO, 0);
    assert_eq!(ONE, 0x606d_18a8);
    assert_eq!(mix32(u32::MAX), 0x0173_fb23);
    assert_eq!(mix32(i32::MAX as u32), 0x39ad_c485);
    assert_eq!(mix32(i32::MIN as u32), 0x22cc_2014);
    assert_eq!(mix32(0x1234_5678), 0x7979_f230);
}

#[test]
fn mix32_is_invertible_over_u32() {
    // Exact modular inverses mod 2^32 of P32_2 and P32_3.
    const P32_2_INV: u32 = 0xB6C9_2F47;
    const P32_3_INV: u32 = 0xA89E_D915;

    assert_eq!(P32_2.wrapping_mul(P32_2_INV), 1);
    assert_eq!(P32_3.wrapping_mul(P32_3_INV), 1);

    let unmix32 = |hash: u32| -> u32 {
        let mut h = hash;
        h ^= h >> 16;
        h = h.wrapping_mul(P32_3_INV);
        h ^= h >> 13;
        h ^= h >> 26;
        h = h.wrapping_mul(P32_2_INV);
        h ^= h >> 15;
        h ^ (h >> 30)
    };

    for edge in [
        0,
        1,
        u32::MAX,
        u32::MAX - 1,
        i32::MAX as u32,
        i32::MIN as u32,
        0x1234_5678,
        BASE_SEED32,
        P32_2,
        P32_3,
    ] {
        assert_eq!(unmix32(mix32(edge)), edge);
        assert_eq!(mix32(unmix32(edge)), edge);
    }

    for x in 0..65_536u32 {
        assert_eq!(unmix32(mix32(x)), x);
        assert_eq!(mix32(unmix32(x)), x);
    }
}
