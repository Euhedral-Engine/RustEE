// verus: trusted
//! xxHash64 (`XXH64`) hasher building blocks (`AbstractHasher` upstream) and the standalone
//! xxHash32 (`XXH32`) avalanche mixer.
//!
//! All arithmetic wraps, matching Java `long` / `int` overflow semantics, and hashes are unsigned
//! so `>>>` becomes a plain `>>`.

/// Default 64-bit golden-ratio seed (`0x9e37_79b9_7f4a_7c15`), also returned by
/// [`crate::hasher_api::mix_with_zero_check`] when [`crate::hasher_api::mix`] produces `0`.
pub const BASE_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

/// 32-bit golden ratio constant (`0x9E37_79B9`, the top 32 bits of [`BASE_SEED`]).
///
/// Returned by [`crate::hasher_api::mix32_with_zero_check`] when [`crate::hasher_api::mix32`]
/// produces `0`.
pub const BASE_SEED32: u32 = 0x9E37_79B9;

/// xxHash64 prime 1 (`PRIME64_1`).
pub const P1: u64 = 0x9E37_79B1_85EB_CA87;
/// xxHash64 prime 2 (`PRIME64_2`).
pub const P2: u64 = 0xC2B2_AE3D_27D4_EB4F;
/// xxHash64 prime 3 (`PRIME64_3`).
pub const P3: u64 = 0x1656_67B1_9E37_79F9;
/// xxHash64 prime 4 (`PRIME64_4`).
pub const P4: u64 = 0x85EB_CA77_C2B2_AE63;
/// xxHash64 prime 5 (`PRIME64_5`).
pub const P5: u64 = 0x27D4_EB2F_1656_67C5;

/// xxHash32 avalanche prime 2 (`PRIME32_2`).
pub const P32_2: u32 = 0x85EB_CA77;
/// xxHash32 avalanche prime 3 (`PRIME32_3`).
pub const P32_3: u32 = 0xC2B2_AE3D;

/// Merges four 64-bit stripe accumulators into a single 64-bit state.
#[inline]
pub fn merge(v1: u64, v2: u64, v3: u64, v4: u64) -> u64 {
    let mut h64 = v1
        .rotate_left(1)
        .wrapping_add(v2.rotate_left(7))
        .wrapping_add(v3.rotate_left(12))
        .wrapping_add(v4.rotate_left(18));
    h64 = merge_round(h64, v1);
    h64 = merge_round(h64, v2);
    h64 = merge_round(h64, v3);
    merge_round(h64, v4)
}

#[inline]
fn merge_round(acc: u64, val: u64) -> u64 {
    (acc ^ round(0, val)).wrapping_mul(P1).wrapping_add(P4)
}

/// Incorporates one 64-bit input lane into a stripe accumulator.
#[inline]
pub fn round(acc: u64, input: u64) -> u64 {
    acc.wrapping_add(input.wrapping_mul(P2))
        .rotate_left(31)
        .wrapping_mul(P1)
}

/// Absorbs one remaining 8-byte word into the 64-bit state.
#[inline]
pub fn tail1(h64: u64, val: u64) -> u64 {
    (h64 ^ round(0, val))
        .rotate_left(27)
        .wrapping_mul(P1)
        .wrapping_add(P4)
}

/// Absorbs one remaining 4-byte word (low 32 bits of `val`) into the 64-bit state.
#[inline]
pub fn tail2(h64: u64, val: u64) -> u64 {
    (h64 ^ (val & 0xFFFF_FFFF).wrapping_mul(P1))
        .rotate_left(23)
        .wrapping_mul(P2)
        .wrapping_add(P3)
}

/// Absorbs one remaining byte (low 8 bits of `val`) into the 64-bit state.
#[inline]
pub fn tail3(h64: u64, val: u64) -> u64 {
    (h64 ^ (val & 0xFF).wrapping_mul(P5))
        .rotate_left(11)
        .wrapping_mul(P1)
}

/// Runs the xxHash64 final avalanche mixer on `hash`.
#[inline]
pub fn mix(hash: u64) -> u64 {
    let mut h = hash;
    h ^= h >> 33;
    h = h.wrapping_mul(P2);
    h ^= h >> 29;
    h = h.wrapping_mul(P3);
    h ^ (h >> 32)
}

/// Runs the xxHash32 final avalanche mixer on `hash`.
#[inline]
pub const fn mix32(hash: u32) -> u32 {
    let mut h = hash;
    h ^= h >> 15;
    h = h.wrapping_mul(P32_2);
    h ^= h >> 13;
    h = h.wrapping_mul(P32_3);
    h ^ (h >> 16)
}

/// Combines two 64-bit hashes into one in order (`combine(a, b) != combine(b, a)` when `a != b`).
#[inline]
pub fn combine(h1: u64, h2: u64) -> u64 {
    mix(h1 ^ h2.wrapping_mul(P1))
}

#[cfg(test)]
#[path = "../tests/unit/primitives.rs"]
mod tests;
