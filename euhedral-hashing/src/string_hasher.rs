// verus: trusted
//! xxHash64 over the UTF-16 code units of a string (`StringHasher` upstream).
//!
//! Java strings are sequences of UTF-16 code units, so hashing a `&str` encodes it to UTF-16 first.
//! That keeps hashes identical to the upstream hasher and to the byte hasher run over UTF-16LE bytes.
//! Lone surrogates, which a `&str` cannot hold, are reachable through the `utf16` functions.

use crate::primitives::{BASE_SEED, P1, P2, P5, merge, mix, round, tail1, tail2, tail3};

/// Hashes `s` over its UTF-16 code units with [`BASE_SEED`], matching
/// [`crate::byte_hasher::get_hash`] over the UTF-16LE bytes of `s`.
pub fn get_hash(s: &str) -> u64 {
    get_hash_with_seed(s, BASE_SEED)
}

/// Hashes `s` over its UTF-16 code units with `seed`, matching
/// [`crate::byte_hasher::get_hash_with_seed`] over the UTF-16LE bytes of `s`.
pub fn get_hash_with_seed(s: &str, seed: u64) -> u64 {
    let units: Vec<u16> = s.encode_utf16().collect();
    get_hash_utf16_with_seed(&units, seed)
}

/// Hashes `s2` seeded with the hash of `s1`, so multi-part keys chain.
pub fn get_hash_pair(s1: &str, s2: &str) -> u64 {
    get_hash_with_seed(s2, get_hash(s1))
}

/// Hashes raw UTF-16 code units (including lone surrogates) with [`BASE_SEED`].
pub fn get_hash_utf16(units: &[u16]) -> u64 {
    get_hash_utf16_with_seed(units, BASE_SEED)
}

/// Hashes raw UTF-16 code units (including lone surrogates) with `seed` using little-endian lane
/// packing.
pub fn get_hash_utf16_with_seed(units: &[u16], seed: u64) -> u64 {
    let char_len = units.len();
    let byte_len = char_len * 2;
    let mut h64;
    let mut i = 0;

    if byte_len >= 32 {
        let mut v1 = seed.wrapping_add(P1).wrapping_add(P2);
        let mut v2 = seed.wrapping_add(P2);
        let mut v3 = seed;
        let mut v4 = seed.wrapping_sub(P1);

        let limit = char_len - 16;
        while i <= limit {
            v1 = round(v1, read_u64(units, i));
            v2 = round(v2, read_u64(units, i + 4));
            v3 = round(v3, read_u64(units, i + 8));
            v4 = round(v4, read_u64(units, i + 12));
            i += 16;
        }

        h64 = merge(v1, v2, v3, v4);
    } else {
        h64 = seed.wrapping_add(P5);
    }

    h64 = h64.wrapping_add(byte_len as u64);

    while i + 4 <= char_len {
        h64 = tail1(h64, read_u64(units, i));
        i += 4;
    }
    if i + 2 <= char_len {
        h64 = tail2(h64, read_u32(units, i));
        i += 2;
    }
    if i < char_len {
        let c = u64::from(units[i]);
        h64 = tail3(h64, c);
        h64 = tail3(h64, c >> 8);
    }

    mix(h64)
}

/// Four code units packed little-endian, the same lane layout as eight UTF-16LE bytes.
fn read_u64(units: &[u16], i: usize) -> u64 {
    u64::from(units[i])
        | (u64::from(units[i + 1]) << 16)
        | (u64::from(units[i + 2]) << 32)
        | (u64::from(units[i + 3]) << 48)
}

fn read_u32(units: &[u16], i: usize) -> u64 {
    u64::from(units[i]) | (u64::from(units[i + 1]) << 16)
}

#[cfg(test)]
#[path = "../tests/unit/string_hasher.rs"]
mod tests;
