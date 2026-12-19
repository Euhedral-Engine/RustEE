// verus: trusted
//! xxHash64 over a byte slice (`ByteHasher` upstream).
//!
//! Words are read little-endian. This is plain XXH64 when the seed is `0`.

use crate::primitives::{BASE_SEED, P1, P2, P5, merge, mix, round, tail1, tail2, tail3};

/// Hashes `data` with [`BASE_SEED`], reading words in little-endian order.
pub fn get_hash(data: &[u8]) -> u64 {
    get_hash_with_seed(data, BASE_SEED)
}

/// Hashes `data` with `seed` using 64-bit xxHash (`XXH64`), reading words little-endian (`seed == 0`
/// yields standard `XXH64`).
pub fn get_hash_with_seed(data: &[u8], seed: u64) -> u64 {
    let len = data.len();
    let mut h64;
    let mut i = 0;

    if len >= 32 {
        let mut v1 = seed.wrapping_add(P1).wrapping_add(P2);
        let mut v2 = seed.wrapping_add(P2);
        let mut v3 = seed;
        let mut v4 = seed.wrapping_sub(P1);

        let limit = len - 32;
        while i <= limit {
            v1 = round(v1, read_u64(data, i));
            v2 = round(v2, read_u64(data, i + 8));
            v3 = round(v3, read_u64(data, i + 16));
            v4 = round(v4, read_u64(data, i + 24));
            i += 32;
        }

        h64 = merge(v1, v2, v3, v4);
    } else {
        h64 = seed.wrapping_add(P5);
    }

    h64 = h64.wrapping_add(len as u64);

    while i + 8 <= len {
        h64 = tail1(h64, read_u64(data, i));
        i += 8;
    }
    if i + 4 <= len {
        h64 = tail2(h64, u64::from(read_u32(data, i)));
        i += 4;
    }
    while i < len {
        h64 = tail3(h64, u64::from(data[i]));
        i += 1;
    }

    mix(h64)
}

/// Hashes `data2` seeded with the hash of `data1`, so multi-part keys chain.
pub fn get_hash_pair(data1: &[u8], data2: &[u8]) -> u64 {
    get_hash_with_seed(data2, get_hash(data1))
}

fn read_u64(data: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(data[i..i + 8].try_into().expect("slice is 8 bytes"))
}

fn read_u32(data: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(data[i..i + 4].try_into().expect("slice is 4 bytes"))
}

#[cfg(test)]
#[path = "../tests/unit/byte_hasher.rs"]
mod tests;
