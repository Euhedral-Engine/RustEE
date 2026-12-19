// verus: trusted
//! xxHash64-based hashing and xxHash32 avalanche mixing used for Euhedral routing keys,
//! ordered-chain ids, vector fingerprints and 32-bit integer hash tables.
//!
//! Every hasher shares one lane layout: with seed `0` the byte hasher is plain XXH64, and the default
//! seed is [`hasher_api::BASE_SEED`]. Strings hash their UTF-16 code units, so a `&str` hashes the same
//! as its UTF-16LE bytes. For 32-bit integer keys, [`hasher_api::mix32`] and
//! [`hasher_api::mix32_with_zero_check`] expose the standalone XXH32 avalanche mixer with
//! [`hasher_api::BASE_SEED32`] as the non-zero fallback.

pub mod byte_hasher;
pub mod hasher_api;
pub mod primitives;
pub mod string_hasher;

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
