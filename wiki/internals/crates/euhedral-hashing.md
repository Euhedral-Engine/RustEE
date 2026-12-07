# `euhedral-hashing` (Layer 0)

[`euhedral-hashing`](../../../euhedral-hashing/src/lib.rs) sits at Layer 0 with zero workspace and zero third-party dependencies. It implements platform-independent 64-bit `XXH64` hashing and 32-bit `XXH32` avalanche mixing with bit-for-bit output parity against the upstream Java `AbstractHasher`, `ByteHasher`, `StringHasher`, and `HasherApi` classes. Every hash in the crate is a pure function of its input and seed across little-endian and big-endian targets, using wrapping unsigned `u64` / `u32` arithmetic (`>>` matching Java's logical `>>>`).

## Module Layout

| Module | File | Responsibility |
|---|---|---|
| `primitives` | [`src/primitives.rs`](../../../euhedral-hashing/src/primitives.rs) | `BASE_SEED`, `BASE_SEED32`, `XXH64` primes (`P1..P5`), `XXH32` primes (`P32_2`, `P32_3`), 4-lane stripe `merge`/`round`, tail mixers (`tail1`, `tail2`, `tail3`), and final avalanche steps. |
| `byte_hasher` | [`src/byte_hasher.rs`](../../../euhedral-hashing/src/byte_hasher.rs) | Little-endian `XXH64` over `&[u8]`. With `seed == 0`, produces standard `XXH64`. |
| `string_hasher` | [`src/string_hasher.rs`](../../../euhedral-hashing/src/string_hasher.rs) | `XXH64` over UTF-16 code units (`&str` via `.encode_utf16()`, plus raw `&[u16]` entry points supporting lone surrogates). |
| `hasher_api` | [`src/hasher_api.rs`](../../../euhedral-hashing/src/hasher_api.rs) | Public entry points (`hash_bytes*`, `hash_str*`, `hash_utf16*`, `hash_f64s*`), `_pair` key chaining, `mix`, `mix_with_zero_check`, `combine`, `mix32`, and `mix32_with_zero_check`. |

## Implementation Contracts & Invariants

### 1. Shared `XXH64` Lane Layout & Java UTF-16 / `f64` Parity

- **Default seeds:** `BASE_SEED` is `0x9e37_79b9_7f4a_7c15`. `BASE_SEED32` is `0x9E37_79B9` (the upper 32 bits of `BASE_SEED`).
- **UTF-16 string hashing:** Because Java `String` stores UTF-16 code units, `hash_str(s)` hashes the UTF-16LE representation of `s` without allocating an intermediate byte buffer: `hash_str(s) == hash_bytes(&utf16le_bytes(s))`. Never change `string_hasher` to hash UTF-8 bytes directly, as doing so breaks cross-language routing-key parity with upstream Java services and test vectors ([`tests/hasher_api_vector.rs`](../../../euhedral-hashing/tests/hasher_api_vector.rs)). The `utf16` entry points accept arbitrary `&[u16]` slices, including unpaired surrogates.
- **Zero-copy `f64` slice hashing (`hash_f64s`):** Reads raw IEEE-754 `u64` bit patterns (`f64::to_bits()`) directly into the `XXH64` stripe/tail state without allocating, producing the exact same hash as `hash_bytes` over the little-endian bytes of those floats. Note that `+0.0` (`0x0000_0000_0000_0000`) and `-0.0` (`0x8000_0000_0000_0000`), as well as distinct NaN payloads, hash distinctly because raw IEEE-754 bits are fed into the lanes.

### 2. Multi-Part Key Chaining (`_pair` and `combine`)

- **Chained `_pair` functions:** `hash_bytes_pair(a, b)` and `hash_str_pair(a, b)` compute the first part's hash under `BASE_SEED` and pass that hash as the seed for the second part:
  ```text
  hash_str_pair(a, b) == hash_str_with_seed(b, hash_str(a))
  ```
- **Order-sensitive `combine(h1, h2)`:** Mixes two existing `u64` hashes where order matters (`combine(1, 2) != combine(2, 1)`).

### 3. Avalanche Mixers and Non-Zero Guarantees

| Function | Signature | Zero Behavior | Runtime Role |
|---|---|---|---|
| `mix` | `const fn(u64) -> u64` | `mix(0) == 0` (`XXH64` finalizer bijection) | General 64-bit integer key mixing. |
| `mix_with_zero_check` | `const fn(u64) -> u64` | Maps output `0` -> `BASE_SEED` (**never returns `0`**) | Used by `FrameHeader::randomize_hash(seed)` (`id_hash ^ mix_with_zero_check(seed)`), ensuring `routing_hash != id_hash` for **every** `u64` seed (so randomized frames are guaranteed unordered), and by `Station` / key-frame seed generators where `0` means unset. |
| `mix32` | `const fn(u32) -> u32` | `mix32(0) == 0` (exact bijection over all `2^32` `u32` values) | Disperses 32-bit integer IDs (e.g., HTTP/2 stream IDs in `U32SlotMap`) across power-of-two open-addressing tables with zero clustering on sequential odd/even IDs. |
| `mix32_with_zero_check` | `const fn(u32) -> u32` | Maps `0` input/output -> `BASE_SEED32` (**never returns `0`**) | 32-bit sentinel-reserved slots where `0` denotes empty/unset. |

## Test Harnesses Hosted in `euhedral-hashing`

- **[`tests/hasher_api.rs`](../../../euhedral-hashing/tests/hasher_api.rs) & [`tests/hasher_api_vector.rs`](../../../euhedral-hashing/tests/hasher_api_vector.rs):** Exhaustively test stripe (`32 B`), word (`8 B`), half-word (`4 B`), `u16` (`2 B`), and single-byte tail boundaries against upstream Java reference outputs.
- **[`tests/toolchain_pin.rs`](../../../euhedral-hashing/tests/toolchain_pin.rs) & [`tests/layering.rs`](../../../euhedral-hashing/tests/layering.rs):** Live in `euhedral-hashing` (excluded from Cargo package publishing via `exclude = ["tests/toolchain_pin.rs", "tests/layering.rs"]`) because Layer 0 has zero dependencies and the root `Cargo.toml` is a virtual workspace; `toolchain_pin.rs` verifies that `mise.toml`, `rust-toolchain.toml`, and both `MODULE.bazel` Rust version pins match, and `layering.rs` includes root [`tests/layering.rs`](../../../tests/layering.rs) to enforce workspace crate layering across all manifests.
