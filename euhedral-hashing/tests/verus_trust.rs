#![allow(
    clippy::disallowed_methods,
    reason = "the test reads the workspace's sources"
)]

#[path = "../../tests/verus_trust/scan.rs"]
mod verus_trust;
