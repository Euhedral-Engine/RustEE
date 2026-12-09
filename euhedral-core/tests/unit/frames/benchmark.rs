use super::*;
use euhedral_hashing::hasher_api::{self, mix};
use std::sync::atomic::Ordering;

#[test]
fn unordered_frames_use_the_supplied_seed() {
    let frames = BenchmarkFrame::generate_seeded(4, false, 0x1234, 0xabc, None);
    assert_eq!(frames.len(), 4);
    for (i, frame) in frames.iter().enumerate() {
        assert_eq!(frame.header().id_hash(), 0x1234);
        assert_eq!(
            frame.header().routing_hash(),
            0x1234 ^ mix(0xabc + i as u64)
        );
    }
}

#[test]
fn ordered_frames_keep_their_id_hash() {
    for frame in BenchmarkFrame::generate_seeded(3, true, 0x5555, 0xabc, None) {
        assert_eq!(frame.header().id_hash(), 0x5555);
        assert_eq!(frame.header().routing_hash(), 0x5555);
    }
}

#[test]
fn every_unordered_frame_is_unordered_even_from_seed_zero() {
    let frames = BenchmarkFrame::generate_seeded(3, false, 7, 0, None);
    assert!(frames.iter().all(|frame| !frame.header().is_ordered()));
}

#[test]
fn the_seed_wraps_instead_of_overflowing() {
    let frames = BenchmarkFrame::generate_seeded(2, false, 7, u64::MAX, None);
    assert_eq!(frames[0].header().routing_hash(), 7 ^ mix(u64::MAX));
    assert_eq!(
        frames[1].header().routing_hash(),
        7 ^ hasher_api::mix_with_zero_check(0)
    );
}

#[test]
fn random_seeds_spread_unordered_frames() {
    let frames = BenchmarkFrame::generate(8, false, 7, None);
    let mut hashes: Vec<u64> = frames.iter().map(|f| f.header().routing_hash()).collect();
    hashes.sort_unstable();
    hashes.dedup();
    assert_eq!(hashes.len(), 8);
    assert!(frames.iter().all(|frame| !frame.header().is_ordered()));
}

#[test]
fn frames_share_the_kill_switch() {
    let kill_switch = Arc::new(AtomicBool::new(false));
    let mut frames = BenchmarkFrame::generate_seeded(2, false, 7, 9, Some(kill_switch.clone()));
    assert_eq!(frames[0].header().routing_hash(), 7 ^ mix(9));
    assert!(frames.iter().all(|frame| frame.is_alive()));
    frames[0].kill();
    assert!(kill_switch.load(Ordering::Acquire));
    assert!(frames.iter().all(|frame| !frame.is_alive()));
}

#[test]
fn zero_frames_is_empty() {
    assert!(BenchmarkFrame::generate(0, false, 7, None).is_empty());
}
