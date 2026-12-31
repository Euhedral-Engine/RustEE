use super::{Frame, FrameHeader, TypedFrame};
use crate::utils::random;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

#[path = "benchmark/routing.rs"]
mod routing;

/// A frame that does nothing, for measuring the cost of scheduling itself.
#[derive(Debug, Default)]
pub struct BenchmarkFrame;

impl BenchmarkFrame {
    pub fn new(id_hash: u64, kill_switch: Option<Arc<AtomicBool>>) -> TypedFrame<Self> {
        TypedFrame::new(FrameHeader::with_kill_switch(id_hash, kill_switch), Self)
    }

    /// `count` frames sharing `id_hash` and `kill_switch`. Unless `ordered`, each frame gets its own
    /// routing hash from a random seed.
    pub fn generate(
        count: usize,
        ordered: bool,
        id_hash: u64,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> Vec<TypedFrame<Self>> {
        Self::generate_seeded(count, ordered, id_hash, random::next_u64(), kill_switch)
    }

    /// Like [`generate`](Self::generate), but frame `i` is randomized with `routing_seed + i`.
    pub fn generate_seeded(
        count: usize,
        ordered: bool,
        id_hash: u64,
        routing_seed: u64,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> Vec<TypedFrame<Self>> {
        (0..count as u64)
            .map(|i| {
                let mut frame = Self::new(id_hash, kill_switch.clone());
                if let Some(seed) = routing::seed(ordered, routing_seed, i) {
                    frame.header_mut().randomize_hash(seed);
                }
                frame
            })
            .collect()
    }
}

impl Frame for BenchmarkFrame {}

#[cfg(test)]
#[path = "../../../tests/unit/frames/benchmark.rs"]
mod tests;
