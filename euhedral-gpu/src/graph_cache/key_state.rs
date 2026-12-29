//! Bounded per-key sighting, capture-failure, and unrecordable tracking for `SharedGraphCache`.

use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::hash::Hash;

use super::{DEFAULT_FAILED_AGE_OUT_USES, MAX_FAILED_RECORDINGS};

/// Per-key sighting and capture-failure metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KeyState {
    Seen(u64),
    Failed { count: u8, at: u64 },
    Unrecordable { at: u64 },
}

/// Result of [`KeyStates::see`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeeOutcome {
    /// Whether the key had already been seen before this call.
    pub seen: bool,
    /// Whether the key is currently marked unrecordable.
    pub unrecordable: bool,
    /// Number of unrecordable entries that aged out during this call.
    pub aged_out: u64,
}

/// Result of [`KeyStates::record_failure`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FailedOutcome {
    /// Consecutive failure count after this failure (capped at [`MAX_FAILED_RECORDINGS`]).
    pub count: u64,
    /// Whether this failure transitioned the key into the unrecordable state.
    pub newly_unrecordable: bool,
    /// Number of unrecordable entries that aged out during this call.
    pub aged_out: u64,
}

/// Result of [`KeyStates::mark_unrecordable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MarkOutcome {
    /// Whether this call newly marked the key unrecordable.
    pub newly_unrecordable: bool,
    /// Number of unrecordable entries that aged out during this call.
    pub aged_out: u64,
}

/// Bounded plain tracking of first sightings, consecutive capture failures, and unrecordable marks.
///
/// Plain single-owner structure (`&mut self`, not thread safe). Plain sightings are evicted in FIFO
/// order and never displace failed or unrecordable entries. Failed and unrecordable entries age out
/// after `age_out_uses` cache uses.
pub struct KeyStates<K> {
    states: HashMap<K, KeyState>,
    seen_order: VecDeque<(K, u64)>,
    next_seen_seq: u64,
    seen_count: usize,
    failed_count: usize,
    seen_limit: usize,
    failed_limit: usize,
    age_out_uses: u64,
}

impl<K> fmt::Debug for KeyStates<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyStates")
            .field("seen", &self.seen_count)
            .field("failed", &self.failed_count)
            .field("age_out_uses", &self.age_out_uses)
            .finish_non_exhaustive()
    }
}

impl<K> Default for KeyStates<K> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<K> KeyStates<K> {
    /// Creates an empty tracker with zero sighting/failure budgets (for single-owner caches that do
    /// not track sightings or capture failures).
    pub fn empty() -> Self {
        Self {
            states: HashMap::new(),
            seen_order: VecDeque::new(),
            next_seen_seq: 0,
            seen_count: 0,
            failed_count: 0,
            seen_limit: 0,
            failed_limit: 0,
            age_out_uses: DEFAULT_FAILED_AGE_OUT_USES,
        }
    }

    /// Cache uses after which failed-recording and unrecordable entries age out.
    pub fn age_out_uses(&self) -> u64 {
        self.age_out_uses
    }
}

impl<K: Copy + Eq + Hash> KeyStates<K> {
    /// Creates a bounded tracker sized for `capacity` cached instances, aging out failed and
    /// unrecordable marks after `age_out_uses` cache uses (clamped to at least 1).
    pub fn new(capacity: usize, age_out_uses: u64) -> Self {
        Self::try_new(capacity, age_out_uses).expect("graph key storage must fit")
    }

    pub(super) fn try_new(
        capacity: usize,
        age_out_uses: u64,
    ) -> Result<Self, std::collections::TryReserveError> {
        let age_out_uses = age_out_uses.max(1);
        let limit = capacity.saturating_mul(4).max(8);
        let mut states = HashMap::new();
        let mut seen_order = VecDeque::new();
        states.try_reserve(limit)?;
        seen_order.try_reserve_exact(limit)?;
        Ok(Self {
            states,
            seen_order,
            next_seen_seq: 0,
            seen_count: 0,
            failed_count: 0,
            seen_limit: limit,
            failed_limit: limit,
            age_out_uses,
        })
    }

    fn is_expired(&self, at: u64, now: u64) -> bool {
        now.saturating_sub(at) >= self.age_out_uses
    }

    fn insert_seen(&mut self, key: K) {
        if self.seen_limit == 0 {
            return;
        }
        debug_assert!(
            !matches!(self.states.get(&key), Some(KeyState::Seen(_))),
            "insert_seen called for a key already in Seen state"
        );
        while self.seen_count >= self.seen_limit {
            let Some((oldest, seq)) = self.seen_order.pop_front() else {
                break;
            };
            if matches!(self.states.get(&oldest), Some(KeyState::Seen(g)) if *g == seq) {
                self.states.remove(&oldest);
                self.seen_count -= 1;
            }
        }
        // Compact stale entries left behind by state transitions so the queue stays bounded.
        if self.seen_order.len() >= self.seen_limit.saturating_mul(2) {
            self.seen_order.retain(
                |(k, seq)| matches!(self.states.get(k), Some(KeyState::Seen(g)) if g == seq),
            );
        }
        let seq = self.next_seen_seq;
        self.next_seen_seq = self.next_seen_seq.wrapping_add(1);
        self.states.insert(key, KeyState::Seen(seq));
        self.seen_order.push_back((key, seq));
        self.seen_count += 1;
    }

    fn sweep_expired(&mut self, now: u64) -> u64 {
        let mut aged_out = 0u64;
        let mut removed = 0usize;
        let age_out_uses = self.age_out_uses;
        self.states.retain(|_, state| match *state {
            KeyState::Seen(_) => true,
            KeyState::Failed { at, .. } if now.saturating_sub(at) >= age_out_uses => {
                removed += 1;
                false
            }
            KeyState::Unrecordable { at } if now.saturating_sub(at) >= age_out_uses => {
                removed += 1;
                aged_out += 1;
                false
            }
            KeyState::Failed { .. } | KeyState::Unrecordable { .. } => true,
        });
        self.failed_count -= removed;
        aged_out
    }

    /// Records a miss on `key` at logical use count `now`, reporting whether it was seen before,
    /// whether it is currently unrecordable, and how many unrecordable entries aged out.
    pub fn see(&mut self, key: K, now: u64) -> SeeOutcome {
        match self.states.get(&key).copied() {
            None => {
                self.insert_seen(key);
                SeeOutcome {
                    seen: false,
                    unrecordable: false,
                    aged_out: 0,
                }
            }
            Some(KeyState::Seen(_)) => SeeOutcome {
                seen: true,
                unrecordable: false,
                aged_out: 0,
            },
            Some(KeyState::Failed { at, .. }) => {
                if self.is_expired(at, now) {
                    self.states.remove(&key);
                    self.failed_count -= 1;
                    self.insert_seen(key);
                }
                SeeOutcome {
                    seen: true,
                    unrecordable: false,
                    aged_out: 0,
                }
            }
            Some(KeyState::Unrecordable { at }) => {
                if self.is_expired(at, now) {
                    self.states.remove(&key);
                    self.failed_count -= 1;
                    self.insert_seen(key);
                    SeeOutcome {
                        seen: true,
                        unrecordable: false,
                        aged_out: 1,
                    }
                } else {
                    SeeOutcome {
                        seen: true,
                        unrecordable: true,
                        aged_out: 0,
                    }
                }
            }
        }
    }

    /// Checks whether `key` is currently unrecordable at use count `now`, expiring stale entries
    /// and returning `(is_unrecordable, aged_out)`.
    pub fn check_unrecordable(&mut self, key: K, now: u64) -> (bool, u64) {
        match self.states.get(&key).copied() {
            Some(KeyState::Unrecordable { at }) => {
                if self.is_expired(at, now) {
                    self.states.remove(&key);
                    self.failed_count -= 1;
                    self.insert_seen(key);
                    (false, 1)
                } else {
                    (true, 0)
                }
            }
            Some(KeyState::Failed { at, .. }) if self.is_expired(at, now) => {
                self.states.remove(&key);
                self.failed_count -= 1;
                self.insert_seen(key);
                (false, 0)
            }
            _ => (false, 0),
        }
    }

    /// Records a capture failure for `key` at use count `now`, marking it unrecordable once
    /// consecutive failures reach [`MAX_FAILED_RECORDINGS`].
    pub fn record_failure(&mut self, key: K, now: u64) -> FailedOutcome {
        match self.states.get(&key).copied() {
            Some(KeyState::Unrecordable { at }) => {
                if !self.is_expired(at, now) {
                    return FailedOutcome {
                        count: MAX_FAILED_RECORDINGS,
                        newly_unrecordable: false,
                        aged_out: 0,
                    };
                }
                let newly = 1 == MAX_FAILED_RECORDINGS;
                let next_state = if newly {
                    KeyState::Unrecordable { at: now }
                } else {
                    KeyState::Failed { count: 1, at: now }
                };
                self.states.insert(key, next_state);
                FailedOutcome {
                    count: 1,
                    newly_unrecordable: newly,
                    aged_out: 1,
                }
            }
            Some(KeyState::Failed { count, at }) => {
                let next_count = if self.is_expired(at, now) {
                    1
                } else {
                    u64::from(count)
                        .saturating_add(1)
                        .min(MAX_FAILED_RECORDINGS)
                };
                let newly = next_count >= MAX_FAILED_RECORDINGS;
                let next_state = if newly {
                    KeyState::Unrecordable { at: now }
                } else {
                    KeyState::Failed {
                        count: next_count as u8,
                        at: now,
                    }
                };
                self.states.insert(key, next_state);
                FailedOutcome {
                    count: next_count,
                    newly_unrecordable: newly,
                    aged_out: 0,
                }
            }
            prev @ (Some(KeyState::Seen(_)) | None) => {
                let mut aged_out = 0;
                if self.failed_count >= self.failed_limit {
                    aged_out = self.sweep_expired(now);
                    if self.failed_count >= self.failed_limit {
                        return FailedOutcome {
                            count: MAX_FAILED_RECORDINGS,
                            newly_unrecordable: false,
                            aged_out,
                        };
                    }
                }
                if matches!(prev, Some(KeyState::Seen(_))) {
                    self.seen_count -= 1;
                }
                self.failed_count += 1;
                let newly = 1 == MAX_FAILED_RECORDINGS;
                let next_state = if newly {
                    KeyState::Unrecordable { at: now }
                } else {
                    KeyState::Failed { count: 1, at: now }
                };
                self.states.insert(key, next_state);
                FailedOutcome {
                    count: 1,
                    newly_unrecordable: newly,
                    aged_out,
                }
            }
        }
    }

    /// Immediately marks `key` unrecordable at use count `now` (for example, when its body asks
    /// for a raw library stream).
    pub fn mark_unrecordable(&mut self, key: K, now: u64) -> MarkOutcome {
        if self.failed_limit == 0 {
            return MarkOutcome {
                newly_unrecordable: false,
                aged_out: 0,
            };
        }
        match self.states.get(&key).copied() {
            Some(KeyState::Unrecordable { at }) => {
                if !self.is_expired(at, now) {
                    return MarkOutcome {
                        newly_unrecordable: false,
                        aged_out: 0,
                    };
                }
                self.states.insert(key, KeyState::Unrecordable { at: now });
                MarkOutcome {
                    newly_unrecordable: true,
                    aged_out: 1,
                }
            }
            Some(KeyState::Failed { .. }) => {
                self.states.insert(key, KeyState::Unrecordable { at: now });
                MarkOutcome {
                    newly_unrecordable: true,
                    aged_out: 0,
                }
            }
            prev @ (Some(KeyState::Seen(_)) | None) => {
                let mut aged_out = 0;
                if self.failed_count >= self.failed_limit {
                    aged_out = self.sweep_expired(now);
                    if self.failed_count >= self.failed_limit {
                        // Prefer reclaiming a transient failure over a live unrecordable entry.
                        let victim = self
                            .states
                            .iter()
                            .filter_map(|(&k, &s)| match s {
                                KeyState::Failed { at, .. } => Some((0u8, at, k)),
                                KeyState::Unrecordable { at } => Some((1u8, at, k)),
                                KeyState::Seen(_) => None,
                            })
                            .min_by_key(|&(tier, at, _)| (tier, at))
                            .map(|(_, _, k)| k);
                        if let Some(v) = victim {
                            self.states.remove(&v);
                            self.failed_count -= 1;
                        }
                    }
                }
                if matches!(prev, Some(KeyState::Seen(_))) {
                    self.seen_count -= 1;
                }
                self.failed_count += 1;
                self.states.insert(key, KeyState::Unrecordable { at: now });
                MarkOutcome {
                    newly_unrecordable: true,
                    aged_out,
                }
            }
        }
    }

    /// Clears any consecutive capture failures for `key` after a successful recording or re-record.
    pub fn note_recorded(&mut self, key: K) {
        if matches!(self.states.get(&key), Some(KeyState::Failed { .. })) {
            self.states.remove(&key);
            self.failed_count -= 1;
            self.insert_seen(key);
        } else if !self.states.contains_key(&key) {
            self.insert_seen(key);
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/graph_cache/key_state.rs"]
mod tests;
