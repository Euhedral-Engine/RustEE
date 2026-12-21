//! Guarded fast-head mutation and rollover.

use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering::{AcqRel, Acquire};

use super::{BankedLifo, CLOSED, COHORT, FROZEN, LAST_STAMP, LifoHead, cursor};

pub(super) struct BankReader<'a> {
    gate: &'a AtomicU64,
    bank: u32,
}

impl Drop for BankReader<'_> {
    fn drop(&mut self) {
        let before = self.gate.fetch_sub(1, AcqRel);
        debug_assert_ne!(before & !CLOSED, 0);
    }
}

impl BankedLifo {
    // The frozen word carries the actual top. Repetition of the same frozen word is harmless
    // for an activator because its reserved bank has never been published by that activator.
    fn change_bank(head: &LifoHead, frozen: u64) {
        for (bank, gate) in head.banks.iter().enumerate() {
            if gate.compare_exchange(CLOSED, 0, AcqRel, Acquire).is_ok() {
                if head
                    .tagged
                    .compare_exchange(frozen, cursor(frozen as u32, bank as u32), AcqRel, Acquire)
                    .is_err()
                {
                    gate.fetch_or(CLOSED, AcqRel);
                }
                return;
            }
        }
        let _ =
            head.tagged
                .compare_exchange(frozen, cursor(frozen as u32, COHORT), AcqRel, Acquire);
    }

    pub(super) fn guarded_head<'a>(&self, head: &'a LifoHead) -> Option<(u64, BankReader<'a>)> {
        let mut expected = head.tagged.load(Acquire);
        loop {
            let tag = (expected >> 32) as u32;
            if tag == COHORT {
                self.prepare_cohort(head, expected);
                return None;
            }
            if tag == FROZEN {
                Self::change_bank(head, expected);
                expected = head.tagged.fetch_or(0, Acquire);
                continue;
            }
            let bank = tag & 1;
            let gate = &head.banks[bank as usize];
            let mut state = gate.load(Acquire);
            loop {
                if state & CLOSED != 0 {
                    expected = head.tagged.fetch_or(0, Acquire);
                    break;
                }
                if state == CLOSED - 1 {
                    let _ = head.tagged.compare_exchange(
                        expected,
                        cursor(expected as u32, COHORT),
                        AcqRel,
                        Acquire,
                    );
                    expected = head.tagged.fetch_or(0, Acquire);
                    break;
                }
                match gate.compare_exchange(state, state + 1, AcqRel, Acquire) {
                    Ok(_) => {
                        let reader = BankReader { gate, bank };
                        // An increment in a reused bank acquires the freeze and all prior exits.
                        // The first load chose a bank; this load chooses the head we may dereference.
                        let fresh = head.tagged.load(Acquire);
                        let fresh_tag = (fresh >> 32) as u32;
                        if fresh_tag < FROZEN && fresh_tag & 1 == bank {
                            return Some((fresh, reader));
                        }
                        drop(reader);
                        expected = head.tagged.fetch_or(0, Acquire);
                        break;
                    }
                    Err(actual) => state = actual,
                }
            }
        }
    }

    pub(super) fn blind_head(&self, head: &LifoHead) -> Option<u64> {
        let mut expected = head.tagged.load(Acquire);
        loop {
            match (expected >> 32) as u32 {
                COHORT => {
                    self.prepare_cohort(head, expected);
                    return None;
                }
                FROZEN => {
                    Self::change_bank(head, expected);
                    expected = head.tagged.fetch_or(0, Acquire);
                }
                _ => return Some(expected),
            }
        }
    }

    pub(super) fn replace_guarded(
        head: &LifoHead,
        reader: &BankReader<'_>,
        old: u64,
        slot: u32,
    ) -> bool {
        debug_assert_eq!((old >> 32) as u32 & 1, reader.bank);
        Self::replace_tagged(head, old, slot)
    }

    pub(super) fn replace_tagged(head: &LifoHead, old: u64, slot: u32) -> bool {
        let previous = (old >> 32) as u32;
        let tag = if previous >> 1 == LAST_STAMP {
            FROZEN
        } else {
            previous + 2
        };
        if head
            .tagged
            .compare_exchange(old, cursor(slot, tag), AcqRel, Acquire)
            .is_err()
        {
            return false;
        }
        // The old bank stays unavailable until the winner closes it.
        if tag == FROZEN {
            head.banks[(previous & 1) as usize].fetch_or(CLOSED, AcqRel);
        }
        true
    }
}
