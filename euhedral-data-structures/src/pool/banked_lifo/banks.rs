//! Guarded fast-head mutation and rollover.

use std::sync::atomic::Ordering::{AcqRel, Acquire};

use super::{BankedLifo, CLOSED, COHORT, FROZEN, LifoHead, cursor};

use super::word::{MAX_READERS, advance_tag};

use super::gate::BankReader;

impl Drop for BankReader<'_> {
    fn drop(&mut self) {
        self.leave_now();
    }
}

impl BankedLifo {
    // The frozen word carries the actual top. Repetition of the same frozen word is harmless
    // for an activator because its reserved bank has never been published by that activator.
    fn change_bank(head: &LifoHead, frozen: u64) {
        for (bank, gate) in head.banks.iter().enumerate() {
            if gate.try_reopen().is_ok() {
                if head
                    .tagged
                    .compare_exchange(frozen, cursor(frozen as u32, bank as u32), AcqRel, Acquire)
                    .is_err()
                {
                    gate.close();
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
            let mut state = gate.load();
            loop {
                if state & CLOSED != 0 {
                    expected = head.tagged.fetch_or(0, Acquire);
                    break;
                }
                if state == MAX_READERS {
                    let _ = head.tagged.compare_exchange(
                        expected,
                        cursor(expected as u32, COHORT),
                        AcqRel,
                        Acquire,
                    );
                    expected = head.tagged.fetch_or(0, Acquire);
                    break;
                }
                match gate.try_enter(state, bank) {
                    Ok(reader) => {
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
        let tag = advance_tag(previous);
        if head
            .tagged
            .compare_exchange(old, cursor(slot, tag), AcqRel, Acquire)
            .is_err()
        {
            return false;
        }
        // The old bank stays unavailable until the winner closes it.
        if tag == FROZEN {
            head.banks[(previous & 1) as usize].close();
        }
        true
    }
}
