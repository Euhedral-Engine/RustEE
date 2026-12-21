//! Guarded fast-head mutation and rollover.

use super::{BankedLifo, CLOSED, COHORT, FROZEN, LifoHead};

use super::word::MAX_READERS;

use super::gate::BankReader;

impl Drop for BankReader<'_> {
    fn drop(&mut self) {
        self.leave_now();
    }
}

impl BankedLifo {
    pub(super) fn guarded_head<'a>(&self, head: &'a LifoHead) -> Option<(u64, BankReader<'a>)> {
        let mut expected = head.fast.tagged.load();
        loop {
            let tag = (expected >> 32) as u32;
            if tag == COHORT {
                self.prepare_cohort(head, expected);
                return None;
            }
            if tag == FROZEN {
                head.fast.change_bank(expected);
                expected = head.fast.tagged.sample();
                continue;
            }
            let bank = tag & 1;
            let gate = &head.fast.banks[bank as usize];
            let mut state = gate.load();
            loop {
                if state & CLOSED != 0 {
                    expected = head.fast.tagged.sample();
                    break;
                }
                if state == MAX_READERS {
                    head.fast.use_fallback(expected);
                    expected = head.fast.tagged.sample();
                    break;
                }
                match gate.try_enter(state, bank) {
                    Ok(reader) => {
                        // An increment in a reused bank acquires the freeze and all prior exits.
                        // The first load chose a bank; this load chooses the head we may dereference.
                        let fresh = head.fast.load_for_reader(&reader);
                        let fresh_tag = (fresh >> 32) as u32;
                        if fresh_tag < FROZEN && fresh_tag & 1 == bank {
                            return Some((fresh, reader));
                        }
                        drop(reader);
                        expected = head.fast.tagged.sample();
                        break;
                    }
                    Err(actual) => state = actual,
                }
            }
        }
    }

    pub(super) fn blind_head(&self, head: &LifoHead) -> Option<u64> {
        let mut expected = head.fast.tagged.load();
        loop {
            match (expected >> 32) as u32 {
                COHORT => {
                    self.prepare_cohort(head, expected);
                    return None;
                }
                FROZEN => {
                    head.fast.change_bank(expected);
                    expected = head.fast.tagged.sample();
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
        head.fast.advance(old, slot)
    }
}
