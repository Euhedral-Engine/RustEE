//! Fixed-capacity linked stacks with guarded tags and a bounded fallback.

use std::sync::atomic::Ordering::AcqRel;
use std::sync::atomic::{AtomicU32, AtomicU64};

#[cfg(test)]
use encoding::FIRST_EPOCH;
use epoch::Epoch;
use epoch_count::EpochCount;
use free_ids::FreeWord;
pub(super) use free_ids::StorageError;
use link::NextLink;
use record::{NO_DEBT, Record};
use references::ReferenceCount;
pub(super) use word::END;
use word::{CLOSED, cursor};
#[cfg(test)]
use word::{COHORT, FROZEN, UNINITIALIZED};

#[path = "../../tests/unit/pool/banked_lifo/tagged/cohort/sample/completed.rs"]
mod completed;
#[path = "../../tests/unit/pool/banked_lifo/cohort_detached/checkout.rs"]
mod drain_checkout;
#[path = "../../tests/unit/pool/banked_lifo/custody/raw_release.rs"]
mod raw_release;
#[path = "../../tests/unit/pool/banked_lifo/cohort_remove/attempt.rs"]
mod removal_attempt;

mod banks;
mod custody;
pub(super) use custody::{BankedLifo, LifoHead};
mod cohort_admission;
mod cohort_clear;
mod cohort_clear_admitted;
mod cohort_clear_pinned;
mod cohort_detached;
mod cohort_push;
mod cohort_remove;
mod encoding;
mod epoch;
mod epoch_allocate;
mod epoch_count;
mod fast;
mod free_ids;
mod gate;
mod link;
mod pin;
mod record;
mod record_allocate;
mod references;
mod tagged;
pub(super) mod trusted;
mod wide;
mod word;

const _: () = assert!(size_of::<NextLink>() == size_of::<AtomicU32>());
const _: () = assert!(align_of::<NextLink>() == align_of::<AtomicU32>());
const _: () = assert!(size_of::<FreeWord>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<FreeWord>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<Epoch>() == 3 * size_of::<AtomicU64>());
const _: () = assert!(align_of::<Epoch>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<EpochCount>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<EpochCount>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<ReferenceCount>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<ReferenceCount>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<Record>() == 4 * size_of::<AtomicU64>());
const _: () = assert!(align_of::<Record>() == align_of::<AtomicU64>());
#[cfg(test)]
const LAST_STAMP: u32 = (FROZEN - 2) >> 1;

impl BankedLifo {
    fn new_epoch(&self) -> usize {
        // The caller already owns an unpublished record reservation.
        loop {
            if let Some(id) = self.try_allocate_epoch() {
                return id;
            }
        }
    }

    pub(super) fn push(&self, head: &LifoHead, slot: u32) {
        let node = &self.links[slot as usize];
        if let Err(cohort) = head.fast.push_tagged(node, slot) {
            self.prepare_cohort(head, cohort);
            self.push_cohort(head, slot);
        }
    }

    fn push_cohort(&self, head: &LifoHead, slot: u32) {
        let node = &self.links[slot as usize];
        loop {
            let expected = head.fast.tagged.current();
            let (available, id) = self.encoding.unpack(expected);
            if expected == self.empty() {
                let Some(proposed) = self.try_allocate_record(1) else {
                    continue;
                };
                let epoch = self.new_epoch();
                node.store(END);
                self.write_record(proposed, slot, epoch, 1, NO_DEBT);
                self.release_epoch(epoch);
                if self.settle_push(head, expected, 1, proposed) {
                    return;
                }
                continue;
            }
            if !self.pin(head, expected, id) {
                continue;
            }
            if available == 0 {
                self.clear_pinned(head, expected, id);
                continue;
            }
            self.settle_extension_debt(id);
            let Some(proposed) = self.propose_extension(head, node, slot, available, id) else {
                self.release_record(id, 1);
                continue;
            };
            if self.settle_push(head, expected, available + 1, proposed) {
                return;
            }
            self.release_record(id, 1);
        }
    }

    pub(super) fn pop(&self, head: &LifoHead) -> Option<u32> {
        let tagged = match head.fast.pop_tagged(&self.links) {
            Ok(result) => return result,
            Err(cohort) => cohort,
        };
        self.prepare_cohort(head, tagged);
        self.pop_cohort(head)
    }

    fn pop_cohort(&self, head: &LifoHead) -> Option<u32> {
        let epoch_id = loop {
            let expected = head.fast.tagged.current();
            let (available, id) = self.encoding.unpack(expected);
            if available == 0 {
                return None;
            }
            // Blind admission takes one root reference. A repeated head word is harmless
            // here: no dependent field has been read and the reference is from the current root.
            let admitted = self.encoding.pack(available - 1, id);
            if !self.claim_pop(head, expected, admitted) {
                continue;
            }
            let epoch_id = self.record_epoch(id);
            if available == 1 {
                self.clear_admitted_pop(head, admitted, id);
            } else if let Some(top) =
                self.remove_pinned(head, admitted, available - 1, id, epoch_id)
            {
                return Some(top);
            }
            self.retain_epoch_from_record(id, epoch_id);
            self.release_record(id, 1);
            break epoch_id;
        };
        loop {
            let expected = head.fast.tagged.current();
            let (available, id) = self.encoding.unpack(expected);
            if expected == self.empty() {
                break;
            }
            if !self.pin(head, expected, id) {
                continue;
            }
            if self.record_epoch(id) != epoch_id {
                self.release_record(id, 1);
                break;
            }
            if available == 0 {
                self.clear_pinned(head, expected, id);
                break;
            }
            if let Some(top) = self.remove_pinned(head, expected, available, id, epoch_id) {
                self.release_epoch(epoch_id);
                return Some(top);
            }
            self.release_record(id, 1);
        }
        Some(self.finish_detached_pop(head, epoch_id))
    }

    pub(super) fn detach(&self, head: &LifoHead) -> u32 {
        match head.fast.detach_tagged() {
            Ok(slot) => slot,
            Err(cohort) => {
                self.prepare_cohort(head, cohort);
                self.detach_cohort(head)
            }
        }
    }

    fn detach_cohort(&self, head: &LifoHead) -> u32 {
        loop {
            let expected = head.fast.tagged.current();
            let (available, id) = self.encoding.unpack(expected);
            if available == 0 {
                return END;
            }
            // Take the availability budget as a drain pin. The admitted pops own the
            // prefix and consume at most that prefix while the cut is being installed.
            let closed = self.encoding.pack(0, id);
            if !self.claim_drain(head, expected, closed) {
                continue;
            }
            self.clear_admitted_drain(head, closed, id);
            let epoch = self.epoch(head, self.record_epoch(id));
            let current = epoch.fetch_or_cursor(u64::from(available) << 32, AcqRel);
            return self.finish_drain(epoch, id, cursor(current as u32, available), available);
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/pool/banked_lifo.rs"]
mod tests;
