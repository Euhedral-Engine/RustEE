//! Fixed-capacity linked stacks with guarded tags and a bounded fallback.

use std::alloc::Layout;
use std::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicU32, AtomicU64};

use encoding::{Encoding, FIRST_EPOCH};
use fast::FastHead;
use free_ids::FreeIds;
use link::NextLink;
pub(super) use word::END;
use word::{CLOSED, COHORT, FROZEN, cursor};

mod banks;
mod encoding;
mod fast;
mod free_ids;
mod gate;
mod link;
mod tagged;
mod trusted;
mod wide;
mod word;

const INIT: u32 = END - 1;
const NO_DEBT: usize = usize::MAX;
const UNINITIALIZED: u64 = u64::MAX;
const _: () = assert!(size_of::<NextLink>() == size_of::<AtomicU32>());
const _: () = assert!(align_of::<NextLink>() == align_of::<AtomicU32>());
#[cfg(test)]
const LAST_STAMP: u32 = (FROZEN - 2) >> 1;

#[derive(Debug)]
pub(super) struct StorageError;

pub(super) fn allocate<T>(
    length: usize,
    init: impl FnMut(usize) -> T,
) -> Result<Vec<T>, StorageError> {
    let mut values = Vec::new();
    values.try_reserve_exact(length).map_err(|_| StorageError)?;
    values.extend((0..length).map(init));
    Ok(values)
}

pub(super) struct LifoHead {
    fast: FastHead,
    cohort: AtomicU64,
    initial_epoch: Epoch,
}

impl LifoHead {
    fn new(slot: u32) -> Self {
        Self {
            fast: FastHead::new(slot),
            cohort: AtomicU64::new(UNINITIALIZED),
            initial_epoch: Epoch {
                refs: AtomicU64::new(0),
                cursor: AtomicU64::new(cursor(INIT, 0)),
                suffix: AtomicU32::new(INIT),
            },
        }
    }
}

struct Record {
    refs: AtomicU64,
    debt: AtomicU64,
    slot: AtomicU32,
    birth: AtomicU32,
    epoch: AtomicU64,
}

struct Epoch {
    refs: AtomicU64,
    cursor: AtomicU64,
    suffix: AtomicU32,
}

pub(super) struct BankedLifo {
    encoding: Encoding,
    free_records: FreeIds,
    free_epochs: FreeIds,
    records: Vec<Record>,
    epochs: Vec<Epoch>,
    links: Vec<NextLink>,
}

impl BankedLifo {
    fn blind_head(&self, head: &LifoHead) -> Option<u64> {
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

    pub(super) fn checked_lengths(capacity: u32) -> Result<(usize, usize, usize), StorageError> {
        let size = usize::try_from(capacity).map_err(|_| StorageError)?;
        let record_count = size.checked_mul(2).ok_or(StorageError)?;
        let epoch_count = size.checked_mul(3).ok_or(StorageError)?;
        Layout::array::<NextLink>(size).map_err(|_| StorageError)?;
        Layout::array::<Record>(record_count).map_err(|_| StorageError)?;
        Layout::array::<Epoch>(epoch_count).map_err(|_| StorageError)?;
        Layout::array::<AtomicU64>(record_count.div_ceil(64)).map_err(|_| StorageError)?;
        Layout::array::<AtomicU64>(epoch_count.div_ceil(64)).map_err(|_| StorageError)?;
        Ok((size, record_count, epoch_count))
    }

    pub(super) fn new(capacity: u32, full: bool) -> Result<Self, StorageError> {
        let (size, record_count, epoch_count) = Self::checked_lengths(capacity)?;
        Ok(Self {
            encoding: Encoding::new(capacity),
            free_records: FreeIds::new(record_count)?,
            free_epochs: FreeIds::new(epoch_count)?,
            records: allocate(record_count, |_| Record {
                refs: AtomicU64::new(0),
                debt: AtomicU64::new(NO_DEBT as u64),
                slot: AtomicU32::new(END),
                birth: AtomicU32::new(0),
                epoch: AtomicU64::new(0),
            })?,
            epochs: allocate(epoch_count, |_| Epoch {
                refs: AtomicU64::new(0),
                cursor: AtomicU64::new(cursor(INIT, 0)),
                suffix: AtomicU32::new(INIT),
            })?,
            links: allocate(size, |index| {
                let next = if full && index + 1 < size {
                    index as u32 + 1
                } else {
                    END
                };
                NextLink::new(next)
            })?,
        })
    }

    pub(super) fn head(&self, full: bool) -> LifoHead {
        LifoHead::new(if full && !self.links.is_empty() {
            0
        } else {
            END
        })
    }

    fn empty(&self) -> u64 {
        self.encoding.pack(0, self.records.len())
    }

    fn current(head: &LifoHead) -> u64 {
        head.cohort.fetch_or(0, Acquire)
    }

    fn replace(head: &LifoHead, old: u64, new: u64) -> bool {
        head.cohort
            .compare_exchange(old, new, AcqRel, Acquire)
            .is_ok()
    }

    fn prepare_cohort(&self, head: &LifoHead, tagged: u64) {
        if head.cohort.load(Acquire) != UNINITIALIZED {
            return;
        }
        let slot = tagged as u32;
        let initial = if slot == END {
            self.empty()
        } else {
            // Until the first installation, the tagged chain is frozen. A late walk can
            // see reuse, but its installation must lose. Acquire the winning publication.
            let Some(length) = self.chain_length(slot) else {
                assert_ne!(head.cohort.fetch_or(0, AcqRel), UNINITIALIZED);
                return;
            };
            self.encoding.pack(length, FIRST_EPOCH)
        };
        let _ = Self::replace(head, UNINITIALIZED, initial);
    }

    fn chain_length(&self, mut slot: u32) -> Option<u32> {
        let mut length = 0;
        for _ in 0..self.links.len() {
            if slot == END {
                return Some(length);
            }
            slot = self.links.get(slot as usize)?.load();
            length += 1;
        }
        (slot == END).then_some(length)
    }

    fn record_slot(&self, head: &LifoHead, id: usize) -> u32 {
        if id == FIRST_EPOCH {
            head.fast.tagged.load() as u32
        } else {
            self.records[id].slot.load(Relaxed)
        }
    }

    fn record_epoch(&self, id: usize) -> usize {
        if id == FIRST_EPOCH {
            FIRST_EPOCH
        } else {
            self.records[id].epoch.load(Relaxed) as usize
        }
    }

    fn epoch<'h>(&'h self, head: &'h LifoHead, id: usize) -> &'h Epoch {
        if id == FIRST_EPOCH {
            &head.initial_epoch
        } else {
            &self.epochs[id]
        }
    }

    fn retain_epoch(&self, id: usize) {
        if id != FIRST_EPOCH {
            self.epochs[id].refs.fetch_add(1, AcqRel);
        }
    }

    pub(super) fn is_empty(&self, head: &LifoHead) -> bool {
        let tagged = head.fast.tagged.sample();
        if (tagged >> 32) as u32 != COHORT {
            return tagged as u32 == END;
        }
        self.prepare_cohort(head, tagged);
        self.encoding.unpack(Self::current(head)).0 == 0
    }

    fn new_epoch(&self) -> usize {
        // The caller already owns an unpublished record reservation.
        loop {
            if let Some(id) = self.free_epochs.take_below(self.epochs.len()) {
                let epoch = &self.epochs[id];
                epoch.cursor.store(cursor(INIT, 0), Relaxed);
                epoch.suffix.store(INIT, Relaxed);
                epoch.refs.store(1, Release);
                return id;
            }
        }
    }

    fn release_epoch(&self, id: usize) {
        if id == FIRST_EPOCH {
            return;
        }
        let before = self.epochs[id].refs.fetch_sub(1, AcqRel);
        debug_assert!(before > 0);
        if before == 1 {
            self.free_epochs.release(id);
        }
    }

    fn write_record(&self, id: usize, slot: u32, epoch: usize, available: u32, debt: usize) {
        let record = &self.records[id];
        self.retain_epoch(epoch);
        record.debt.store(debt as u64, Relaxed);
        record.slot.store(slot, Relaxed);
        record.birth.store(available, Relaxed);
        record.epoch.store(epoch as u64, Relaxed);
        record.refs.store(u64::from(available) + 1, Release);
    }

    fn release_record(&self, id: usize, refs: u64) {
        if id == FIRST_EPOCH {
            return;
        }
        let record = &self.records[id];
        let before = record.refs.fetch_sub(refs, AcqRel);
        debug_assert!(before >= refs);
        if before == refs {
            self.release_epoch(record.epoch.load(Relaxed) as usize);
            self.free_records.release(id);
        }
    }

    fn pin(&self, head: &LifoHead, expected: u64, id: usize) -> bool {
        if id == FIRST_EPOCH {
            return Self::current(head) == expected;
        }
        let refs = &self.records[id].refs;
        let mut count = refs.load(Relaxed);
        loop {
            // A read-only zero can be stale. Confirm zero in modification order.
            if count == 0 {
                count = refs.fetch_or(0, Relaxed);
                if count == 0 {
                    return false;
                }
            }
            match refs.compare_exchange(count, count + 1, AcqRel, Relaxed) {
                Ok(_) => {
                    if Self::current(head) == expected {
                        return true;
                    }
                    self.release_record(id, 1);
                    return false;
                }
                Err(actual) => count = actual,
            }
        }
    }

    fn settle_debt(&self, id: usize) {
        if id == FIRST_EPOCH {
            return;
        }
        let record = &self.records[id];
        if record.debt.load(Relaxed) == NO_DEBT as u64 {
            return;
        }
        let debt = record.debt.swap(NO_DEBT as u64, AcqRel) as usize;
        if debt != NO_DEBT {
            self.release_record(debt, u64::from(record.birth.load(Relaxed)) + 1);
        }
    }

    fn clear(&self, head: &LifoHead, expected: u64, id: usize) {
        self.settle_debt(id);
        let epoch = self.epoch(head, self.record_epoch(id));
        let top = self.record_slot(head, id);
        let _ = epoch
            .cursor
            .compare_exchange(cursor(INIT, 0), cursor(top, 0), AcqRel, Acquire);
        if Self::replace(head, expected, self.empty()) {
            self.release_record(id, 1);
        }
    }

    pub(super) fn push(&self, head: &LifoHead, slot: u32) {
        let node = &self.links[slot as usize];
        while let Some(expected) = self.blind_head(head) {
            node.store(expected as u32);
            if head.fast.advance(expected, slot) {
                return;
            }
        }
        self.push_cohort(head, slot);
    }

    fn push_cohort(&self, head: &LifoHead, slot: u32) {
        let node = &self.links[slot as usize];
        loop {
            let expected = Self::current(head);
            let (available, id) = self.encoding.unpack(expected);
            if expected == self.empty() {
                let Some(proposed) = self.free_records.take_below(self.encoding.bound(1)) else {
                    continue;
                };
                let epoch = self.new_epoch();
                node.store(END);
                self.write_record(proposed, slot, epoch, 1, NO_DEBT);
                self.release_epoch(epoch);
                if Self::replace(head, expected, self.encoding.pack(1, proposed)) {
                    return;
                }
                self.release_record(proposed, 2);
                continue;
            }
            if !self.pin(head, expected, id) {
                continue;
            }
            if available == 0 {
                self.clear(head, expected, id);
                self.release_record(id, 1);
                continue;
            }
            self.settle_debt(id);
            let Some(proposed) = self
                .free_records
                .take_below(self.encoding.bound(available + 1))
            else {
                self.release_record(id, 1);
                continue;
            };
            let top = self.record_slot(head, id);
            node.store(top);
            // Publication transfers the old root budget and our pin as predecessor debt.
            // The candidate may be pinned speculatively, but only a published root can pay it.
            self.write_record(proposed, slot, self.record_epoch(id), available + 1, id);
            if Self::replace(head, expected, self.encoding.pack(available + 1, proposed)) {
                return;
            }
            self.release_record(proposed, u64::from(available) + 2);
            self.release_record(id, 1);
        }
    }

    pub(super) fn pop(&self, head: &LifoHead) -> Option<u32> {
        let tagged = loop {
            let (expected, reader) = match head.fast.guard_current() {
                Ok(active) => active,
                Err(cohort) => break cohort,
            };
            let slot = expected as u32;
            if slot == END {
                if head.fast.tagged.sample() == expected {
                    return None;
                }
                continue;
            }
            let next = self.links[slot as usize].load();
            if head.fast.replace_guarded(&reader, expected, next) {
                return Some(slot);
            }
        };
        self.prepare_cohort(head, tagged);
        self.pop_cohort(head)
    }

    fn pop_cohort(&self, head: &LifoHead) -> Option<u32> {
        let epoch_id = loop {
            let expected = Self::current(head);
            let (available, id) = self.encoding.unpack(expected);
            if available == 0 {
                return None;
            }
            // Blind admission takes one root reference. A repeated head word is harmless
            // here: no dependent field has been read and the reference is from the current root.
            let admitted = self.encoding.pack(available - 1, id);
            if !Self::replace(head, expected, admitted) {
                continue;
            }
            let epoch_id = self.record_epoch(id);
            if available == 1 {
                self.clear(head, admitted, id);
            } else if let Some(top) =
                self.remove_pinned(head, admitted, available - 1, id, epoch_id)
            {
                return Some(top);
            }
            self.retain_epoch(epoch_id);
            self.release_record(id, 1);
            break epoch_id;
        };
        loop {
            let expected = Self::current(head);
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
                self.clear(head, expected, id);
                self.release_record(id, 1);
                break;
            }
            if let Some(top) = self.remove_pinned(head, expected, available, id, epoch_id) {
                self.release_epoch(epoch_id);
                return Some(top);
            }
            self.release_record(id, 1);
        }
        let top = self.pop_detached(head, epoch_id);
        self.release_epoch(epoch_id);
        Some(top)
    }

    fn remove_pinned(
        &self,
        head: &LifoHead,
        expected: u64,
        available: u32,
        id: usize,
        epoch: usize,
    ) -> Option<u32> {
        self.settle_debt(id);
        let top = self.record_slot(head, id);
        let next = self.links[top as usize].load();
        let proposed = self
            .free_records
            .take_below(self.encoding.bound(available))?;
        self.write_record(proposed, next, epoch, available, NO_DEBT);
        if Self::replace(head, expected, self.encoding.pack(available, proposed)) {
            self.release_record(id, u64::from(available) + 2);
            Some(top)
        } else {
            self.release_record(proposed, u64::from(available) + 1);
            None
        }
    }

    fn pop_detached(&self, head: &LifoHead, id: usize) -> u32 {
        let epoch = self.epoch(head, id);
        let mut current = epoch.cursor.fetch_or(0, Acquire);
        loop {
            let slot = current as u32;
            let cut = (current >> 32) as u32;
            if cut != 0 {
                self.install_suffix(epoch, current);
            }
            let next = self.links[slot as usize].load();
            match epoch
                .cursor
                .compare_exchange(current, cursor(next, cut), AcqRel, Acquire)
            {
                Ok(_) => return slot,
                Err(actual) => current = actual,
            }
        }
    }

    fn install_suffix(&self, epoch: &Epoch, sealed: u64) -> u32 {
        let known = epoch.suffix.fetch_or(0, Acquire);
        if known != INIT {
            return known;
        }
        let cut = (sealed >> 32) as u32;
        let mut slot = sealed as u32;
        // Until a helper publishes the suffix, valid split traversals see the same chain.
        if let Some(length) = self.chain_length(slot) {
            if let Some(steps) = length.checked_sub(cut) {
                for _ in 0..steps {
                    let Some(node) = self.links.get(slot as usize) else {
                        break;
                    };
                    slot = node.load();
                }
            } else {
                slot = END;
            }
        } else {
            slot = END;
        }
        if slot as usize >= self.links.len() {
            let installed = epoch.suffix.fetch_or(0, AcqRel);
            assert_ne!(installed, INIT);
            return installed;
        }
        match epoch.suffix.compare_exchange(INIT, slot, AcqRel, Acquire) {
            Ok(_) => slot,
            Err(actual) => actual,
        }
    }

    pub(super) fn detach(&self, head: &LifoHead) -> u32 {
        while let Some(expected) = self.blind_head(head) {
            let slot = expected as u32;
            if slot == END {
                if head.fast.tagged.sample() == expected {
                    return END;
                }
                continue;
            }
            if head.fast.advance(expected, END) {
                return slot;
            }
        }
        self.detach_cohort(head)
    }

    fn detach_cohort(&self, head: &LifoHead) -> u32 {
        loop {
            let expected = Self::current(head);
            let (available, id) = self.encoding.unpack(expected);
            if available == 0 {
                return END;
            }
            // Take the availability budget as a drain pin. The admitted pops own the
            // prefix and consume at most that prefix while the cut is being installed.
            let closed = self.encoding.pack(0, id);
            if !Self::replace(head, expected, closed) {
                continue;
            }
            self.clear(head, closed, id);
            let epoch = self.epoch(head, self.record_epoch(id));
            let current = epoch.cursor.fetch_or(u64::from(available) << 32, AcqRel);
            let first = self.install_suffix(epoch, cursor(current as u32, available));
            self.release_record(id, u64::from(available));
            return first;
        }
    }

    pub(super) fn successor(&self, slot: u32) -> u32 {
        self.links[slot as usize].load()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/pool/banked_lifo.rs"]
mod tests;
