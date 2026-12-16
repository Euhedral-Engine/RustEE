//! Lock-free address-to-`VkBuffer` region lookup table.
//!
//! Thread safety: [`BufferTable`] is `Send + Sync`. [`BufferTable::lookup`] is lock-free, performs
//! zero atomic writes, and is safe to call inside a `HotScope`. [`BufferTable::insert`] and
//! [`BufferTable::remove`] are cold-path operations serialized by a [`LifecycleMutex`].

use std::fmt;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering, fence};

use ash::vk::{self, Handle};
use euhedral_data_structures::sync::LifecycleMutex;

use super::error::VulkanError;

/// Resolved Vulkan buffer and byte offset returned by [`BufferTable::lookup`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BufferRegion {
    /// Backing Vulkan buffer handle.
    pub buffer: vk::Buffer,
    /// Byte offset from the start of `buffer` to the looked-up address.
    pub offset: u64,
    /// Bytes remaining from `offset` to the end of the registered region.
    pub remaining: u64,
}

struct Slot {
    seq: AtomicU64,
    base: AtomicU64,
    size: AtomicU64,
    buffer: AtomicU64,
}

impl Slot {
    fn new() -> Self {
        Self {
            seq: AtomicU64::new(0),
            base: AtomicU64::new(0),
            size: AtomicU64::new(0),
            buffer: AtomicU64::new(0),
        }
    }
}

/// Fixed-capacity address range table mapping 64-bit addresses to Vulkan buffer handles.
///
/// Each slot uses a pure-atomic per-slot sequence counter so concurrent readers observe a
/// consistent `(base, size, buffer)` snapshot without locks or atomic writes. Writers serialize
/// updates behind a cold [`LifecycleMutex`].
pub struct BufferTable {
    slots: Box<[Slot]>,
    high_water: AtomicUsize,
    len: AtomicUsize,
    writer: LifecycleMutex<()>,
}

impl fmt::Debug for BufferTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BufferTable")
            .field("capacity", &self.slots.len())
            .field("len", &self.len())
            .field("high_water", &self.high_water.load(Ordering::Acquire))
            .finish()
    }
}

impl BufferTable {
    /// Creates an empty table holding up to `capacity` active regions (`capacity >= 1`).
    pub fn new(capacity: usize) -> Result<Self, VulkanError> {
        if capacity == 0 {
            return Err(VulkanError::Invalid(
                "buffer table capacity must be >= 1, got 0".into(),
            ));
        }
        let slots = (0..capacity).map(|_| Slot::new()).collect();
        Ok(Self {
            slots,
            high_water: AtomicUsize::new(0),
            len: AtomicUsize::new(0),
            writer: LifecycleMutex::new(()),
        })
    }

    /// Returns the maximum number of active regions this table can hold.
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Returns the number of currently registered regions.
    pub fn len(&self) -> usize {
        self.len.load(Ordering::Acquire)
    }

    /// Returns `true` when no regions are registered.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Registers `[base, base + size)` backed by `buffer`.
    ///
    /// Rejects `size == 0`, address overflow, null `buffer`, overlapping ranges, or a full table
    /// with [`VulkanError::Invalid`] without mutating existing entries.
    pub fn insert(&self, base: u64, size: u64, buffer: vk::Buffer) -> Result<(), VulkanError> {
        if size == 0 {
            return Err(VulkanError::Invalid(
                "buffer region size must be > 0, got 0".into(),
            ));
        }
        if buffer == vk::Buffer::null() {
            return Err(VulkanError::Invalid(
                "buffer handle must not be null".into(),
            ));
        }
        let Some(end) = base.checked_add(size) else {
            return Err(VulkanError::Invalid(format!(
                "buffer region [{base:#x}, +{size}) overflows u64"
            )));
        };

        let _guard = self.writer.lock();
        let hw = self.high_water.load(Ordering::Relaxed);
        let mut free_slot: Option<usize> = None;

        for idx in 0..hw {
            let slot = &self.slots[idx];
            let existing_size = slot.size.load(Ordering::Relaxed);
            if existing_size == 0 {
                if free_slot.is_none() {
                    free_slot = Some(idx);
                }
                continue;
            }
            let existing_base = slot.base.load(Ordering::Relaxed);
            let existing_end = existing_base + existing_size;
            if base < existing_end && existing_base < end {
                return Err(VulkanError::Invalid(format!(
                    "buffer region [{base:#x}, +{size}) overlaps existing region [{existing_base:#x}, +{existing_size})"
                )));
            }
        }

        let target = match free_slot {
            Some(idx) => idx,
            None if hw < self.slots.len() => hw,
            None => {
                return Err(VulkanError::Invalid(format!(
                    "buffer table is full (capacity {})",
                    self.slots.len()
                )));
            }
        };

        let slot = &self.slots[target];
        let s = slot.seq.load(Ordering::Relaxed);
        slot.seq.store(s.wrapping_add(1), Ordering::Release);
        // Order the odd-sequence store before payload stores for concurrent readers' Acquire fence.
        fence(Ordering::Release);
        slot.base.store(base, Ordering::Release);
        slot.size.store(size, Ordering::Release);
        slot.buffer.store(buffer.as_raw(), Ordering::Release);
        slot.seq.store(s.wrapping_add(2), Ordering::Release);

        if target >= hw {
            self.high_water.store(target + 1, Ordering::Release);
        }
        self.len.fetch_add(1, Ordering::Release);
        Ok(())
    }

    /// Removes the active region starting at `base`. Returns `true` if found and removed.
    pub fn remove(&self, base: u64) -> bool {
        let _guard = self.writer.lock();
        let hw = self.high_water.load(Ordering::Relaxed);

        for idx in 0..hw {
            let slot = &self.slots[idx];
            let existing_size = slot.size.load(Ordering::Relaxed);
            if existing_size == 0 || slot.base.load(Ordering::Relaxed) != base {
                continue;
            }
            let s = slot.seq.load(Ordering::Relaxed);
            slot.seq.store(s.wrapping_add(1), Ordering::Release);
            fence(Ordering::Release);
            slot.size.store(0, Ordering::Release);
            slot.base.store(0, Ordering::Release);
            slot.buffer.store(0, Ordering::Release);
            slot.seq.store(s.wrapping_add(2), Ordering::Release);
            self.len.fetch_sub(1, Ordering::Release);
            return true;
        }

        false
    }

    /// Resolves `[addr, addr + bytes)` to its registered [`BufferRegion`], or `None` if no active
    /// region covers the requested range.
    ///
    /// Lock-free with zero atomic writes; safe to call inside a `HotScope`.
    pub fn lookup(&self, addr: u64, bytes: u64) -> Option<BufferRegion> {
        let hw = self.high_water.load(Ordering::Acquire);
        for slot in &self.slots[..hw] {
            let (base, size, raw_buf) = loop {
                let s1 = slot.seq.load(Ordering::Acquire);
                if (s1 & 1) != 0 {
                    continue;
                }
                let base = slot.base.load(Ordering::Acquire);
                let size = slot.size.load(Ordering::Acquire);
                let raw_buf = slot.buffer.load(Ordering::Acquire);
                // Order payload loads before verifying the sequence number has not changed.
                fence(Ordering::Acquire);
                let s2 = slot.seq.load(Ordering::Acquire);
                if s1 == s2 {
                    break (base, size, raw_buf);
                }
            };

            if size > 0 && addr >= base {
                let offset = addr - base;
                if offset < size && offset.checked_add(bytes).is_some_and(|end| end <= size) {
                    return Some(BufferRegion {
                        buffer: vk::Buffer::from_raw(raw_buf),
                        offset,
                        remaining: size - offset,
                    });
                }
            }
        }
        None
    }
}

#[cfg(test)]
#[path = "../../tests/unit/vulkan/table.rs"]
mod tests;
