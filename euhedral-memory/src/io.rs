//! Host-accessible memory regions for direct DMA and asynchronous I/O.
//!
//! [`IoMemory`] defines the contract for caller-owned, host-accessible memory regions with a
//! stable raw pointer and byte length that may be handed to a kernel or device engine and leaked
//! (`mem::forget`) on an unrecoverable transport fault.
//!
//! A [`SlotLease`] or [`Allocation`] is location-agnostic and may back device memory that is not
//! host-accessible. [`HostSlotLease`] and [`HostAllocation`] wrap a [`SlotLease`] or
//! [`Allocation`] whose backing is verified by the caller to be host-accessible, initialized
//! memory (such as pinned host memory from `cuda::PinnedHost` or `fake::FakePinnedHost`),
//! validating the byte range at entry and implementing [`IoMemory`] so direct reads and writes can
//! target the loan without an intermediate copy.
//!
//! If an engine leaks a wrapper (`mem::forget`) because a ring or transport broke and it cannot
//! tell whether the kernel is still accessing the region, neither `SlotLease::drop` nor
//! `Allocation::free_now` runs, so the memory stays pinned and is never reused while in flight.

use std::error::Error;
use std::fmt;
use std::ptr::{with_exposed_provenance, with_exposed_provenance_mut};
use std::slice;

use crate::arena::SlotLease;
use crate::backend::Allocation;

/// Caller-owned, host-accessible memory suitable for direct DMA or asynchronous I/O: a pinned host
/// arena slot, a mapped region, or any initialized block a kernel or engine may read from or write
/// into directly.
///
/// The engine takes ownership of the value until the operation finishes and returns it on
/// completion, or leaks it if a transport fault prevents observing completion.
///
/// # Safety
///
/// A consumer hands the region to the kernel or DMA engine, which writes or reads it while the
/// operation runs, at times the program cannot observe. So the implementor promises, for the whole
/// time from the call of [`as_mut_ptr`](Self::as_mut_ptr) until the value is dropped or returned
/// after the operation completes:
///
/// - the pointer addresses [`len`](Self::len) bytes that are allocated, **initialized**, valid for
///   reads and writes, and not freed, remapped or reused;
/// - **moving the value does not move the region, and does not assert unique ownership of it**
///   (the pointer stays valid after the value moves into an operation): a value that owns its
///   memory through a heap block or a mapping behind a raw pointer, such as `Vec<u8>`, qualifies;
///   a value that holds the bytes inline does not, and neither does one whose move is a unique
///   retag of the region, such as `Box<[u8]>` (under Stacked Borrows a move of a `Box` invalidates
///   the raw pointers derived from it), unless the region is reached through a raw-pointer wrapper;
/// - the region is exclusively owned while in flight: nothing else, in this process or another,
///   reads or writes it (so a region of a shared arena must be one no other value refers to), and
///   the value itself touches it only through the pointer;
/// - `len` returns the same value on every call.
///
/// An engine calls `as_mut_ptr` and `len` once when submitting an operation, and drops or returns
/// the value only after external writes and reads can no longer touch the region. When it cannot
/// tell (for example, a broken kernel ring), it **leaks** the value (`mem::forget`) instead so the
/// backing allocation is never freed or reused while in flight.
pub unsafe trait IoMemory: Send + 'static {
    /// The start of the region.
    fn as_mut_ptr(&mut self) -> *mut u8;

    /// The region's length in bytes.
    fn len(&self) -> usize;

    /// Whether the region has no bytes (an operation on an empty region is refused).
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

// SAFETY: a `Vec`'s elements live in one heap block that stays where it is when the `Vec` moves;
// `len` initialized bytes are valid for reads and writes; the `Vec` owns the block exclusively.
unsafe impl IoMemory for Vec<u8> {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        Vec::as_mut_ptr(self)
    }

    fn len(&self) -> usize {
        Vec::len(self)
    }
}

/// Why a host memory loan was refused for I/O.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IoLoanError {
    /// The backing address is null (`0`).
    NullAddress,
    /// The requested length is `0`.
    Empty,
    /// The requested length exceeds the backing capacity (`len > capacity`).
    LengthExceedsCapacity { len: usize, capacity: u64 },
    /// The byte range `[addr, addr + len)` overflows the host address space or `isize::MAX`.
    AddressOverflow { addr: u64, len: usize },
}

impl fmt::Display for IoLoanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NullAddress => f.write_str("host I/O loan backing address is null (0)"),
            Self::Empty => f.write_str("host I/O loan length is 0: length must be at least 1"),
            Self::LengthExceedsCapacity { len, capacity } => {
                write!(
                    f,
                    "host I/O loan length {len} exceeds backing capacity {capacity}"
                )
            }
            Self::AddressOverflow { addr, len } => {
                write!(
                    f,
                    "host I/O loan range [{addr:#x}, +{len}) overflows host address space"
                )
            }
        }
    }
}

impl Error for IoLoanError {}

fn validate_region(addr: u64, len: usize, capacity: u64) -> Result<(), IoLoanError> {
    if addr == 0 {
        return Err(IoLoanError::NullAddress);
    }
    if len == 0 {
        return Err(IoLoanError::Empty);
    }
    if !u64::try_from(len).is_ok_and(|l| l <= capacity) {
        return Err(IoLoanError::LengthExceedsCapacity { len, capacity });
    }
    let Ok(start) = usize::try_from(addr) else {
        return Err(IoLoanError::AddressOverflow { addr, len });
    };
    if len > isize::MAX as usize || start.checked_add(len).is_none() {
        return Err(IoLoanError::AddressOverflow { addr, len });
    }
    Ok(())
}

/// A [`SlotLease`] backed by host-accessible memory, implementing [`IoMemory`].
///
/// Wraps a leased slot from a host-backed [`SlotArena`](crate::SlotArena) together with the
/// byte length of the I/O region starting at `lease.address()`. Dropping `HostSlotLease` drops
/// the inner [`SlotLease`], returning the slot to its arena. If an I/O engine leaks the value
/// (`mem::forget`) on a broken ring, the inner `SlotLease` is never dropped and the slot is
/// never returned to the arena.
pub struct HostSlotLease {
    lease: SlotLease,
    len: usize,
}

impl fmt::Debug for HostSlotLease {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostSlotLease")
            .field("index", &self.lease.index())
            .field("addr", &format_args!("{:#x}", self.address()))
            .field("len", &self.len)
            .finish()
    }
}

impl HostSlotLease {
    /// Wraps `lease` as a host-accessible I/O region of `len` bytes starting at `lease.address()`.
    ///
    /// Refuses `lease.address() == 0`, `len == 0`, `len > lease.slot_bytes()`, or a range that
    /// overflows the host address space, returning `lease` untouched in `Err((lease, err))`.
    ///
    /// # Safety
    ///
    /// The caller must guarantee:
    /// - `[lease.address(), lease.address() + len)` addresses host-accessible, allocated,
    ///   **initialized** memory valid for host reads and writes (for example, pinned host memory,
    ///   not device VRAM);
    /// - the backing allocation stays alive, pinned, and unmoved for as long as this
    ///   `HostSlotLease` (or its inner `SlotLease`) exists -- including indefinitely if an I/O
    ///   engine leaks this value on a broken ring;
    /// - nothing else reads or writes `[lease.address(), lease.address() + len)` while this
    ///   `HostSlotLease` exists.
    pub unsafe fn from_slot_lease(
        lease: SlotLease,
        len: usize,
    ) -> Result<Self, (SlotLease, IoLoanError)> {
        let addr = lease.address();
        let capacity = lease.slot_bytes();
        if let Err(err) = validate_region(addr, len, capacity) {
            return Err((lease, err));
        }
        Ok(Self { lease, len })
    }

    /// Unwraps and returns the inner [`SlotLease`] without releasing the slot.
    pub fn into_inner(self) -> SlotLease {
        self.lease
    }

    /// Borrows the inner [`SlotLease`].
    pub fn lease(&self) -> &SlotLease {
        &self.lease
    }

    /// The host starting address of the I/O region.
    pub fn address(&self) -> u64 {
        self.lease.address()
    }

    /// The length of the I/O region in bytes (always at least 1).
    pub fn len(&self) -> usize {
        self.len
    }

    /// Always `false`: empty loans are refused at construction.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Raw read pointer to the start of the region.
    pub fn as_ptr(&self) -> *const u8 {
        with_exposed_provenance(self.address() as usize)
    }

    /// Raw write pointer to the start of the region.
    pub fn as_mut_ptr(&mut self) -> *mut u8 {
        with_exposed_provenance_mut(self.address() as usize)
    }

    /// Borrows the region as an immutable byte slice.
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: `from_slot_lease` validated `addr != 0`, `1 <= len <= isize::MAX`, and no
        // address wraparound, and required `[addr, addr + len)` to be allocated, initialized,
        // host-readable, and exclusively owned by this `HostSlotLease`.
        unsafe { slice::from_raw_parts(self.as_ptr(), self.len) }
    }

    /// Borrows the region as a mutable byte slice.
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: `from_slot_lease` validated `addr != 0`, `1 <= len <= isize::MAX`, and no
        // address wraparound, and required `[addr, addr + len)` to be allocated, initialized,
        // host-writable, and exclusively owned by this `HostSlotLease`; `&mut self` guarantees
        // no aliasing borrows exist.
        unsafe { slice::from_raw_parts_mut(self.as_mut_ptr(), self.len) }
    }
}

// SAFETY:
// - `HostSlotLease` is `Send + 'static` (`SlotLease` is `Send + 'static` and `len` is `usize`).
// - `from_slot_lease` requires `[addr, addr + len)` to be host-accessible, allocated, initialized,
//   exclusively owned, and valid for reads and writes while this value exists (including if leaked).
// - Moving `HostSlotLease` moves only the `Arc<SlotArena>`, slot index, and `len`; it neither
//   moves the host memory region nor retags it.
// - `len` is immutable after construction and `address()` is deterministic for the slot.
unsafe impl IoMemory for HostSlotLease {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        HostSlotLease::as_mut_ptr(self)
    }

    fn len(&self) -> usize {
        self.len
    }
}

/// An [`Allocation`] backed by host-accessible memory, implementing [`IoMemory`].
///
/// Wraps a host-backed [`Allocation`] together with the byte length of the I/O region starting
/// at `allocation.block.addr`. Unwrap with [`into_inner`](Self::into_inner) to free the
/// allocation through its backend or queue it in a [`Reaper`](crate::Reaper). If an I/O engine
/// leaks the value (`mem::forget`) on a broken ring, the inner `Allocation` is never freed and
/// its [`Claim`](crate::Claim) remains held.
pub struct HostAllocation {
    allocation: Allocation,
    len: usize,
}

impl fmt::Debug for HostAllocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostAllocation")
            .field("addr", &format_args!("{:#x}", self.address()))
            .field("bytes", &self.allocation.block.bytes)
            .field("len", &self.len)
            .finish()
    }
}

impl HostAllocation {
    /// Wraps `allocation` as a host-accessible I/O region of `len` bytes starting at
    /// `allocation.block.addr`.
    ///
    /// Refuses `allocation.block.addr == 0`, `len == 0`, `len > allocation.block.bytes`, or a
    /// range that overflows the host address space, returning `allocation` untouched in
    /// `Err((allocation, err))`.
    ///
    /// # Safety
    ///
    /// The caller must guarantee:
    /// - `[allocation.block.addr, allocation.block.addr + len)` addresses host-accessible,
    ///   allocated, **initialized** memory valid for host reads and writes (for example, pinned
    ///   host memory from `cuda::PinnedHost` or `fake::FakePinnedHost`, not device VRAM);
    /// - the backing block is not freed or reused while this `HostAllocation` exists -- including
    ///   indefinitely if an I/O engine leaks this value on a broken ring;
    /// - nothing else reads or writes `[allocation.block.addr, allocation.block.addr + len)`
    ///   while this `HostAllocation` exists.
    pub unsafe fn from_allocation(
        allocation: Allocation,
        len: usize,
    ) -> Result<Self, (Allocation, IoLoanError)> {
        let addr = allocation.block.addr;
        let capacity = allocation.block.bytes;
        if let Err(err) = validate_region(addr, len, capacity) {
            return Err((allocation, err));
        }
        Ok(Self { allocation, len })
    }

    /// Unwraps and returns the inner [`Allocation`] without freeing it.
    pub fn into_inner(self) -> Allocation {
        self.allocation
    }

    /// Borrows the inner [`Allocation`].
    pub fn allocation(&self) -> &Allocation {
        &self.allocation
    }

    /// The host starting address of the I/O region.
    pub fn address(&self) -> u64 {
        self.allocation.block.addr
    }

    /// The length of the I/O region in bytes (always at least 1).
    pub fn len(&self) -> usize {
        self.len
    }

    /// Always `false`: empty loans are refused at construction.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Raw read pointer to the start of the region.
    pub fn as_ptr(&self) -> *const u8 {
        with_exposed_provenance(self.address() as usize)
    }

    /// Raw write pointer to the start of the region.
    pub fn as_mut_ptr(&mut self) -> *mut u8 {
        with_exposed_provenance_mut(self.address() as usize)
    }

    /// Borrows the region as an immutable byte slice.
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: `from_allocation` validated `addr != 0`, `1 <= len <= isize::MAX`, and no
        // address wraparound, and required `[addr, addr + len)` to be allocated, initialized,
        // host-readable, and exclusively owned by this `HostAllocation`.
        unsafe { slice::from_raw_parts(self.as_ptr(), self.len) }
    }

    /// Borrows the region as a mutable byte slice.
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: `from_allocation` validated `addr != 0`, `1 <= len <= isize::MAX`, and no
        // address wraparound, and required `[addr, addr + len)` to be allocated, initialized,
        // host-writable, and exclusively owned by this `HostAllocation`; `&mut self` guarantees
        // no aliasing borrows exist.
        unsafe { slice::from_raw_parts_mut(self.as_mut_ptr(), self.len) }
    }
}

// SAFETY:
// - `HostAllocation` is `Send + 'static` (`Allocation` is `Send + 'static` and `len` is `usize`).
// - `from_allocation` requires `[addr, addr + len)` to be host-accessible, allocated, initialized,
//   exclusively owned, and valid for reads and writes while this value exists (including if leaked).
// - Moving `HostAllocation` moves only `Block` (integers), `Claim`, and `len`; it neither moves
//   the host memory region nor retags it.
// - `len` and `allocation.block.addr` are immutable after construction.
unsafe impl IoMemory for HostAllocation {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        HostAllocation::as_mut_ptr(self)
    }

    fn len(&self) -> usize {
        self.len
    }
}
