//! Typed kernel arguments and launch geometry.

#[cfg(feature = "cuda")]
use std::ffi::c_void;
use std::ptr::{copy_nonoverlapping, from_ref, write_bytes};

use euhedral_hashing::hasher_api::hash_bytes_with_seed;

/// A value that can be a kernel argument.
///
/// # Safety
/// Plain data: `Copy`, no pointers into host memory the device cannot see, every byte initialized (no padding), and
/// the device's layout of the type equals Rust's (`#[repr(C)]` for structs).
pub unsafe trait KernelArg: Copy + Send + Sync + 'static {}

macro_rules! kernel_args {
    ($($t:ty),*) => { $(
        // SAFETY: a primitive number is plain data with the device's layout.
        unsafe impl KernelArg for $t {}
    )* };
}
kernel_args!(u8, u16, u32, u64, i8, i16, i32, i64, f32, f64, usize, isize);

// SAFETY: an array of plain data is plain data with the elements' layout.
unsafe impl<T: KernelArg, const N: usize> KernelArg for [T; N] {}

/// The most arguments one launch takes: a launch lists their addresses on the stack, so it allocates nothing.
pub const MAX_ARGS: usize = 64;

/// The largest alignment of a kernel argument (a `CUtensorMap` is aligned to 64 bytes). An argument aligned to `a` bytes is
/// placed at an offset that is a multiple of `a` in the storage; the storage itself is 16-byte aligned, and the driver reads
/// each argument through its pointer for its size, so the host address is no condition of a launch.
pub const MAX_ALIGN: usize = 64;

/// The arguments of one kernel launch: values packed in order, each at its own alignment.
///
/// Build with [`Args::new`] and [`arg`](Args::arg); a device address from `euhedral-memory`'s `Block::addr` goes in
/// through [`device`](Args::device).
///
/// **Reuse.** A lane keeps an `Args` for each launch it repeats and rewrites it in place: [`clear`](Args::clear) and
/// [`push`](Args::push) refill it (its storage is kept, so after the first launch nothing allocates), and
/// [`set`](Args::set) and [`set_device`](Args::set_device) change one argument of a launch whose shape stays. An
/// [`assign`](Args::assign) copies another value's arguments into this one's storage. Equality compares argument
/// layouts and bytes only, so a reused `Args` compares equal to a freshly built one with the same arguments.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// 16-byte aligned storage; slot offsets are byte offsets into it. Alignment padding bytes in `..used` are always zero.
    storage: Vec<u128>,
    /// (byte offset, size, alignment) per argument.
    slots: Vec<(u32, u16, u16)>,
    /// Bytes used.
    used: usize,
}

impl Args {
    pub fn new() -> Self {
        Self::default()
    }

    /// Appends `value`.
    ///
    /// # Panics
    /// If the type is aligned beyond 64 bytes or larger than 64 KiB: a misuse found when the arguments are built.
    #[must_use]
    pub fn arg<T: KernelArg>(mut self, value: T) -> Self {
        self.push(value);
        self
    }

    /// Appends a device address (from `euhedral_memory::Block::addr`).
    #[must_use]
    pub fn device(self, addr: u64) -> Self {
        self.arg(addr)
    }

    /// Appends `value` in place: the storage grows only past what it held before.
    ///
    /// # Panics
    /// As [`arg`](Self::arg).
    pub fn push<T: KernelArg>(&mut self, value: T) -> &mut Self {
        let (size, align) = (size_of::<T>(), align_of::<T>());
        assert!(
            align <= MAX_ALIGN,
            "a kernel argument is aligned to at most 64 bytes"
        );
        assert!(
            size <= usize::from(u16::MAX),
            "a kernel argument is under 64 KiB"
        );
        let offset = self.used.next_multiple_of(align);
        let end = offset + size;
        let needed = end.div_ceil(16);
        if needed > self.storage.len() {
            self.storage.resize(needed, 0);
        }
        let base = self.storage.as_mut_ptr().cast::<u8>();
        if offset > self.used {
            // SAFETY: `storage` holds at least `end >= offset` initialized bytes, so `self.used..offset` is in bounds
            // and disjoint from the argument slot `offset..end`.
            unsafe {
                write_bytes(base.add(self.used), 0, offset - self.used);
            }
        }
        // SAFETY: `storage` holds at least `end` bytes; the source is a live `T` of `size` bytes and the ranges
        // cannot overlap (the source is a local).
        unsafe {
            copy_nonoverlapping(from_ref(&value).cast::<u8>(), base.add(offset), size);
        }
        self.slots.push((offset as u32, size as u16, align as u16));
        self.used = end;
        self
    }

    /// Appends a device address in place.
    pub fn push_device(&mut self, addr: u64) -> &mut Self {
        self.push(addr)
    }

    /// Forgets the arguments and keeps the storage, ready to be filled again.
    pub fn clear(&mut self) {
        self.slots.clear();
        self.used = 0;
    }

    /// Replaces argument `index` with `value`, which must be of the type's size the slot was made with.
    ///
    /// `Err` (nothing changed) when the argument is absent or of another size.
    pub fn set<T: KernelArg>(&mut self, index: usize, value: T) -> Result<(), ArgMismatch> {
        let &(offset, size, _) = self.slots.get(index).ok_or(ArgMismatch)?;
        if usize::from(size) != size_of::<T>() {
            return Err(ArgMismatch);
        }
        // SAFETY: the slot holds `size_of::<T>()` bytes inside `storage`; the source is a live local.
        unsafe {
            std::ptr::copy_nonoverlapping(
                std::ptr::from_ref(&value).cast::<u8>(),
                self.storage.as_mut_ptr().cast::<u8>().add(offset as usize),
                size_of::<T>(),
            );
        }
        Ok(())
    }

    /// Replaces a device address argument.
    pub fn set_device(&mut self, index: usize, addr: u64) -> Result<(), ArgMismatch> {
        self.set(index, addr)
    }

    /// Makes this value equal to `other`, in this value's storage: nothing allocates once the storage has held as much.
    pub fn assign(&mut self, other: &Args) {
        let words = other.used.div_ceil(16);
        self.storage.clear();
        self.storage.extend_from_slice(&other.storage[..words]);
        self.slots.clear();
        self.slots.extend_from_slice(&other.slots);
        self.used = other.used;
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// The size in bytes of each argument, in order.
    pub fn sizes(&self) -> impl Iterator<Item = usize> + '_ {
        self.slots.iter().map(|&(_, size, _)| usize::from(size))
    }

    /// A hash of each argument's size and alignment: the same for different values, different for different types. It
    /// allocates nothing (up to [`MAX_ARGS`] arguments are listed on the stack).
    pub fn layout(&self) -> u64 {
        let mut bytes = [0u8; MAX_ARGS * 4];
        let mut used = 0;
        for &(_, size, align) in self.slots.iter().take(MAX_ARGS) {
            bytes[used..used + 2].copy_from_slice(&size.to_le_bytes());
            bytes[used + 2..used + 4].copy_from_slice(&align.to_le_bytes());
            used += 4;
        }
        let tail = self.slots.len().saturating_sub(MAX_ARGS) as u64;
        hash_bytes_with_seed(&bytes[..used], tail)
    }

    /// Packed argument bytes in layout order (`0..used`), with alignment padding zeroed.
    ///
    /// Returns an empty slice when no arguments have been pushed.
    pub fn bytes(&self) -> &[u8] {
        if self.used == 0 {
            return &[];
        }
        // SAFETY: `storage` holds at least `self.used` initialized bytes (padding gaps are zeroed
        // and each argument slot holds initialized `KernelArg` bytes); `storage.as_ptr()` is non-null.
        unsafe { std::slice::from_raw_parts(self.storage.as_ptr().cast::<u8>(), self.used) }
    }

    /// Argument `index` as a `T`; `None` when it is absent or its size is not `T`'s.
    pub fn read<T: KernelArg>(&self, index: usize) -> Option<T> {
        let &(offset, size, _) = self.slots.get(index)?;
        if usize::from(size) != size_of::<T>() {
            return None;
        }
        // SAFETY: the slot holds `size_of::<T>()` initialized bytes inside `storage`; any bit pattern is a valid
        // `KernelArg` value of that size by the trait's contract, and the read is unaligned-safe.
        Some(unsafe {
            std::ptr::read_unaligned(
                self.storage
                    .as_ptr()
                    .cast::<u8>()
                    .add(offset as usize)
                    .cast::<T>(),
            )
        })
    }

    /// One pointer per argument, into this value's storage, written to `out`: valid while this value is neither moved nor
    /// changed. The driver reads through them and never writes. Returns how many, or `None` for more than
    /// [`MAX_ARGS`].
    #[cfg(feature = "cuda")]
    pub(crate) fn pointers_into(&self, out: &mut [*mut c_void; MAX_ARGS]) -> Option<usize> {
        if self.slots.len() > MAX_ARGS {
            return None;
        }
        let base = self.storage.as_ptr().cast::<u8>();
        for (to, &(offset, _, _)) in out.iter_mut().zip(&self.slots) {
            // SAFETY: each offset is inside `storage`.
            *to = unsafe { base.add(offset as usize) }.cast_mut().cast();
        }
        Some(self.slots.len())
    }
}

impl PartialEq for Args {
    /// Equal when the arguments have the same layout and identical argument bytes.
    ///
    /// Alignment padding between arguments is always zeroed and stale storage past the arguments does not count, so a
    /// reused value compares equal to a freshly built one with the same arguments.
    fn eq(&self, other: &Self) -> bool {
        self.slots == other.slots && self.bytes() == other.bytes()
    }
}

impl Eq for Args {}

/// A [`set`](Args::set) of an argument that is not there or is of another size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgMismatch;

impl std::fmt::Display for ArgMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the argument is absent or of another size")
    }
}

impl std::error::Error for ArgMismatch {}

/// A grid or block extent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Dim3 {
    pub x: u32,
    pub y: u32,
    pub z: u32,
}

impl Dim3 {
    pub const fn x(x: u32) -> Self {
        Self { x, y: 1, z: 1 }
    }

    pub const fn new(x: u32, y: u32, z: u32) -> Self {
        Self { x, y, z }
    }
}

/// The geometry of one launch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Launch {
    pub grid: Dim3,
    pub block: Dim3,
    /// Dynamic shared memory per block, in bytes.
    pub shared_bytes: u32,
    /// A programmatic dependent launch: the kernel may start before the previous kernel on its stream has finished
    /// and waits for it itself (`griddepcontrol.wait`). Part of a recording's shape.
    pub programmatic: bool,
}

impl Launch {
    /// `ceil(n / block)` blocks (at least one) of `block` threads in x.
    pub fn linear(n: u32, block: u32) -> Self {
        Self {
            grid: Dim3::x(n.div_ceil(block.max(1)).max(1)),
            block: Dim3::x(block),
            shared_bytes: 0,
            programmatic: false,
        }
    }

    /// This launch as a programmatic dependent launch (or not).
    #[must_use]
    pub const fn programmatic(mut self, programmatic: bool) -> Self {
        self.programmatic = programmatic;
        self
    }
}

#[cfg(test)]
#[path = "../tests/unit/args.rs"]
mod tests;
