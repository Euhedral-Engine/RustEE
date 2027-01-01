//! Lock-free, chunked, generation-tagged operation slab for the io_uring transport.
//!
//! Each slot holds a single atomic state word and an `UnsafeCell<Option<T>>` operation record.
//! Chunks double from `min_chunk` up to `max_chunk` and never move or free while the slab lives,
//! so a slot's reference remains valid across concurrent growth.
//!
//! # State machine
//!
//! Each slot's 64-bit word packs:
//! - bits `0..2`: [`State`] (`Idle = 0`, `Issuing = 1`, `InFlight = 2`, `Busy = 3`)
//! - bit `2`: `CANCELLED` flag (set at most once per generation)
//! - bit `3`: `CANCEL_NEEDED` flag (set when `IORING_OP_ASYNC_CANCEL` must still be submitted)
//! - bit `4`: `CANCEL_ABORTED` flag (set when a raced cancel replaced the SQE with a `Nop`)
//! - bit `5`: `LINK_REAPED` flag (the linked timeout was reaped before the main CQE)
//! - bit `6`: `LINK_FAILED` (an invalid or expired link cannot be reissued)
//! - bits `7..32`: 25-bit `piece` counter
//! - bits `32..64`: 32-bit `generation` (incremented on every new operation in the slot)
//!
//! Ownership of `op` follows the state word strictly:
//! - `Idle`: vacant (`op` is `None`); exclusively owned by the thread that popped the slot from
//!   `alloc`. That thread writes `op`, builds the submission entry, drops its `&mut T`, and
//!   publishes `(Issuing, gen + 1)` with `Release`.
//! - `Issuing`: the submission entry is being bound and pushed to the kernel ring. Neither the
//!   issuer nor any canceller touches `op`. The issuer transitions `Issuing -> InFlight` in
//!   [`OpSlab::finish_issue`]; if `CANCELLED` became `true` while `Issuing`, `finish_issue` also
//!   sets `CANCEL_NEEDED` and returns `true` so the issuer submits or defers `IORING_OP_ASYNC_CANCEL`.
//! - `InFlight`: the entry is in the kernel. Nobody mutates `op`. A canceller that sets
//!   `CANCELLED | CANCEL_NEEDED` in `InFlight` receives [`CancelAction::OfferCancel`] and submits
//!   `IORING_OP_ASYNC_CANCEL` (or signals the ring to drain `CANCEL_NEEDED` slots).
//! - `Busy`: exclusively owned by the reaping thread after [`OpSlab::take_busy`] transitions
//!   `Issuing | InFlight -> Busy`. An interrupted slot may return to `Issuing` with
//!   the next piece and the same generation. When the operation ends, [`OpSlab::complete`] takes `op`,
//!   publishes `Idle` with `Release`, and returns the slot to the free queue.
//!
//! This module makes no system calls, so all of its tests run under Miri.

use std::cell::UnsafeCell;
use std::ptr::{null_mut, slice_from_raw_parts_mut};
use std::slice::{from_raw_parts, from_raw_parts_mut};
use std::sync::atomic::{AtomicPtr, AtomicU32, AtomicU64, Ordering};

use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};

/// Maximum operations in flight simultaneously on one ring (`2^20 - 1`).
///
/// Strictly less than `u32::MAX`, so [`pack_user_data`] can never collide with `IGNORED`
/// (`u64::MAX`).
pub(super) const MAX_OPS: u32 = (1 << 20) - 1;

/// Slot lifecycle state packed into the low 2 bits of [`Word`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum State {
    Idle = 0,
    Issuing = 1,
    InFlight = 2,
    Busy = 3,
}

impl State {
    fn from_bits(bits: u64) -> Self {
        match bits & STATE_MASK {
            0 => Self::Idle,
            1 => Self::Issuing,
            2 => Self::InFlight,
            _ => Self::Busy,
        }
    }
}

const STATE_MASK: u64 = 0b11;
const CANCELLED: u64 = 1 << 2;
const CANCEL_NEEDED: u64 = 1 << 3;
const CANCEL_ABORTED: u64 = 1 << 4;
const LINK_REAPED: u64 = 1 << 5;
const LINK_FAILED: u64 = 1 << 6;
const PIECE_SHIFT: u32 = 7;
const PIECE_BITS: u32 = 25;
const PIECE_VALUE_MASK: u32 = (1 << PIECE_BITS) - 1;
const PIECE_MASK: u64 = (PIECE_VALUE_MASK as u64) << PIECE_SHIFT;
const GENERATION_SHIFT: u32 = 32;

/// Packs a slot index and 32-bit generation into the 64-bit `io_uring` `user_data` token.
pub(super) fn pack_user_data(slot: u32, generation: u32) -> u64 {
    (u64::from(generation) << 32) | u64::from(slot)
}

/// Unpacks a `user_data` token into `(slot, generation)`.
pub(super) fn unpack_user_data(user_data: u64) -> (u32, u32) {
    (user_data as u32, (user_data >> 32) as u32)
}

/// Atomic state word of an [`OpCell`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Word(u64);

impl Word {
    fn idle(generation: u32) -> Self {
        Self((u64::from(generation) << GENERATION_SHIFT) | State::Idle as u64)
    }

    fn issuing(generation: u32) -> Self {
        Self((u64::from(generation) << GENERATION_SHIFT) | State::Issuing as u64)
    }

    fn state(self) -> State {
        State::from_bits(self.0)
    }

    fn cancelled(self) -> bool {
        self.0 & CANCELLED != 0
    }

    fn cancel_needed(self) -> bool {
        self.0 & CANCEL_NEEDED != 0
    }

    fn aborted_cancel(self) -> bool {
        self.0 & CANCEL_ABORTED != 0
    }

    fn piece(self) -> u32 {
        ((self.0 & PIECE_MASK) >> PIECE_SHIFT) as u32
    }

    fn generation(self) -> u32 {
        (self.0 >> GENERATION_SHIFT) as u32
    }

    fn with_state(self, state: State) -> Self {
        Self((self.0 & !STATE_MASK) | state as u64)
    }

    fn with_cancelled(self) -> Self {
        Self(self.0 | CANCELLED)
    }

    fn with_cancel_needed(self) -> Self {
        Self(self.0 | CANCEL_NEEDED)
    }

    fn without_cancel_needed(self) -> Self {
        Self(self.0 & !CANCEL_NEEDED)
    }

    fn with_aborted_cancel(self) -> Self {
        Self(self.0 | CANCEL_ABORTED)
    }
}

/// Outcome of [`OpSlab::request_cancel`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum CancelAction {
    /// The operation ended, the slot was reused, or cancellation was already requested.
    Nothing,
    /// `CANCELLED` was recorded while the slot was `Issuing` or `Busy`; the current state holder
    /// will either queue the cancel behind its piece or end the operation before resubmitting.
    Deferred,
    /// `CANCELLED | CANCEL_NEEDED` was recorded while the slot was `InFlight`; the caller must
    /// submit `IORING_OP_ASYNC_CANCEL` or mark the ring for cancel draining.
    OfferCancel,
}

/// One slot in [`OpSlab`]: its atomic state word and operation payload.
pub(super) struct OpCell<T> {
    word: AtomicU64,
    /// Published with the issuing word. The CQ reader cannot borrow the in-flight payload.
    deadline_ns: AtomicU64,
    op: UnsafeCell<Option<T>>,
}

// SAFETY: `op` is accessed only by the exclusive holder dictated by `word` (the allocator while
// `Idle` before publishing `Issuing`, and the reaper after `take_busy` moves the slot to `Busy`).
// `Acquire`/`Release` transitions on `word` establish happens-before between successive holders.
unsafe impl<T: Send> Sync for OpCell<T> {}

impl<T> OpCell<T> {
    fn new() -> Self {
        Self {
            word: AtomicU64::new(Word::idle(0).0),
            deadline_ns: AtomicU64::new(0),
            op: UnsafeCell::new(None),
        }
    }

    fn load(&self) -> Word {
        Word(self.word.load(Ordering::Acquire))
    }

    fn swap(&self, seen: Word, new: Word) -> bool {
        self.word
            .compare_exchange(seen.0, new.0, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    }

    pub(super) fn link_failed(&self) -> bool {
        self.load().0 & LINK_FAILED != 0
    }

    pub(super) fn link_reaped(&self) -> bool {
        self.load().0 & LINK_REAPED != 0
    }

    /// Whether cancellation has been requested for the active operation in this slot.
    pub(super) fn is_cancelled(&self) -> bool {
        self.load().cancelled()
    }

    /// Whether a raced cancellation replaced the operation's SQE with a `Nop` before submission.
    pub(super) fn is_aborted_cancel(&self) -> bool {
        self.load().aborted_cancel()
    }

    /// Grants scoped mutable access to the operation payload while the slot is in [`State::Busy`].
    ///
    /// # Safety
    /// The caller must hold exclusive ownership of this slot in [`State::Busy`] (via
    /// [`OpSlab::take_busy`]) and must not transition the slot state inside `f`.
    pub(super) unsafe fn with_op_mut<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        // SAFETY: caller holds exclusive `State::Busy` ownership of this slot; the mutable borrow
        // ends before `with_op_mut` returns.
        let op = unsafe { (*self.op.get()).as_mut() }.expect("busy slot holds an operation");
        f(op)
    }

    /// Transitions `(Issuing, expected_piece, expected_gen) -> InFlight`.
    ///
    /// Returns `true` if cancellation was requested while `Issuing`, setting `CANCEL_NEEDED` in
    /// the same CAS so the caller (or a subsequent cancel drainer) submits `IORING_OP_ASYNC_CANCEL`.
    pub(super) fn finish_issue(&self, expected_gen: u32, expected_piece: u32) -> bool {
        loop {
            let seen = self.load();
            if seen.generation() != expected_gen
                || seen.state() != State::Issuing
                || seen.piece() != expected_piece
            {
                return false;
            }
            let mut next = seen.with_state(State::InFlight);
            if seen.cancelled() {
                next = next.with_cancel_needed();
            }
            if self.swap(seen, next) {
                return seen.cancelled();
            }
        }
    }

    /// Transitions `Issuing -> InFlight` with `CANCELLED | CANCEL_ABORTED` when a raced cancel
    /// substituted a `Nop` before pushing the real SQE (so no `IORING_OP_ASYNC_CANCEL` is needed).
    fn mark_aborted_cancel(&self, expected_gen: u32) {
        loop {
            let seen = self.load();
            if seen.generation() != expected_gen || seen.state() != State::Issuing {
                return;
            }
            let next = seen
                .with_state(State::InFlight)
                .with_cancelled()
                .with_aborted_cancel()
                .without_cancel_needed();
            if self.swap(seen, next) {
                return;
            }
        }
    }

    /// Resets the slot word from `Busy` to `Idle`, preserving the generation for the next issue.
    fn release(&self) {
        let seen = self.load();
        debug_assert_eq!(seen.state(), State::Busy);
        self.word
            .store(Word::idle(seen.generation()).0, Ordering::Release);
    }
}

impl Word {
    fn with_piece(self, piece: u32) -> Self {
        let masked = u64::from(piece & PIECE_VALUE_MASK) << PIECE_SHIFT;
        Self((self.0 & !PIECE_MASK) | masked)
    }

    fn next_piece(self) -> Self {
        self.with_piece(self.piece().wrapping_add(1))
    }
}

impl<T> OpCell<T> {
    /// Transitions `Busy -> Issuing` for the next piece, incrementing the piece counter.
    ///
    /// Returns `Ok(next_piece)` when the slot is now `Issuing`, or `Err(())` if cancelled.
    pub(super) fn begin_resubmit(&self, expected_gen: u32) -> Result<u32, ()> {
        loop {
            let seen = self.load();
            debug_assert_eq!(seen.state(), State::Busy);
            debug_assert_eq!(seen.generation(), expected_gen);
            if seen.cancelled() {
                return Err(());
            }
            let next = Word(seen.0 & !(LINK_REAPED | LINK_FAILED))
                .next_piece()
                .with_state(State::Issuing);
            if self.swap(seen, next) {
                return Ok(next.piece());
            }
        }
    }
}

/// The main operation when its linked timeout is reaped by the single CQ reader.
pub(super) enum LinkState {
    Retired,
    InFlight(u64),
    Interrupted,
}

/// Immutable chunk doubling geometry derived once at slab construction.
#[derive(Clone, Copy, Debug)]
struct ChunkGeometry {
    min_chunk: u32,
    max_chunk: u32,
    growing_chunks: u32,
    grown: u32,
}

impl ChunkGeometry {
    fn new(min_chunk: u32, max_chunk: u32) -> Self {
        assert!(
            min_chunk.is_power_of_two(),
            "slab_min_chunk must be a power of two >= 1, got {min_chunk}"
        );
        assert!(
            max_chunk.is_power_of_two(),
            "slab_max_chunk must be a power of two >= 1, got {max_chunk}"
        );
        assert!(
            min_chunk <= max_chunk,
            "slab_min_chunk ({min_chunk}) must not exceed slab_max_chunk ({max_chunk})"
        );
        let growing_chunks = (max_chunk / min_chunk).trailing_zeros() + 1;
        let grown = u64::from(min_chunk)
            .saturating_mul((1u64 << growing_chunks) - 1)
            .min(u64::from(u32::MAX)) as u32;
        Self {
            min_chunk,
            max_chunk,
            growing_chunks,
            grown,
        }
    }

    /// First slot index of `chunk` and its length.
    fn span(self, chunk: usize) -> (u32, u32) {
        let chunk = chunk as u32;
        if chunk < self.growing_chunks {
            let start = (u64::from(self.min_chunk) * ((1u64 << chunk) - 1)) as u32;
            (start, self.min_chunk << chunk)
        } else {
            (
                self.grown + (chunk - self.growing_chunks) * self.max_chunk,
                self.max_chunk,
            )
        }
    }

    /// Chunk index and offset within that chunk for `slot`.
    fn locate(self, slot: u32) -> (usize, usize) {
        let chunk = if slot < self.grown {
            (slot / self.min_chunk + 1).ilog2() as usize
        } else {
            (self.growing_chunks + (slot - self.grown) / self.max_chunk) as usize
        };
        let (start, _) = self.span(chunk);
        (chunk, (slot - start) as usize)
    }
}

/// Lock-free chunked slab of in-flight operations for one ring.
pub(super) struct OpSlab<T> {
    chunks: Box<[AtomicPtr<OpCell<T>>]>,
    geometry: ChunkGeometry,
    made: AtomicU32,
    max: u32,
    freed: Producer<u32, Multi>,
    free: Consumer<u32, Multi>,
}

// SAFETY: chunks are accessed only through `OpCell<T>`, which is `Sync` when `T: Send`.
unsafe impl<T: Send> Sync for OpSlab<T> {}
// SAFETY: as above; the raw chunk pointers own their `OpCell<T>` allocations.
unsafe impl<T: Send> Send for OpSlab<T> {}

impl<T> OpSlab<T> {
    /// Creates an empty slab holding up to `max` concurrent operations (`1 <= max <= MAX_OPS`)
    /// whose chunks double from `min_chunk` up to `max_chunk`.
    pub(super) fn with_chunks(max: u32, min_chunk: u32, max_chunk: u32) -> Self {
        assert!(
            (1..=MAX_OPS).contains(&max),
            "OpSlab capacity must be in 1..={MAX_OPS}, got {max}"
        );
        let geometry = ChunkGeometry::new(min_chunk, max_chunk);
        let (last, _) = geometry.locate(max - 1);
        let queue: MpmcQueue<u32> = MpmcQueue::with_pool(256, 2);
        Self {
            chunks: (0..=last).map(|_| AtomicPtr::new(null_mut())).collect(),
            geometry,
            made: AtomicU32::new(0),
            max,
            freed: queue.producer(),
            free: queue.consumer(),
        }
    }

    /// Allocates an idle slot index, or returns `None` when all `max` slots are in use.
    pub(super) fn alloc(&self) -> Option<u32> {
        if let Some(slot) = self.free.poll() {
            return Some(slot);
        }
        let Ok(slot) = self
            .made
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                (n < self.max).then_some(n + 1)
            })
        else {
            return self.free.poll();
        };
        self.install(self.geometry.locate(slot).0);
        Some(slot)
    }

    /// Installs `chunk` if not yet present; a losing racer drops its temporary allocation.
    fn install(&self, chunk: usize) {
        let entry = &self.chunks[chunk];
        if !entry.load(Ordering::Acquire).is_null() {
            return;
        }
        let (_, len) = self.geometry.span(chunk);
        let cells: Box<[OpCell<T>]> = (0..len).map(|_| OpCell::new()).collect();
        let ptr = Box::into_raw(cells).cast::<OpCell<T>>();
        if entry
            .compare_exchange(null_mut(), ptr, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            // SAFETY: freshly allocated above with `len` elements and never published.
            drop(unsafe { Box::from_raw(slice_from_raw_parts_mut(ptr, len as usize)) });
        }
    }

    fn free(&self, slot: u32) {
        let queued = self.freed.offer(slot);
        debug_assert!(queued.is_ok(), "the unbounded free queue refused a slot");
    }

    fn cell(&self, slot: u32) -> Option<&OpCell<T>> {
        if slot >= self.max {
            return None;
        }
        let (chunk, at) = self.geometry.locate(slot);
        let base = self.chunks[chunk].load(Ordering::Acquire);
        if base.is_null() {
            return None;
        }
        // SAFETY: the chunk has `geometry.span(chunk).1` cells, `at` is within bounds, and chunks
        // are never freed while `self` is alive.
        Some(unsafe { &*base.add(at) })
    }

    /// The SQ owner sets this before publishing a linked operation. Rearms keep the same limit.
    pub(super) fn set_deadline(&self, slot: u32, deadline_ns: u64) {
        self.cell(slot)
            .expect("allocated slot")
            .deadline_ns
            .store(deadline_ns, Ordering::Relaxed);
    }

    /// Populates an idle slot returned by [`alloc`](Self::alloc), builds its submission entry
    /// via `build`, and publishes the slot in [`State::Issuing`].
    ///
    /// Returns `(user_data, generation, piece, built_item)`.
    pub(super) fn open<R>(
        &self,
        slot: u32,
        op: T,
        build: impl FnOnce(u64, &mut T) -> R,
    ) -> (u64, u32, u32, R) {
        let cell = self.cell(slot).expect("allocated slot has a chunk");
        let old = cell.load();
        debug_assert_eq!(old.state(), State::Idle);
        let generation = old.generation().wrapping_add(1);
        let user_data = pack_user_data(slot, generation);
        // SAFETY: `slot` was exclusively obtained from `alloc` and is in `State::Idle`, so no
        // other thread accesses `cell.op`. The `&mut T` borrow ends before the `Release` store.
        let built = unsafe {
            let slot_op = &mut *cell.op.get();
            debug_assert!(slot_op.is_none());
            *slot_op = Some(op);
            build(user_data, slot_op.as_mut().expect("just stored"))
        };
        cell.word
            .store(Word::issuing(generation).0, Ordering::Release);
        (user_data, generation, 0, built)
    }

    /// Completes the `Issuing -> InFlight` transition after pushing the SQE.
    ///
    /// Returns `true` if cancellation arrived while `Issuing` (with `CANCEL_NEEDED` now set).
    pub(super) fn finish_issue(&self, slot: u32, generation: u32, piece: u32) -> bool {
        let cell = self.cell(slot).expect("issued slot has a chunk");
        cell.finish_issue(generation, piece)
    }

    /// Marks an `Issuing` slot as `InFlight | CANCELLED | CANCEL_ABORTED` when a raced cancel
    /// substituted a `Nop` before pushing the real SQE.
    pub(super) fn mark_aborted_cancel(&self, slot: u32, generation: u32) {
        let cell = self.cell(slot).expect("issued slot has a chunk");
        cell.mark_aborted_cancel(generation);
    }

    /// Claims an active slot (`Issuing` or `InFlight`) matching `user_data` for reaping, moving it
    /// to [`State::Busy`]. Returns `None` for a stray, ended, or already-busy token.
    pub(super) fn take_busy(&self, user_data: u64) -> Option<(u32, u32, &OpCell<T>)> {
        let (slot, expected_gen) = unpack_user_data(user_data);
        let cell = self.cell(slot)?;
        loop {
            let seen = cell.load();
            if seen.generation() != expected_gen
                || !matches!(seen.state(), State::Issuing | State::InFlight)
            {
                return None;
            }
            if cell.swap(seen, seen.with_state(State::Busy)) {
                return Some((slot, expected_gen, cell));
            }
        }
    }

    /// Only the CQ reader transitions ownership on completion. Keep both CQ credits for
    /// an interrupted pair until its second completion, in either order.
    pub(super) fn reap_link(&self, user_data: u64, interrupted: bool) -> LinkState {
        let (slot, generation) = unpack_user_data(user_data);
        let Some(cell) = self.cell(slot) else {
            return LinkState::Retired;
        };
        loop {
            let seen = cell.load();
            if seen.generation() != generation || seen.state() == State::Idle {
                return LinkState::Retired;
            }
            let flags = if interrupted {
                LINK_REAPED
            } else {
                LINK_REAPED | LINK_FAILED
            };
            if cell.swap(seen, Word(seen.0 | flags)) {
                return if seen.state() == State::Busy {
                    LinkState::Interrupted
                } else {
                    LinkState::InFlight(cell.deadline_ns.load(Ordering::Relaxed))
                };
            }
        }
    }

    /// Returns the interrupted slot retained by this ring's single CQ reader.
    pub(super) fn interrupted(&self, user_data: u64) -> &OpCell<T> {
        let (slot, generation) = unpack_user_data(user_data);
        let cell = self.cell(slot).expect("interrupted slot is allocated");
        let seen = cell.load();
        assert_eq!(seen.generation(), generation);
        assert_eq!(seen.state(), State::Busy);
        cell
    }

    /// Takes the operation out of a `Busy` slot, transitions it to `Idle`, and recycles `slot`.
    pub(super) fn complete(&self, slot: u32, cell: &OpCell<T>) -> T {
        debug_assert_eq!(cell.load().state(), State::Busy);
        // SAFETY: caller holds exclusive `State::Busy` ownership of `cell`.
        let op = unsafe { (*cell.op.get()).take() }.expect("busy slot holds an operation");
        cell.release();
        self.free(slot);
        op
    }

    /// Records a cancellation request for `user_data` from any thread without blocking.
    ///
    /// Sets `CANCELLED | CANCEL_NEEDED` when `InFlight` (returning `OfferCancel`), or `CANCELLED`
    /// when `Issuing`/`Busy` (returning `Deferred`).
    pub(super) fn request_cancel(&self, user_data: u64) -> CancelAction {
        let (slot, expected_gen) = unpack_user_data(user_data);
        let Some(cell) = self.cell(slot) else {
            return CancelAction::Nothing;
        };
        loop {
            let seen = cell.load();
            if seen.state() == State::Idle || seen.generation() != expected_gen || seen.cancelled()
            {
                return CancelAction::Nothing;
            }
            let next = if seen.state() == State::InFlight {
                seen.with_cancelled().with_cancel_needed()
            } else {
                seen.with_cancelled()
            };
            if cell.swap(seen, next) {
                return if seen.state() == State::InFlight {
                    CancelAction::OfferCancel
                } else {
                    CancelAction::Deferred
                };
            }
        }
    }

    /// Atomically clears `CANCEL_NEEDED` on `user_data` if it is still `InFlight` at the matching
    /// generation. Returns `true` when this caller won the right to submit `IORING_OP_ASYNC_CANCEL`.
    pub(super) fn clear_cancel_needed(&self, user_data: u64) -> bool {
        let (slot, expected_gen) = unpack_user_data(user_data);
        let Some(cell) = self.cell(slot) else {
            return false;
        };
        loop {
            let seen = cell.load();
            if seen.state() != State::InFlight
                || seen.generation() != expected_gen
                || !seen.cancel_needed()
            {
                return false;
            }
            if cell.swap(seen, seen.without_cancel_needed()) {
                return true;
            }
        }
    }

    /// Scans allocated slots for `InFlight` entries with `CANCEL_NEEDED` set.
    ///
    /// Calls `has_room()` before clearing each slot's bit; if `has_room()` returns `false`, stops
    /// immediately without clearing that slot and returns `true` (indicating pending cancels
    /// remain). Otherwise atomically clears `CANCEL_NEEDED` and invokes `on_cancel(user_data)`.
    pub(super) fn drain_cancel_needed<C>(
        &self,
        ctx: &mut C,
        mut has_room: impl FnMut(&C) -> bool,
        mut on_cancel: impl FnMut(&mut C, u64),
    ) -> bool {
        let made = self.made.load(Ordering::Acquire);
        if made == 0 {
            return false;
        }
        for (chunk, entry) in self.chunks.iter().enumerate() {
            let (start, len) = self.geometry.span(chunk);
            if start >= made {
                break;
            }
            let base = entry.load(Ordering::Acquire);
            if base.is_null() {
                continue;
            }
            let active_len = (made - start).min(len) as usize;
            // SAFETY: chunk holds `len >= active_len` initialized `OpCell<T>` elements and is
            // never freed while `self` is alive.
            let cells = unsafe { from_raw_parts(base, active_len) };
            for (offset, cell) in cells.iter().enumerate() {
                loop {
                    let seen = cell.load();
                    if seen.state() != State::InFlight || !seen.cancel_needed() {
                        break;
                    }
                    if !has_room(ctx) {
                        return true;
                    }
                    if cell.swap(seen, seen.without_cancel_needed()) {
                        let slot = start + offset as u32;
                        on_cancel(ctx, pack_user_data(slot, seen.generation()));
                        break;
                    }
                }
            }
        }
        false
    }
}

impl<T> Drop for OpSlab<T> {
    fn drop(&mut self) {
        for (chunk, entry) in self.chunks.iter().enumerate() {
            let base = entry.load(Ordering::Acquire);
            if base.is_null() {
                continue;
            }
            let (_, len) = self.geometry.span(chunk);
            // SAFETY: `&mut self` grants exclusive access to the `len` cells in this chunk.
            let cells = unsafe { from_raw_parts_mut(base, len as usize) };
            // The kernel may still read or write inline descriptors (`msghdr`, `iovec`) and
            // heap-owned buffers of operations still in flight while the ring tears down: free
            // only chunks whose cells are all idle, and leak any chunk with an active cell.
            if cells.iter().all(|cell| cell.load().state() == State::Idle) {
                // SAFETY: allocated by `Box::into_raw` as a slice of `len` cells, all idle.
                drop(unsafe { Box::from_raw(slice_from_raw_parts_mut(base, len as usize)) });
            }
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/uring/ops.rs"]
mod tests;
