//! Lock-free, chunked, generation-tagged operation slab for the io_uring engine.
//!
//! Each slot holds a single atomic state word and an `UnsafeCell<Option<T>>` operation record.
//! Chunks double from [`FIRST_CHUNK`] up to [`LARGEST_CHUNK`] and never move or free while the
//! slab lives, so a slot's reference remains valid across concurrent growth.
//!
//! # State machine
//!
//! Each slot's 64-bit word packs:
//! - bits `0..2`: [`State`] (`Idle = 0`, `Issuing = 1`, `InFlight = 2`, `Busy = 3`)
//! - bit `2`: `CANCELLED` flag (set at most once per generation)
//! - bits `3..32`: 29-bit `piece` counter (incremented on every short-piece resubmit)
//! - bits `32..64`: 32-bit `generation` (incremented on every new operation in the slot)
//!
//! Ownership of `op` follows the state word strictly:
//! - `Idle`: vacant (`op` is `None`); exclusively owned by the thread that popped the slot from
//!   `alloc`. That thread writes `op`, builds the first submission item, drops its `&mut T`, and
//!   publishes `(Issuing, cancelled=false, piece=0, gen+1)` with `Release`.
//! - `Issuing`: the submission item has been built and is being offered to the ring's incoming
//!   queue. Neither the issuer nor any canceller touches `op`. The issuer transitions
//!   `(Issuing, c, piece, gen) -> (InFlight, c, piece, gen)` in [`OpSlab::finish_issue`]; if `c`
//!   became `true` while `Issuing`, the issuer offers `Cancel(user_data)` immediately behind the
//!   piece so the cancel can never overtake it. If a completion already arrived and moved the slot
//!   out of `(Issuing, piece, gen)`, `finish_issue` sees the changed state/piece/generation and
//!   does nothing.
//! - `InFlight`: the piece has been offered (and may be in the backlog or kernel). Nobody mutates
//!   `op`. A canceller that sets `CANCELLED` in `InFlight` receives [`CancelAction::OfferCancel`]
//!   and queues `Cancel(user_data)` strictly after the piece.
//! - `Busy`: exclusively owned by the reaping thread after [`OpSlab::take_busy`] transitions
//!   `Issuing | InFlight -> Busy`. Before resubmitting a short piece, the reaper builds the next
//!   item, drops `&mut T`, and calls [`OpCell::begin_resubmit`] (`Busy -> Issuing`, `piece + 1`,
//!   failing if `CANCELLED` was set). When the operation ends, [`OpSlab::complete`] takes `op`,
//!   publishes `Idle` with `Release`, and returns the slot to the free queue.
//!
//! This module makes no system calls, so all of its tests run under Miri.

use std::cell::UnsafeCell;
use std::ptr::{null_mut, slice_from_raw_parts_mut};
use std::slice::from_raw_parts_mut;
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
const PIECE_SHIFT: u32 = 3;
const PIECE_BITS: u32 = 29;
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

/// Slot index component of a `user_data` token.
pub(super) fn slot_of(user_data: u64) -> u32 {
    user_data as u32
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

    fn with_piece(self, piece: u32) -> Self {
        let masked = u64::from(piece & PIECE_VALUE_MASK) << PIECE_SHIFT;
        Self((self.0 & !PIECE_MASK) | masked)
    }

    fn next_piece(self) -> Self {
        self.with_piece(self.piece().wrapping_add(1))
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
    /// `CANCELLED` was recorded while the slot was `InFlight`; the caller must offer
    /// `Item::Cancel(user_data)` and flush the ring.
    OfferCancel,
}

/// One slot in [`OpSlab`]: its atomic state word and operation payload.
pub(super) struct OpCell<T> {
    word: AtomicU64,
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

    /// Whether cancellation has been requested for the active operation in this slot.
    pub(super) fn is_cancelled(&self) -> bool {
        self.load().cancelled()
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

    /// Transitions `Busy -> Issuing` for the next piece of a short read, write, or send,
    /// incrementing the piece counter.
    ///
    /// Returns `Ok(next_piece)` when the slot is now `Issuing` and the caller must offer the
    /// prepared item and then call [`finish_issue`](Self::finish_issue). Returns `Err(())` if
    /// cancellation was requested before the transition; the slot remains `Busy` so the caller can
    /// complete it as cancelled.
    pub(super) fn begin_resubmit(&self, expected_gen: u32) -> Result<u32, ()> {
        loop {
            let seen = self.load();
            debug_assert_eq!(seen.state(), State::Busy);
            debug_assert_eq!(seen.generation(), expected_gen);
            if seen.cancelled() {
                return Err(());
            }
            let next = seen.next_piece().with_state(State::Issuing);
            if self.swap(seen, next) {
                return Ok(next.piece());
            }
        }
    }

    /// Transitions `(Issuing, expected_piece, expected_gen) -> InFlight` after the piece has been
    /// offered to the ring's incoming queue.
    ///
    /// Returns `true` if cancellation was requested while this piece was `Issuing`, in which case
    /// the caller must immediately offer `Cancel(user_data)` behind the piece. Returns `false` if
    /// not cancelled or if the piece was already reaped before `finish_issue` ran.
    pub(super) fn finish_issue(&self, expected_gen: u32, expected_piece: u32) -> bool {
        loop {
            let seen = self.load();
            if seen.generation() != expected_gen
                || seen.state() != State::Issuing
                || seen.piece() != expected_piece
            {
                return false;
            }
            if self.swap(seen, seen.with_state(State::InFlight)) {
                return seen.cancelled();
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

/// Slots in the first chunk (chunks double up to [`LARGEST_CHUNK`]).
const FIRST_CHUNK: u32 = 64;
const LARGEST_CHUNK: u32 = 4096;
/// Chunks that double: 64, 128, 256, 512, 1024, 2048, 4096.
const GROWING_CHUNKS: u32 = 7;
/// Total slots across the growing chunks.
const GROWN: u32 = FIRST_CHUNK * ((1 << GROWING_CHUNKS) - 1);

/// First slot index of `chunk` and its length.
fn chunk_span(chunk: usize) -> (u32, u32) {
    let chunk = chunk as u32;
    if chunk < GROWING_CHUNKS {
        (FIRST_CHUNK * ((1 << chunk) - 1), FIRST_CHUNK << chunk)
    } else {
        (
            GROWN + (chunk - GROWING_CHUNKS) * LARGEST_CHUNK,
            LARGEST_CHUNK,
        )
    }
}

/// Chunk index and offset within that chunk for `slot`.
fn locate(slot: u32) -> (usize, usize) {
    let chunk = if slot < GROWN {
        (slot / FIRST_CHUNK + 1).ilog2() as usize
    } else {
        (GROWING_CHUNKS + (slot - GROWN) / LARGEST_CHUNK) as usize
    };
    let (start, _) = chunk_span(chunk);
    (chunk, (slot - start) as usize)
}

/// Lock-free chunked slab of in-flight operations for one ring.
pub(super) struct OpSlab<T> {
    chunks: Box<[AtomicPtr<OpCell<T>>]>,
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
    /// Creates an empty slab holding up to `max` concurrent operations (`1 <= max <= MAX_OPS`).
    pub(super) fn new(max: u32) -> Self {
        assert!(
            (1..=MAX_OPS).contains(&max),
            "OpSlab capacity must be in 1..={MAX_OPS}, got {max}"
        );
        let (last, _) = locate(max - 1);
        let queue: MpmcQueue<u32> = MpmcQueue::with_pool(256, 2);
        Self {
            chunks: (0..=last).map(|_| AtomicPtr::new(null_mut())).collect(),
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
        self.install(locate(slot).0);
        Some(slot)
    }

    /// Installs `chunk` if not yet present; a losing racer drops its temporary allocation.
    fn install(&self, chunk: usize) {
        let entry = &self.chunks[chunk];
        if !entry.load(Ordering::Acquire).is_null() {
            return;
        }
        let (_, len) = chunk_span(chunk);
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
        let (chunk, at) = locate(slot);
        let base = self.chunks[chunk].load(Ordering::Acquire);
        if base.is_null() {
            return None;
        }
        // SAFETY: the chunk has `chunk_span(chunk).1` cells, `at` is within bounds, and chunks
        // are never freed while `self` is alive.
        Some(unsafe { &*base.add(at) })
    }

    /// Populates an idle slot returned by [`alloc`](Self::alloc), builds its first submission item
    /// via `build`, and publishes the slot in [`State::Issuing`].
    ///
    /// Returns `(user_data, generation, piece, built_item)`. The caller must offer `built_item`
    /// and then call [`finish_issue`](Self::finish_issue).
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

    /// Completes the `Issuing -> InFlight` transition after the piece has been offered.
    ///
    /// Returns `true` if cancellation arrived while `Issuing`, requiring the caller to offer
    /// `Item::Cancel(user_data)` immediately after the piece.
    pub(super) fn finish_issue(&self, slot: u32, generation: u32, piece: u32) -> bool {
        let cell = self.cell(slot).expect("issued slot has a chunk");
        cell.finish_issue(generation, piece)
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

    /// Takes the operation out of a `Busy` slot, transitions it to `Idle`, and recycles `slot`.
    pub(super) fn complete(&self, slot: u32, cell: &OpCell<T>) -> T {
        debug_assert_eq!(cell.load().state(), State::Busy);
        // SAFETY: caller holds exclusive `State::Busy` ownership of `cell`.
        let op = unsafe { (*cell.op.get()).take() }.expect("busy slot holds an operation");
        cell.release();
        self.free(slot);
        op
    }

    /// Visits every active (non-idle) operation mutably during exclusive teardown, passing its
    /// packed `(slot, generation)` `user_data` token and payload.
    pub(super) fn for_each_active_mut(&mut self, mut f: impl FnMut(u64, &mut T)) {
        for (chunk, entry) in self.chunks.iter().enumerate() {
            let base = entry.load(Ordering::Acquire);
            if base.is_null() {
                continue;
            }
            let (start, len) = chunk_span(chunk);
            // SAFETY: `&mut self` grants exclusive access to all `len` cells in this chunk.
            let cells = unsafe { from_raw_parts_mut(base, len as usize) };
            for (offset, cell) in cells.iter_mut().enumerate() {
                let word = cell.load();
                if word.state() != State::Idle
                    && let Some(op) = cell.op.get_mut().as_mut()
                {
                    let slot = start + offset as u32;
                    f(pack_user_data(slot, word.generation()), op);
                }
            }
        }
    }

    /// Records a cancellation request for `user_data` from any thread without blocking.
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
            if cell.swap(seen, seen.with_cancelled()) {
                return if seen.state() == State::InFlight {
                    CancelAction::OfferCancel
                } else {
                    CancelAction::Deferred
                };
            }
        }
    }
}

impl<T> Drop for OpSlab<T> {
    fn drop(&mut self) {
        for (chunk, entry) in self.chunks.iter().enumerate() {
            let base = entry.load(Ordering::Acquire);
            if base.is_null() {
                continue;
            }
            let (_, len) = chunk_span(chunk);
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
mod tests {
    use std::collections::HashSet;
    use std::mem::forget;
    use std::sync::atomic::{AtomicBool, AtomicUsize};
    use std::thread;

    use super::*;

    const TEST_IGNORED: u64 = u64::MAX;

    #[test]
    fn word_state_discriminants_and_fields_round_trip() {
        for (bits, expected) in [
            (0u64, State::Idle),
            (1u64, State::Issuing),
            (2u64, State::InFlight),
            (3u64, State::Busy),
        ] {
            assert_eq!(expected as u8 as u64, bits);
            assert_eq!(State::from_bits(bits), expected);
            let w = Word::idle(0xDEAD_BEEF)
                .with_state(expected)
                .with_piece(0x0123_4567)
                .with_cancelled();
            assert_eq!(w.state(), expected);
            assert!(w.cancelled());
            assert_eq!(w.piece(), 0x0123_4567);
            assert_eq!(w.generation(), 0xDEAD_BEEF);
        }

        // Piece counter wraps cleanly within 29 bits without touching state, cancelled, or gen.
        let max_piece = Word::issuing(0xABCD_1234)
            .with_piece(PIECE_VALUE_MASK)
            .with_cancelled();
        let wrapped = max_piece.next_piece();
        assert_eq!(wrapped.piece(), 0);
        assert_eq!(wrapped.state(), State::Issuing);
        assert!(wrapped.cancelled());
        assert_eq!(wrapped.generation(), 0xABCD_1234);

        // Packing and unpacking preserve slot and generation and never collide with IGNORED.
        let token = pack_user_data(MAX_OPS - 1, u32::MAX);
        assert_ne!(token, TEST_IGNORED);
        assert_eq!(unpack_user_data(token), (MAX_OPS - 1, u32::MAX));
        assert_eq!(slot_of(token), MAX_OPS - 1);
    }

    #[test]
    fn chunk_geometry_covers_slots_contiguously() {
        let mut expected_start = 0;
        for chunk in 0..12 {
            let (start, len) = chunk_span(chunk);
            assert_eq!(start, expected_start);
            assert_eq!(locate(start), (chunk, 0));
            assert_eq!(locate(start + len - 1), (chunk, len as usize - 1));
            expected_start += len;
        }
    }

    #[test]
    fn alloc_reuse_bumps_generation_and_stale_tokens_are_ignored() {
        let slab: OpSlab<u64> = OpSlab::new(4);
        let slot = slab.alloc().unwrap();
        let (ud1, gen1, piece0, built) = slab.open(slot, 100, |ud, op| (*op, ud));
        assert_eq!(built, (100, ud1));
        assert!(!slab.finish_issue(slot, gen1, piece0));
        assert_eq!(slab.request_cancel(ud1), CancelAction::OfferCancel);
        assert_eq!(
            slab.request_cancel(ud1),
            CancelAction::Nothing,
            "second cancel is idempotent"
        );
        let (taken_slot, taken_gen, cell) = slab.take_busy(ud1).unwrap();
        assert_eq!((taken_slot, taken_gen), (slot, gen1));
        assert!(cell.is_cancelled());
        assert_eq!(slab.complete(taken_slot, cell), 100);

        // Ended operation ignores both cancel and stray completion.
        assert_eq!(slab.request_cancel(ud1), CancelAction::Nothing);
        assert!(slab.take_busy(ud1).is_none());

        // Reusing the same slot bumps generation; stale token still fails.
        let slot2 = slab.alloc().unwrap();
        assert_eq!(slot2, slot);
        let (ud2, gen2, piece2, _) = slab.open(slot2, 200, |_, _| ());
        assert_eq!(gen2, gen1.wrapping_add(1));
        assert!(!slab.finish_issue(slot2, gen2, piece2));
        assert_eq!(slab.request_cancel(ud1), CancelAction::Nothing);
        assert!(slab.take_busy(ud1).is_none());
        let (s, _, c) = slab.take_busy(ud2).unwrap();
        assert_eq!(slab.complete(s, c), 200);
    }

    #[test]
    fn cancel_during_issuing_defers_and_stale_finish_issue_does_not_clobber_next_piece() {
        let slab: OpSlab<u64> = OpSlab::new(8);
        let slot = slab.alloc().unwrap();
        let (ud, generation, piece0, _) = slab.open(slot, 7, |_, _| ());

        // Cancel while Issuing records CANCELLED and defers offering to finish_issue.
        assert_eq!(slab.request_cancel(ud), CancelAction::Deferred);
        assert_eq!(slab.request_cancel(ud), CancelAction::Nothing);
        assert!(
            slab.finish_issue(slot, generation, piece0),
            "finish_issue observes deferred cancel"
        );
        let (s, _, c) = slab.take_busy(ud).unwrap();
        assert!(c.is_cancelled());
        assert_eq!(slab.complete(s, c), 7);

        // Completion arrives before finish_issue (Issuing -> Busy -> resubmit piece 1):
        // the delayed finish_issue(generation, 0) must not advance piece 1 to InFlight.
        let slot = slab.alloc().unwrap();
        let (ud, generation, piece0, _) = slab.open(slot, 9, |_, _| ());
        let (s, g, c) = slab.take_busy(ud).expect("reap may take Issuing slot");
        assert_eq!((s, g), (slot, generation));
        let piece1 = c.begin_resubmit(g).expect("not cancelled");
        assert_eq!(piece1, 1);

        // Stale finish_issue from piece 0 must be a no-op.
        assert!(!slab.finish_issue(slot, generation, piece0));
        // Cancel now sees piece 1 still in Issuing (not prematurely InFlight!).
        assert_eq!(slab.request_cancel(ud), CancelAction::Deferred);
        // Piece 1's own finish_issue observes the deferred cancel and transitions to InFlight.
        assert!(c.finish_issue(generation, piece1));

        let (s, _, c) = slab.take_busy(ud).unwrap();
        assert_eq!(slab.complete(s, c), 9);
    }

    #[test]
    fn cancel_during_busy_prevents_resubmit() {
        let slab: OpSlab<u64> = OpSlab::new(8);
        let slot = slab.alloc().unwrap();
        let (ud, generation, piece0, _) = slab.open(slot, 42, |_, _| ());
        assert!(!slab.finish_issue(slot, generation, piece0));

        let (s, g, c) = slab.take_busy(ud).unwrap();
        // Cancel arrives while Busy.
        assert_eq!(slab.request_cancel(ud), CancelAction::Deferred);
        // Short-piece resubmit refuses and leaves slot Busy for immediate cancellation end.
        assert_eq!(c.begin_resubmit(g), Err(()));
        assert!(c.is_cancelled());
        assert_eq!(slab.complete(s, c), 42);
    }

    #[test]
    fn full_slab_returns_none_until_a_slot_is_completed() {
        let slab: OpSlab<u32> = OpSlab::new(2);
        let s0 = slab.alloc().unwrap();
        let s1 = slab.alloc().unwrap();
        assert_eq!(slab.alloc(), None);

        let (ud0, gen0, p0, _) = slab.open(s0, 10, |_, _| ());
        let (ud1, gen1, p1, _) = slab.open(s1, 20, |_, _| ());
        slab.finish_issue(s0, gen0, p0);
        slab.finish_issue(s1, gen1, p1);

        let (s, _, c) = slab.take_busy(ud0).unwrap();
        assert_eq!(slab.complete(s, c), 10);

        let s2 = slab.alloc().expect("freed slot recycled");
        assert_eq!(s2, s0);
        let (ud2, gen2, p2, _) = slab.open(s2, 30, |_, _| ());
        slab.finish_issue(s2, gen2, p2);

        let (s, _, c) = slab.take_busy(ud1).unwrap();
        assert_eq!(slab.complete(s, c), 20);
        let (s, _, c) = slab.take_busy(ud2).unwrap();
        assert_eq!(slab.complete(s, c), 30);
    }

    #[test]
    fn concurrent_submit_reap_resubmit_and_cancel_linearizes_every_op() {
        struct StopOnDrop<'a>(&'a AtomicBool);
        impl Drop for StopOnDrop<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
            }
        }

        struct SimOp {
            id: usize,
            pieces_left: usize,
        }

        let ops_count = if cfg!(miri) { 24 } else { 400 };
        let slab: OpSlab<SimOp> = OpSlab::new(if cfg!(miri) { 16 } else { 64 });
        let submitted_q: MpmcQueue<u64> = MpmcQueue::with_pool(32, 2);
        let to_cancel_q: MpmcQueue<(usize, u64)> = MpmcQueue::with_pool(32, 2);
        let sub_tx = submitted_q.producer();
        let sub_rx = submitted_q.consumer();
        let cancel_tx = to_cancel_q.producer();
        let cancel_rx = to_cancel_q.consumer();

        let done_reaping = AtomicBool::new(false);
        let abort = AtomicBool::new(false);
        let cancel_offers: Vec<AtomicUsize> = (0..ops_count).map(|_| AtomicUsize::new(0)).collect();

        let completed_ids = thread::scope(|scope| {
            let submitter = scope.spawn(|| {
                let mut abort_guard = Some(StopOnDrop(&abort));
                for (id, cancel_count) in cancel_offers.iter().enumerate() {
                    let slot = loop {
                        if abort.load(Ordering::Acquire) {
                            return;
                        }
                        if let Some(slot) = slab.alloc() {
                            break slot;
                        }
                        thread::yield_now();
                    };
                    let pieces_left = (id % 3) + 1;
                    let (ud, generation, piece, _) =
                        slab.open(slot, SimOp { id, pieces_left }, |_, _| ());
                    let _ = sub_tx.offer(ud);
                    if id % 2 == 0 {
                        let _ = cancel_tx.offer((id, ud));
                    }
                    if slab.finish_issue(slot, generation, piece) {
                        cancel_count.fetch_add(1, Ordering::Relaxed);
                    }
                }
                if let Some(guard) = abort_guard.take() {
                    forget(guard);
                }
            });

            let canceller = scope.spawn(|| {
                let mut abort_guard = Some(StopOnDrop(&abort));
                loop {
                    if abort.load(Ordering::Acquire) {
                        return;
                    }
                    if let Some((id, ud)) = cancel_rx.poll() {
                        if slab.request_cancel(ud) == CancelAction::OfferCancel {
                            cancel_offers[id].fetch_add(1, Ordering::Relaxed);
                        }
                        continue;
                    }
                    if done_reaping.load(Ordering::Acquire) {
                        break;
                    }
                    thread::yield_now();
                }
                if let Some(guard) = abort_guard.take() {
                    forget(guard);
                }
            });

            let reaper = scope.spawn(|| {
                let _stop = StopOnDrop(&done_reaping);
                let mut abort_guard = Some(StopOnDrop(&abort));
                let mut completed = Vec::with_capacity(ops_count);
                while completed.len() < ops_count {
                    assert!(
                        !abort.load(Ordering::Acquire),
                        "a peer thread aborted before reaping finished"
                    );
                    let Some(ud) = sub_rx.poll() else {
                        thread::yield_now();
                        continue;
                    };
                    let Some((slot, generation, cell)) = slab.take_busy(ud) else {
                        panic!("expected active slot for {ud:#x}");
                    };
                    // SAFETY: exclusive `Busy` ownership from `take_busy`; closure does not change
                    // slot state.
                    let (resubmit, op_id) = unsafe {
                        cell.with_op_mut(|op| {
                            op.pieces_left -= 1;
                            (op.pieces_left > 0 && !cell.is_cancelled(), op.id)
                        })
                    };
                    if resubmit {
                        match cell.begin_resubmit(generation) {
                            Ok(next_piece) => {
                                let _ = sub_tx.offer(ud);
                                if cell.finish_issue(generation, next_piece) {
                                    cancel_offers[op_id].fetch_add(1, Ordering::Relaxed);
                                }
                            }
                            Err(()) => {
                                let finished = slab.complete(slot, cell);
                                assert_eq!(finished.id, op_id);
                                completed.push(finished.id);
                            }
                        }
                    } else {
                        let finished = slab.complete(slot, cell);
                        assert_eq!(finished.id, op_id);
                        completed.push(finished.id);
                    }
                }
                if let Some(guard) = abort_guard.take() {
                    forget(guard);
                }
                completed
            });

            let completed = reaper.join().unwrap();
            submitter.join().unwrap();
            canceller.join().unwrap();
            completed
        });

        assert_eq!(completed_ids.len(), ops_count);
        let unique: HashSet<usize> = completed_ids.into_iter().collect();
        assert_eq!(unique.len(), ops_count, "every op completed exactly once");
        for (id, count) in cancel_offers.iter().enumerate() {
            let offers = count.load(Ordering::Relaxed);
            if id % 2 == 0 {
                assert!(
                    offers <= 1,
                    "cancelled op {id} offered {offers} cancels (expected at most 1)"
                );
            } else {
                assert_eq!(
                    offers, 0,
                    "uncancelled op {id} unexpectedly offered {offers} cancels"
                );
            }
        }
    }

    #[test]
    fn for_each_active_mut_visits_only_active_slots() {
        let mut slab: OpSlab<usize> = OpSlab::new(8);
        let s0 = slab.alloc().unwrap();
        let s1 = slab.alloc().unwrap();
        let s2 = slab.alloc().unwrap();
        let (u0, g0, p0, ()) = slab.open(s0, 10, |_, _| ());
        let (u1, g1, p1, ()) = slab.open(s1, 20, |_, _| ());
        let (u2, g2, p2, ()) = slab.open(s2, 30, |_, _| ());
        slab.finish_issue(s0, g0, p0);
        slab.finish_issue(s1, g1, p1);
        slab.finish_issue(s2, g2, p2);

        // Complete s1 so it is Idle and must not be visited.
        let (slot, _, cell) = slab.take_busy(u1).unwrap();
        assert_eq!(slab.complete(slot, cell), 20);

        let mut seen = Vec::new();
        slab.for_each_active_mut(|user_data, value| {
            *value += 1;
            seen.push((user_data, *value));
        });
        assert_eq!(seen, vec![(u0, 11), (u2, 31)]);

        // Complete the remaining slots so all chunks are idle on drop under Miri.
        let (slot, _, cell) = slab.take_busy(u0).unwrap();
        assert_eq!(slab.complete(slot, cell), 11);
        let (slot, _, cell) = slab.take_busy(u2).unwrap();
        assert_eq!(slab.complete(slot, cell), 31);
    }
}
