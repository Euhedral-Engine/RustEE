//! Moving claimed memory between locations: tiers, residents and planned moves.
//!
//! A **tier** is a location with a [`TierPool`]: one planned allocation cut into equal slots, made once. Free slots are
//! an elastic holding of the pool's owner, so a higher-priority claim elsewhere can order them back. A **resident** is
//! one slot's worth of an owner's data, kept in the fastest tier its priority earns; the [`Mover`] moves residents
//! between tiers by copying their contents:
//! - **asynchronously**, through a [`Copier`] per pair of locations (a host memcpy for host memory, the CUDA backend's
//!   stream copies for a device); a pair no copier joins goes through a staging tier in two hops;
//! - **by plan**: a resident placed in a full tier evicts the lowest-priority resident there to the next tier;
//!   spilled residents come back, highest priority first, as slots free up; a give-back order to a pool's owner spills
//!   that tier's lowest-priority residents and hands the freed slots' budget back;
//! - **with exact accounting**: the destination slot is leased (its bytes move to the resident's owner) before the
//!   copy starts, and the source slot goes back to its pool only once the copy completed, so the owner holds both
//!   while the data is in flight and one afterwards;
//! - **without allocating**: every slot comes from a pool planned up front; a move only leases and returns slots.
//!
//! Completions reach the residents' owners as lattice frames of the mover's [`Moves`] source (routed by the owner's
//! hash, as give-back orders are); the same source pushes a pump frame, which a worker runs to drive the moves
//! (the source's `request` and `pull` do no heavy work of their own). Nothing takes a lock: residents are cells of
//! atomics, moves and free slots go through lock-free queues.

use euhedral_data_structures::sync::Callback;
use std::cell::UnsafeCell;
use std::cmp::Reverse;
use std::convert::Infallible;
use std::error::Error;
use std::fmt;
use std::mem::{forget, replace, swap};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU16, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::Duration;

use euhedral_core::frames::{
    Frame, FrameBox, FrameError, FrameHeader, NextStep, StepFrame, Stepper, TypedFrame,
};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, KeyPacing, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::{FrameManager, Recycler};
use euhedral_data_structures::collections::IndexedHeap;
use euhedral_data_structures::pool::{FreeIndexStack, MAX_CAPACITY};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, QueuedBatch, Single};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::{Marker, Timeline};
use euhedral_hashing::hasher_api::mix_with_zero_check;

use crate::backend::Retired;
use crate::planner::{Claim, GiveBack, GiveBackHandler, LocationId, OwnerId, Planner, Priority};

// ---------------------------------------------------------------------------------------------------------------
// Copiers

/// Why a copy could not start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CopyError {
    pub what: String,
}

impl fmt::Display for CopyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.what)
    }
}

impl Error for CopyError {}

/// A copy of `rows` rows of `row_bytes` bytes each between two layouts that have their own row pitches (the distance in
/// bytes between the starts of consecutive rows), such as a 2D buffer with padded rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PitchedCopy {
    /// The first byte of the first source row.
    pub src: u64,
    /// The source's row pitch in bytes, at least `row_bytes`.
    pub src_pitch: u64,
    /// The first byte of the first destination row.
    pub dst: u64,
    /// The destination's row pitch in bytes, at least `row_bytes`.
    pub dst_pitch: u64,
    /// The bytes copied from each row.
    pub row_bytes: u64,
    /// The number of rows.
    pub rows: u64,
}

/// Copies bytes between two locations without waiting: `start` queues the copy and returns the test of its
/// completion.
pub trait Copier: Send + Sync + fmt::Debug {
    /// Whether this copier copies from `from` to `to`.
    fn joins(&self, from: LocationId, to: LocationId) -> bool;

    /// Starts copying `bytes` from address `src` at `from` to address `dst` at `to`.
    ///
    /// # Safety
    /// Both ranges are valid for `bytes` at their locations, do not overlap, and nothing else writes `dst` or frees
    /// either until the returned test says the copy retired.
    unsafe fn start(
        &self,
        from: LocationId,
        src: u64,
        to: LocationId,
        dst: u64,
        bytes: u64,
    ) -> Result<Box<dyn Retired>, CopyError>;

    /// Starts a pitched copy (rows with their own pitches) from `from` to `to`. A copier that has no such copy refuses.
    ///
    /// # Safety
    /// Every row range of both layouts is valid at its location, the two layouts do not overlap, and nothing else
    /// writes the destination rows or frees either layout until the returned test says the copy retired.
    unsafe fn start_pitched(
        &self,
        from: LocationId,
        to: LocationId,
        copy: PitchedCopy,
    ) -> Result<Box<dyn Retired>, CopyError> {
        let _ = (from, to, copy);
        Err(CopyError {
            what: "pitched copies: not this copier's".into(),
        })
    }
}

/// Copies between host locations (pinned and pageable host memory) with `memcpy`, at once.
#[derive(Debug)]
pub struct HostCopier {
    locations: Vec<LocationId>,
}

impl HostCopier {
    /// A copier between any two of `locations`, all of them addressable by the host.
    pub fn new(locations: impl IntoIterator<Item = LocationId>) -> Self {
        HostCopier {
            locations: locations.into_iter().collect(),
        }
    }
}

impl Copier for HostCopier {
    fn joins(&self, from: LocationId, to: LocationId) -> bool {
        self.locations.contains(&from) && self.locations.contains(&to)
    }

    unsafe fn start(
        &self,
        _from: LocationId,
        src: u64,
        _to: LocationId,
        dst: u64,
        bytes: u64,
    ) -> Result<Box<dyn Retired>, CopyError> {
        // SAFETY: the caller's contract: valid, non-overlapping host ranges nobody else touches meanwhile.
        unsafe {
            std::ptr::copy_nonoverlapping(src as *const u8, dst as *mut u8, bytes as usize);
        }
        Ok(Box::new(|| true))
    }

    unsafe fn start_pitched(
        &self,
        _from: LocationId,
        _to: LocationId,
        copy: PitchedCopy,
    ) -> Result<Box<dyn Retired>, CopyError> {
        if copy.src_pitch < copy.row_bytes || copy.dst_pitch < copy.row_bytes {
            return Err(CopyError {
                what: "a row pitch is shorter than the row".into(),
            });
        }
        for row in 0..copy.rows {
            // SAFETY: the caller's contract: every row range is valid, the layouts do not overlap, and nobody else
            // touches the destination rows meanwhile.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    (copy.src + row * copy.src_pitch) as *const u8,
                    (copy.dst + row * copy.dst_pitch) as *mut u8,
                    copy.row_bytes as usize,
                );
            }
        }
        Ok(Box::new(|| true))
    }
}

/// A lane's marker as a completion test: retired once the lane's queue completed it. A marker of another queue is
/// never retired.
pub struct MarkerRetired {
    pub queue: Arc<dyn Timeline>,
    pub marker: Marker,
}

impl fmt::Debug for MarkerRetired {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MarkerRetired")
            .field("marker", &self.marker)
            .finish()
    }
}

impl Retired for MarkerRetired {
    fn retired(&self) -> bool {
        self.queue.id() == self.marker.queue && self.queue.completed() >= self.marker.value
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Tier pools

/// One tier's slots: a planned allocation at `location`, cut into `count` slots of `slot_bytes` from `base`. Each
/// free slot carries its claim, an elastic holding of the pool's owner; leasing a slot moves its bytes to the
/// lessee's account, returning it moves them back.
pub struct TierPool {
    location: LocationId,
    owner: OwnerId,
    base: u64,
    slot_bytes: u64,
    count: u32,
    free: FreeIndexStack,
    /// Per-slot ownership gate: `true` while `claims[i]` is owned by `free` (from `push_free`
    /// until `pop_free` takes the claim), preventing concurrent writes on duplicate `give_back`.
    slot_in_free: Box<[AtomicBool]>,
    claims: Box<[UnsafeCell<Option<Claim>>]>,
    free_count: AtomicU32,
    /// Slots that became free, ever (a slot returned, or its budget restored): what a mover reads to see that a
    /// spilled resident's home may have room again.
    frees: AtomicU64,
    /// Slots whose budget was given back on order: (index) without a claim, until restored.
    retired: FreeIndexStack,
    retired_count: AtomicU32,
}

// SAFETY: `claims[i]` is written only by the thread that transitions `slot_in_free[i]` from
// `false` to `true` (before `free.push(i)`'s `AcqRel` CAS) and read/taken only by the thread that
// pops `i` from `free` (before storing `slot_in_free[i] = false` with `Release`), or dropped in
// `Drop` with `&mut self`.
unsafe impl Sync for TierPool {}

impl fmt::Debug for TierPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TierPool")
            .field("location", &self.location)
            .field("slot_bytes", &self.slot_bytes)
            .field("count", &self.count)
            .field("free", &self.free())
            .field("retired", &self.retired())
            .finish()
    }
}

impl TierPool {
    /// A pool of `count` slots of `slot_bytes` from `base` (the address of a planned allocation at `location`),
    /// owned by `owner`. Claims the whole pool for the owner (elastic: free slots can be ordered back).
    /// Returns `None` if the budget cannot cover the pool or its free-index stacks cannot be constructed.
    pub fn new(
        planner: &Arc<Planner>,
        owner: OwnerId,
        location: LocationId,
        base: u64,
        slot_bytes: u64,
        count: u32,
    ) -> Option<Arc<Self>> {
        let free = FreeIndexStack::new_empty(count).ok()?;
        let retired = FreeIndexStack::new_empty(count).ok()?;
        let slot_in_free = (0..count).map(|_| AtomicBool::new(false)).collect();
        let claims = (0..count).map(|_| UnsafeCell::new(None)).collect();
        let pool = TierPool {
            location,
            owner,
            base,
            slot_bytes,
            count,
            free,
            slot_in_free,
            claims,
            free_count: AtomicU32::new(0),
            frees: AtomicU64::new(0),
            retired,
            retired_count: AtomicU32::new(0),
        };
        for i in 0..count {
            let mut e = planner
                .elastic(owner, location, 0, slot_bytes, "tier slot")
                .ok()?;
            if e.grow_to(slot_bytes) < slot_bytes {
                return None;
            }
            pool.push_free(i, e.into_claim());
        }
        Some(Arc::new(pool))
    }

    fn push_free(&self, index: u32, claim: Claim) {
        let Some(gate) = self.slot_in_free.get(index as usize) else {
            return;
        };
        if gate
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return;
        }
        // SAFETY: winning `slot_in_free[index]: false -> true` grants exclusive ownership of
        // `claims[index]` after any prior `pop_free` stored `false`, until `free.push(index)`
        // publishes it with an `AcqRel` CAS.
        unsafe {
            *self.claims[index as usize].get() = Some(claim);
        }
        self.free_count.fetch_add(1, Ordering::AcqRel);
        let pushed = self.free.push(index);
        debug_assert!(pushed);
        self.frees.fetch_add(1, Ordering::Release);
    }

    fn pop_free(&self) -> Option<(u32, Claim)> {
        let index = self.free.pop()?;
        // SAFETY: `free.pop()`'s `AcqRel` CAS synchronizes with `push_free`, and `slot_in_free`
        // remains `true` until after `take()` so no concurrent `push_free` can touch `claims[index]`.
        let claim =
            unsafe { (*self.claims[index as usize].get()).take() }.expect("free slot holds claim");
        self.slot_in_free[index as usize].store(false, Ordering::Release);
        self.free_count.fetch_sub(1, Ordering::AcqRel);
        Some((index, claim))
    }

    pub fn location(&self) -> LocationId {
        self.location
    }

    pub fn owner(&self) -> OwnerId {
        self.owner
    }

    pub fn slot_bytes(&self) -> u64 {
        self.slot_bytes
    }

    pub fn capacity(&self) -> u32 {
        self.count
    }

    /// Free slots now.
    pub fn free(&self) -> u32 {
        self.free_count.load(Ordering::Acquire)
    }

    /// Slots whose budget is given back now.
    pub fn retired(&self) -> u32 {
        self.retired_count.load(Ordering::Acquire)
    }

    pub fn address(&self, index: u32) -> u64 {
        self.base + u64::from(index) * self.slot_bytes
    }

    /// A free slot for `owner` (its bytes now on `owner`'s account), or `None` when every slot is leased. `elastic`
    /// holdings can be ordered back from `owner` (a resident that can spill to a slower tier).
    pub fn lease(&self, owner: OwnerId, elastic: bool) -> Option<(u32, Claim)> {
        let (index, claim) = self.pop_free()?;
        match claim.transfer(owner, elastic) {
            Ok(c) => Some((index, c)),
            Err(c) => {
                self.push_free(index, c);
                None
            }
        }
    }

    /// Returns a slot (its bytes back on the pool owner's account, elastic).
    pub fn give_back(&self, index: u32, claim: Claim) {
        match claim.transfer(self.owner, true) {
            Ok(c) => self.push_free(index, c),
            // The pool's owner ended: the slot's budget goes with the claim.
            Err(c) => {
                drop(c);
                self.retire(index);
            }
        }
    }

    fn retire(&self, index: u32) {
        self.retired_count.fetch_add(1, Ordering::AcqRel);
        if !self.retired.push(index) {
            self.retired_count.fetch_sub(1, Ordering::AcqRel);
        }
    }

    /// Gives the budget of up to `n` free slots back (a give-back order to the pool's owner); returns how many.
    pub fn retire_free(&self, n: u32) -> u32 {
        let mut done = 0;
        while done < n {
            let Some((index, claim)) = self.pop_free() else {
                break;
            };
            drop(claim);
            self.retire(index);
            done += 1;
        }
        done
    }

    /// Claims the budget of up to `n` retired slots again, as far as the location's free memory allows; returns how
    /// many came back.
    pub fn restore(&self, planner: &Arc<Planner>, n: u32) -> u32 {
        let mut done = 0;
        while done < n {
            let Some(index) = self.retired.pop() else {
                break;
            };
            let claim = planner
                .elastic(self.owner, self.location, 0, self.slot_bytes, "tier slot")
                .ok()
                .and_then(|mut e| {
                    (e.grow_to(self.slot_bytes) == self.slot_bytes).then(|| e.into_claim())
                });
            match claim {
                Some(c) => {
                    self.retired_count.fetch_sub(1, Ordering::AcqRel);
                    self.push_free(index, c);
                    done += 1;
                }
                None => {
                    let pushed = self.retired.push(index);
                    debug_assert!(pushed);
                    break;
                }
            }
        }
        done
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Residents

/// A resident's handle: a cell of the mover and its generation (a reused cell is a different resident).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ResidentId {
    pub index: u32,
    pub generation: u32,
}

/// What a resident's owner hears when one of its moves ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MoveDone {
    pub resident: ResidentId,
    pub owner: OwnerId,
    pub from: LocationId,
    pub to: LocationId,
    /// The resident was released during the move: both slots went back and the resident is gone.
    pub cancelled: bool,
}

/// A resident owner's handler for its moves' completions (it runs as a lattice frame).
pub type MoveHandler = Arc<dyn Fn(MoveDone) + Send + Sync>;

const STATE_MASK: u64 = 0b11;
const CANCELLED_BIT: u64 = 0b100;
const FREE: u64 = 0;
const RESIDENT: u64 = 1;
const MOVING: u64 = 2;
const BUSY: u64 = 3;

#[inline]
const fn pack_control(generation: u32, state: u64, cancelled: bool) -> u64 {
    ((generation as u64) << 32) | (state & STATE_MASK) | if cancelled { CANCELLED_BIT } else { 0 }
}

#[inline]
const fn unpack_generation(ctrl: u64) -> u32 {
    (ctrl >> 32) as u32
}

#[inline]
const fn unpack_state(ctrl: u64) -> u64 {
    ctrl & STATE_MASK
}

#[inline]
const fn unpack_cancelled(ctrl: u64) -> bool {
    (ctrl & CANCELLED_BIT) != 0
}

const NO_LOCATION: u16 = u16::MAX;
const NO_CELL: u32 = u32::MAX;

struct Cell {
    /// Packed `(generation: u32 << 32) | (cancelled: 1 << 2) | (state: 2 bits)` so state
    /// transitions, generation checks, and cancellation commit in one atomic CAS.
    control: AtomicU64,
    owner: AtomicU64,
    priority: AtomicU16,
    home: AtomicU16,
    location: AtomicU16,
    slot: AtomicU32,
    claim: AtomicPtr<Claim>,
    handler: AtomicPtr<MoveHandler>,
    /// Whether this cell is currently linked in (or being pushed onto) `Mover::dirty_head`.
    dirty: AtomicBool,
    /// Intrusive next-cell index in `Mover::dirty_head`, or `NO_CELL` at the tail.
    /// Written exclusively by the thread that transitions `dirty` from `false` to `true`,
    /// and read by `ResidentIndex::drain_dirty` before clearing `dirty` back to `false`.
    dirty_next: AtomicU32,
}

impl Cell {
    fn new() -> Self {
        Cell {
            control: AtomicU64::new(pack_control(0, FREE, false)),
            owner: AtomicU64::new(0),
            priority: AtomicU16::new(0),
            home: AtomicU16::new(NO_LOCATION),
            location: AtomicU16::new(NO_LOCATION),
            slot: AtomicU32::new(0),
            claim: AtomicPtr::new(std::ptr::null_mut()),
            handler: AtomicPtr::new(std::ptr::null_mut()),
            dirty: AtomicBool::new(false),
            dirty_next: AtomicU32::new(NO_CELL),
        }
    }

    #[inline]
    fn state(&self) -> u64 {
        unpack_state(self.control.load(Ordering::Acquire))
    }

    #[inline]
    fn generation(&self) -> u32 {
        unpack_generation(self.control.load(Ordering::Acquire))
    }

    /// Transitions `(generation, from_state, false)` back to `(generation, RESIDENT, false)`.
    /// Returns `true` if returned to `RESIDENT`, or `false` if `release()` set `CANCELLED_BIT`
    /// (leaving the cell in `(generation, BUSY, true)` so the caller frees it directly).
    fn finish_active_or_claim_cancel(&self, generation: u32, from_state: u64) -> bool {
        let expected = pack_control(generation, from_state, false);
        let resident = pack_control(generation, RESIDENT, false);
        if self
            .control
            .compare_exchange(expected, resident, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            return true;
        }
        let cancelled = pack_control(generation, from_state, true);
        let busy_cancelled = pack_control(generation, BUSY, true);
        let transitioned = self.control.compare_exchange(
            cancelled,
            busy_cancelled,
            Ordering::AcqRel,
            Ordering::Acquire,
        );
        debug_assert!(transitioned.is_ok());
        false
    }

    fn owner(&self) -> OwnerId {
        let p = self.owner.load(Ordering::Acquire);
        OwnerId {
            slot: (p >> 32) as u32,
            generation: p as u32,
        }
    }

    fn take_claim(&self) -> Option<Claim> {
        let p = self.claim.swap(std::ptr::null_mut(), Ordering::AcqRel);
        // SAFETY: a pointer from `Box::into_raw` in `put_claim`, swapped out once.
        (!p.is_null()).then(|| *unsafe { Box::from_raw(p) })
    }

    fn put_claim(&self, claim: Claim) {
        let old = self
            .claim
            .swap(Box::into_raw(Box::new(claim)), Ordering::AcqRel);
        if !old.is_null() {
            // SAFETY: as in `take_claim`.
            drop(unsafe { Box::from_raw(old) });
        }
    }

    fn handler(&self) -> Option<MoveHandler> {
        let p = self.handler.load(Ordering::Acquire);
        // SAFETY: set at placement, freed only when the cell is freed (state FREE, no reader past the state check).
        (!p.is_null()).then(|| unsafe { (*p).clone() })
    }

    fn clear_handler(&self) {
        let p = self.handler.swap(std::ptr::null_mut(), Ordering::AcqRel);
        if !p.is_null() {
            // SAFETY: from `Box::into_raw` at placement.
            drop(unsafe { Box::from_raw(p) });
        }
    }
}

/// Why a resident could not be placed or moved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MoveError {
    /// No tier had a slot for it (every tier full of residents of its priority or above).
    NoRoom,
    /// The resident is gone, or busy with another move.
    NotResident,
    /// The data is bigger than a slot of the tier.
    TooBig,
    /// No copier joins the two locations, directly or through the staging tier.
    NoCopier,
    Copy(CopyError),
}

// ---------------------------------------------------------------------------------------------------------------
// Options

/// Configuration for [`Mover::with_options`].
///
/// Controls the polling backoff windows used by the [`Moves`] pump frame (`pacing_base` and
/// `pacing_max`). Defaults match [`KeyPacing::BASE_WINDOW`] and [`KeyPacing::MAX_WINDOW`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MoverOptions {
    /// Initial backoff wait after an empty pump poll. Must be non-zero.
    pub pacing_base: Duration,
    /// Maximum backoff wait between empty pump polls. Must be at least `pacing_base`.
    pub pacing_max: Duration,
}

impl Default for MoverOptions {
    fn default() -> Self {
        Self {
            pacing_base: KeyPacing::BASE_WINDOW,
            pacing_max: KeyPacing::MAX_WINDOW,
        }
    }
}

impl MoverOptions {
    /// Validates these options before constructing a [`Mover`].
    ///
    /// # Errors
    ///
    /// Returns [`MoverOptionsError`] if `pacing_base` is zero or `pacing_max < pacing_base`.
    pub fn validate(&self) -> Result<(), MoverOptionsError> {
        if self.pacing_base.is_zero() {
            return Err(MoverOptionsError::ZeroPacingBase {
                pacing_base: self.pacing_base,
            });
        }
        if self.pacing_max < self.pacing_base {
            return Err(MoverOptionsError::PacingMaxBelowBase {
                pacing_base: self.pacing_base,
                pacing_max: self.pacing_max,
            });
        }
        Ok(())
    }
}

/// Error returned when [`MoverOptions::validate`] or [`Mover::with_options`] rejects invalid
/// options.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MoverOptionsError {
    /// `pacing_base` was zero.
    ZeroPacingBase { pacing_base: Duration },
    /// `pacing_max` was shorter than `pacing_base`.
    PacingMaxBelowBase {
        pacing_base: Duration,
        pacing_max: Duration,
    },
}

impl fmt::Display for MoverOptionsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroPacingBase { pacing_base } => {
                write!(f, "mover pacing_base must be non-zero, got {pacing_base:?}")
            }
            Self::PacingMaxBelowBase {
                pacing_base,
                pacing_max,
            } => write!(
                f,
                "mover pacing_max ({pacing_max:?}) must be at least pacing_base ({pacing_base:?})"
            ),
        }
    }
}

impl Error for MoverOptionsError {}

// ---------------------------------------------------------------------------------------------------------------
// Moves

struct Hop {
    location: LocationId,
    slot: u32,
    claim: Claim,
}

struct ActiveMove {
    resident: ResidentId,
    bytes: u64,
    from: LocationId,
    /// Where the data is copied from now (the resident's slot; the staging slot in a two-hop move's second hop).
    source: Option<Hop>,
    /// The staging slot of a two-hop move, while its first copy is in flight.
    stage: Option<Hop>,
    dest: Hop,
    retired: Box<dyn Retired>,
    /// A spill for a give-back order: the source slot's budget goes back to the planner (the slot retires) rather
    /// than staying free in its pool, where bring-back would refill it at once.
    give_back: bool,
}

enum MovePhase {
    Idle,
    InFlight(ActiveMove),
    Ready {
        handler: MoveHandler,
        done: MoveDone,
    },
}

/// Pooled move state machine: carries an in-flight move while parked in `Mover::parked` and then
/// executes its owner's completion handler on a lattice worker before recycling back to the pool.
struct MoveStepper {
    phase: MovePhase,
}

impl MoveStepper {
    fn idle() -> Self {
        Self {
            phase: MovePhase::Idle,
        }
    }

    fn set_in_flight(&mut self, active: ActiveMove) {
        self.phase = MovePhase::InFlight(active);
    }

    fn active_mut(&mut self) -> Option<&mut ActiveMove> {
        match &mut self.phase {
            MovePhase::InFlight(active) => Some(active),
            _ => None,
        }
    }

    fn take_active(&mut self) -> Option<ActiveMove> {
        match replace(&mut self.phase, MovePhase::Idle) {
            MovePhase::InFlight(active) => Some(active),
            other => {
                self.phase = other;
                None
            }
        }
    }

    fn set_ready(&mut self, handler: MoveHandler, done: MoveDone) {
        self.phase = MovePhase::Ready { handler, done };
    }

    fn take_ready(&mut self) -> Option<(MoveHandler, MoveDone)> {
        match replace(&mut self.phase, MovePhase::Idle) {
            MovePhase::Ready { handler, done } => Some((handler, done)),
            other => {
                self.phase = other;
                None
            }
        }
    }
}

impl Stepper for MoveStepper {
    type Terminal = ();
    type Parker = Infallible;
    type AfterRecycle = ();

    fn execute_step(&mut self) -> Result<(), FrameError> {
        if let Some((handler, done)) = self.take_ready() {
            handler(done);
        }
        Ok(())
    }

    fn next_step(&mut self, _header: &FrameHeader) -> NextStep<Self> {
        NextStep::Finish(())
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        unreachable!("MoveStepper always finishes in one step")
    }

    fn park(_frame: TypedFrame<StepFrame<Self>>, parker: Self::Parker) {
        match parker {}
    }

    fn abandoned(&mut self, _alive: bool) -> Self::Terminal {}

    fn failed(&mut self, _error: FrameError) -> Self::Terminal {}

    fn take_terminal(&mut self, _terminal: Self::Terminal) -> Self::AfterRecycle {}

    fn after_recycle(_after: Self::AfterRecycle) {}

    fn reset(&mut self, header: &mut FrameHeader) {
        self.phase = MovePhase::Idle;
        *header = FrameHeader::new(0);
    }
}

type MoveFrame = StepFrame<MoveStepper>;

/// Single-owner move polling state parked inside [`Mover`].
struct ParkedMoves {
    incoming: Consumer<TypedFrame<MoveFrame>, Single>,
    active: Vec<TypedFrame<MoveFrame>>,
    keep: Vec<TypedFrame<MoveFrame>>,
}

enum PollStep {
    Keep,
    Finish,
}

struct EvictRequest {
    tier: usize,
    priority: Priority,
    count: u32,
    give_back: bool,
}

/// Per-tier indexed heaps for `O(log R)` eviction and bring-back selection, owned behind a
/// [`ClaimCell`] and kept synchronized through the lock-free intrusive `Mover::dirty_head` stack.
///
/// Preallocated to the mover's resident capacity so steady-state updates do not allocate.
struct ResidentIndex {
    pending_evicts: Consumer<EvictRequest, Single>,
    /// Single eviction request polled from `pending_evicts` while `dirty_pushing` was non-zero,
    /// held here so the next drain runs it after the in-flight dirty push lands.
    deferred_evict: Option<EvictRequest>,
    /// Per tier `t`, `RESIDENT` cells currently located at `t`, ordered by `(priority, index)` so
    /// the lowest-priority (and lowest-index on tie) resident is evicted first.
    evictable: Vec<IndexedHeap<(u16, usize)>>,
    /// Per home tier `h`, `RESIDENT` cells whose home is `h` and current tier is slower than `h`,
    /// ordered by `Reverse((priority, index))` so the highest-priority (and highest-index on tie)
    /// resident comes home first.
    spilled: Vec<IndexedHeap<Reverse<(u16, usize)>>>,
    /// Current `evictable` tier for each cell index, if present.
    cell_evict_tier: Vec<Option<usize>>,
    /// Current `spilled` home tier for each cell index, if present.
    cell_spilled_home: Vec<Option<usize>>,
    /// Current `waiting_spilled` home tier for each cell index (`BUSY | MOVING` while slower than
    /// `home`), if counted.
    cell_waiting_home: Vec<Option<usize>>,
    /// Per home tier `h`, count of `BUSY | MOVING` cells with `home == h < location`.
    waiting_spilled: Vec<usize>,
}

impl ResidentIndex {
    fn new(tiers: usize, residents: usize, pending_evicts: Consumer<EvictRequest, Single>) -> Self {
        Self {
            pending_evicts,
            deferred_evict: None,
            evictable: (0..tiers)
                .map(|_| IndexedHeap::with_capacity(residents))
                .collect(),
            spilled: (0..tiers)
                .map(|_| IndexedHeap::with_capacity(residents))
                .collect(),
            cell_evict_tier: vec![None; residents],
            cell_spilled_home: vec![None; residents],
            cell_waiting_home: vec![None; residents],
            waiting_spilled: vec![0; tiers],
        }
    }

    fn drain_dirty(&mut self, mover: &Mover) {
        let mut cur = mover.dirty_head.swap(NO_CELL, Ordering::AcqRel);
        while cur != NO_CELL {
            let index = cur as usize;
            let c = &mover.cells[index];
            // Read `dirty_next` before clearing `dirty`: once `dirty` becomes `false`, a
            // concurrent `mark_dirty` owns `dirty_next` and may overwrite it to re-push `index`.
            let next = c.dirty_next.load(Ordering::Relaxed);
            // Synchronize with `mark_dirty`'s `SeqCst` swap so field loads in `refresh_cell`
            // observe any concurrent mutation that saw `dirty == true` before this clear, while
            // any mutation after this clear re-pushes `index` onto `dirty_head`.
            let _ = c.dirty.swap(false, Ordering::SeqCst);
            self.refresh_cell(mover, index);
            cur = next;
        }
    }

    /// Synchronizes `index` in the per-tier heaps from its current atomic fields without clearing
    /// `Cell::dirty` (only `drain_dirty` clears `dirty` after detaching and reading `dirty_next`).
    fn refresh_cell(&mut self, mover: &Mover, index: usize) {
        #[cfg(test)]
        mover.hooks.record_index_step();
        let c = &mover.cells[index];
        let state = c.state();
        let (target_evict, target_spilled, target_waiting) = match state {
            RESIDENT => {
                let loc = LocationId(c.location.load(Ordering::Acquire));
                let home = LocationId(c.home.load(Ordering::Acquire));
                let prio = c.priority.load(Ordering::Acquire);
                let loc_tier = mover.tier(loc);
                let home_tier = mover.tier(home);
                let evict = loc_tier.map(|t| (t, prio));
                let spilled = match (home_tier, loc_tier) {
                    (Some(h), Some(lt)) if h < lt => Some((h, prio)),
                    _ => None,
                };
                (evict, spilled, None)
            }
            BUSY | MOVING => {
                let loc = LocationId(c.location.load(Ordering::Acquire));
                let home = LocationId(c.home.load(Ordering::Acquire));
                let loc_tier = mover.tier(loc);
                let home_tier = mover.tier(home);
                let waiting = match (home_tier, loc_tier) {
                    (Some(h), Some(lt)) if h < lt => Some(h),
                    _ => None,
                };
                (None, None, waiting)
            }
            _ => (None, None, None),
        };
        self.sync_cell(index, target_evict, target_spilled, target_waiting);
    }

    fn sync_cell(
        &mut self,
        index: usize,
        target_evict: Option<(usize, u16)>,
        target_spilled: Option<(usize, u16)>,
        target_waiting: Option<usize>,
    ) {
        match (self.cell_evict_tier[index], target_evict) {
            (Some(old_t), Some((new_t, prio))) if old_t == new_t => {
                let updated = self.evictable[new_t].set(index, (prio, index));
                debug_assert!(
                    updated.is_ok(),
                    "validated resident index must fit the heap"
                );
            }
            (old, new) => {
                if let Some(old_t) = old {
                    let _ = self.evictable[old_t].remove(index);
                }
                if let Some((new_t, prio)) = new {
                    let inserted = self.evictable[new_t].set(index, (prio, index));
                    debug_assert!(
                        inserted.is_ok(),
                        "validated resident index must fit the heap"
                    );
                    self.cell_evict_tier[index] = inserted.ok().map(|_| new_t);
                } else {
                    self.cell_evict_tier[index] = None;
                }
            }
        }

        match (self.cell_spilled_home[index], target_spilled) {
            (Some(old_h), Some((new_h, prio))) if old_h == new_h => {
                let updated = self.spilled[new_h].set(index, Reverse((prio, index)));
                debug_assert!(
                    updated.is_ok(),
                    "validated resident index must fit the heap"
                );
            }
            (old, new) => {
                if let Some(old_h) = old {
                    let _ = self.spilled[old_h].remove(index);
                }
                if let Some((new_h, prio)) = new {
                    let inserted = self.spilled[new_h].set(index, Reverse((prio, index)));
                    debug_assert!(
                        inserted.is_ok(),
                        "validated resident index must fit the heap"
                    );
                    self.cell_spilled_home[index] = inserted.ok().map(|_| new_h);
                } else {
                    self.cell_spilled_home[index] = None;
                }
            }
        }

        if self.cell_waiting_home[index] != target_waiting {
            if let Some(old_h) = self.cell_waiting_home[index] {
                self.waiting_spilled[old_h] -= 1;
            }
            if let Some(new_h) = target_waiting {
                self.waiting_spilled[new_h] += 1;
            }
            self.cell_waiting_home[index] = target_waiting;
        }
    }
}

/// The tiers, their residents and the moves between them.
pub struct Mover {
    planner: Arc<Planner>,
    /// The tiers, fastest first; `pools[i]` is `tiers[i]`'s pool.
    pools: Vec<Arc<TierPool>>,
    copiers: Vec<Arc<dyn Copier>>,
    /// The tier two-hop moves go through (a pinned host tier), by index into `pools`.
    staging: Option<usize>,
    cells: Box<[Cell]>,
    free_cells: FreeIndexStack,
    /// Lock-free intrusive stack head of dirty cell indices reconciled into `index` (`NO_CELL` when empty).
    dirty_head: AtomicU32,
    /// In-flight `mark_dirty` callers between setting `Cell::dirty` and linking onto `dirty_head`.
    /// Incremented (`SeqCst`) before `Cell::dirty.swap(true, SeqCst)` and decremented (`SeqCst`) after
    /// the push or coalesce completes; consumers defer index work while non-zero and the last pusher
    /// drains pending work when the count returns to zero.
    dirty_pushing: AtomicU32,
    /// Multi-producer end of deferred eviction requests handed off when `index` is contended.
    pending_evicts: Producer<EvictRequest, Multi>,
    /// Wakeup flag for deferred eviction requests (paired with `ClaimGuard::release_seq_cst`).
    pending_evicts_flag: AtomicBool,
    /// Wakeup flag for deferred bring-back passes (paired with `ClaimGuard::release_seq_cst`).
    pending_bring_back: AtomicBool,
    /// Per-tier indexed heaps for eviction and bring-back selection.
    index: ClaimCell<ResidentIndex>,
    /// Multi-producer end of newly started moves handed off to `parked`.
    incoming_moves: Producer<TypedFrame<MoveFrame>, Multi>,
    /// Single-owner queue consumer and plain active-move vectors polled by `pump`.
    parked: SourceCell<ParkedMoves>,
    /// Pooled `MoveFrame` allocator; checked out non-blockingly via `try_enter()`.
    frame_pool: SourceCell<FrameManager<(), MoveFrame>>,
    /// Wait-free recycler held by every `MoveFrame` to return itself to `frame_pool`.
    frame_recycler: Recycler<MoveFrame>,
    in_flight: AtomicU32,
    /// Multi-producer end of the unbounded ready-completion queue; its sole consumer lives in [`Moves`].
    ready_frames: Producer<TypedFrame<MoveFrame>, Multi>,
    source: Arc<Moves>,
    moves_started: AtomicU64,
    /// The pools' `frees` as of the last pump: a change says a slot freed since, so a spilled resident may be able
    /// to come home.
    pumped_frees: AtomicU64,
    /// A pump found a spilled resident that it could not bring home although its home has room (the resident was
    /// busy, or the move could not start): the next pump is due, paced like the polling of copies.
    retry: AtomicBool,
    #[cfg(test)]
    hooks: tests::Hooks,
}

impl fmt::Debug for Mover {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Mover")
            .field("pools", &self.pools)
            .field("in_flight", &self.in_flight())
            .finish_non_exhaustive()
    }
}

impl Mover {
    /// A mover over `pools` (the tiers, fastest first), copying with `copiers`; `staging` is the location two-hop
    /// moves pass through. Holds up to `residents` residents at once using [`MoverOptions::default`].
    pub fn new(
        planner: &Arc<Planner>,
        pools: Vec<Arc<TierPool>>,
        copiers: Vec<Arc<dyn Copier>>,
        staging: Option<LocationId>,
        residents: u32,
    ) -> Arc<Self> {
        Self::with_options(
            planner,
            pools,
            copiers,
            staging,
            residents,
            MoverOptions::default(),
        )
        .expect("MoverOptions::default() is valid")
    }

    /// A mover over `pools` (the tiers, fastest first), copying with `copiers`; `staging` is the location two-hop
    /// moves pass through. Holds up to `residents` residents at once with validated `options`.
    ///
    /// # Errors
    ///
    /// Returns [`MoverOptionsError`] if `options` fails validation.
    ///
    /// # Panics
    ///
    /// Panics if the free-index stack cannot be constructed for `residents`.
    pub fn with_options(
        planner: &Arc<Planner>,
        pools: Vec<Arc<TierPool>>,
        copiers: Vec<Arc<dyn Copier>>,
        staging: Option<LocationId>,
        residents: u32,
        options: MoverOptions,
    ) -> Result<Arc<Self>, MoverOptionsError> {
        options.validate()?;
        let pacing = KeyPacing::with_windows(options.pacing_base, options.pacing_max)
            .expect("validated MoverOptions has non-zero ordered pacing windows");
        assert!(
            residents < NO_CELL,
            "residents must be less than u32::MAX, got {residents}"
        );
        let free_cells = FreeIndexStack::new_full(residents)
            .unwrap_or_else(|error| panic!("cannot construct Mover free resident slots: {error}"));
        let n = (residents as usize).next_power_of_two().max(16);
        let pool_cap = n.min(MAX_CAPACITY);
        let incoming_q = MpscQueue::<TypedFrame<MoveFrame>>::new(n);
        let incoming_moves = incoming_q.producer();
        let incoming_consumer = incoming_q.consumer();
        let ready_q = MpscQueue::<TypedFrame<MoveFrame>>::new(n);
        let ready_frames = ready_q.producer();
        let ready_consumer = ready_q.consumer();
        let frame_manager = FrameManager::<(), MoveFrame>::with_capacity(pool_cap)
            .expect("pool_cap is a non-zero power of two within MAX_CAPACITY");
        let frame_recycler = frame_manager.recycler();
        let evict_q = MpscQueue::<EvictRequest>::new(16);
        let evict_producer = evict_q.producer();
        let evict_consumer = evict_q.consumer();
        let tier_count = pools.len();
        let staging = staging.and_then(|l| pools.iter().position(|p| p.location == l));
        // The slots the pools were made with are not a change: nothing is due until one frees.
        let frees = pools
            .iter()
            .map(|p| p.frees.load(Ordering::Acquire))
            .fold(0, u64::wrapping_add);
        Ok(Arc::new_cyclic(|weak: &Weak<Mover>| Mover {
            planner: planner.clone(),
            pools,
            copiers,
            staging,
            cells: (0..residents).map(|_| Cell::new()).collect(),
            free_cells,
            dirty_head: AtomicU32::new(NO_CELL),
            dirty_pushing: AtomicU32::new(0),
            pending_evicts: evict_producer,
            pending_evicts_flag: AtomicBool::new(false),
            pending_bring_back: AtomicBool::new(false),
            index: ClaimCell::new(ResidentIndex::new(
                tier_count,
                residents as usize,
                evict_consumer,
            )),
            incoming_moves,
            parked: SourceCell::new(ParkedMoves {
                incoming: incoming_consumer,
                active: Vec::new(),
                keep: Vec::new(),
            }),
            frame_pool: SourceCell::new(frame_manager),
            frame_recycler,
            in_flight: AtomicU32::new(0),
            ready_frames,
            source: Arc::new(Moves::new(weak.clone(), ready_consumer, pacing)),
            moves_started: AtomicU64::new(0),
            pumped_frees: AtomicU64::new(frees),
            retry: AtomicBool::new(false),
            #[cfg(test)]
            hooks: tests::Hooks::default(),
        }))
    }

    /// Returns the options this mover was configured with.
    pub fn options(&self) -> MoverOptions {
        MoverOptions {
            pacing_base: self.source.pacing.base_window(),
            pacing_max: self.source.pacing.max_window(),
        }
    }

    /// The source of completion frames: add it upstream of a lattice; the lattice's demand also drives the moves,
    /// by a frame the source pushes when a pump is due (see [`pump_due`](Self::pump_due)).
    pub fn moves(&self) -> Arc<Moves> {
        self.source.clone()
    }

    /// Moves in flight.
    pub fn in_flight(&self) -> u32 {
        self.in_flight.load(Ordering::Acquire)
    }

    /// Moves started so far.
    pub fn moves_started(&self) -> u64 {
        self.moves_started.load(Ordering::Acquire)
    }

    pub fn pool(&self, location: LocationId) -> Option<&Arc<TierPool>> {
        self.pools.iter().find(|p| p.location == location)
    }

    fn tier(&self, location: LocationId) -> Option<usize> {
        self.pools.iter().position(|p| p.location == location)
    }

    /// Where a resident is now (its location and slot address), `None` while it moves or once it is gone.
    pub fn whereabouts(&self, id: ResidentId) -> Option<(LocationId, u64)> {
        let c = self.cells.get(id.index as usize)?;
        let expected = pack_control(id.generation, RESIDENT, false);
        if c.control.load(Ordering::Acquire) != expected {
            return None;
        }
        let loc = LocationId(c.location.load(Ordering::Acquire));
        let pool = self.pool(loc)?;
        let addr = pool.address(c.slot.load(Ordering::Acquire));
        // Still the same resident at the same place (no move or release started in between).
        (c.control.load(Ordering::Acquire) == expected).then_some((loc, addr))
    }

    /// Places a resident of `owner` whose home is `home` (the tier it earns): in a free slot of the first tier from
    /// `home` down that has one. A full home tier with a resident of lower priority evicts it (spilled to the next
    /// tier), and this one comes home once its slot is free. `on_moved` hears each of its moves.
    pub fn place(
        self: &Arc<Self>,
        owner: OwnerId,
        home: LocationId,
        bytes: u64,
        on_moved: MoveHandler,
    ) -> Result<ResidentId, MoveError> {
        let start = self.tier(home).ok_or(MoveError::NoRoom)?;
        if bytes > self.pools[start].slot_bytes {
            return Err(MoveError::TooBig);
        }
        let priority = self.planner.priority_of(owner).unwrap_or(Priority(0));
        let mut placed = None;
        for t in start..self.pools.len() {
            if bytes > self.pools[t].slot_bytes {
                continue;
            }
            if let Some(lease) = self.pools[t].lease(owner, self.spillable(t)) {
                placed = Some((t, lease));
                break;
            }
            if t == start {
                // Make room at home for later: the lowest-priority resident there below this one moves down.
                self.request_evict(start, priority, 1, false);
            }
        }
        let Some((t, (slot, claim))) = placed else {
            return Err(MoveError::NoRoom);
        };
        let Some(index) = self.free_cells.pop() else {
            self.pools[t].give_back(slot, claim);
            return Err(MoveError::NoRoom);
        };
        let c = &self.cells[index as usize];
        let generation = c.generation();
        c.owner.store(
            (u64::from(owner.slot) << 32) | u64::from(owner.generation),
            Ordering::Release,
        );
        c.priority.store(priority.0, Ordering::Release);
        c.home.store(home.0, Ordering::Release);
        c.location
            .store(self.pools[t].location.0, Ordering::Release);
        c.slot.store(slot, Ordering::Release);
        c.put_claim(claim);
        c.clear_handler();
        c.handler
            .store(Box::into_raw(Box::new(on_moved)), Ordering::Release);
        c.control
            .store(pack_control(generation, RESIDENT, false), Ordering::Release);
        self.mark_dirty(index);
        Ok(ResidentId { index, generation })
    }

    /// Releases a resident: its slot goes back to its pool now, or, while it moves, both slots go back once the copy
    /// completed (its owner hears a cancelled move).
    pub fn release(&self, id: ResidentId) -> bool {
        let Some(c) = self.cells.get(id.index as usize) else {
            return false;
        };
        let mut cur = c.control.load(Ordering::Acquire);
        loop {
            if unpack_generation(cur) != id.generation {
                return false;
            }
            match unpack_state(cur) {
                RESIDENT => {
                    let next = pack_control(id.generation, BUSY, true);
                    match c.control.compare_exchange_weak(
                        cur,
                        next,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => {
                            self.release_claimed(id);
                            return true;
                        }
                        Err(actual) => cur = actual,
                    }
                }
                MOVING | BUSY => {
                    if unpack_cancelled(cur) {
                        return true;
                    }
                    let next = cur | CANCELLED_BIT;
                    match c.control.compare_exchange_weak(
                        cur,
                        next,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => return true,
                        Err(actual) => cur = actual,
                    }
                }
                _ => return false,
            }
        }
    }

    fn release_claimed(&self, id: ResidentId) {
        let c = &self.cells[id.index as usize];
        let loc = LocationId(c.location.load(Ordering::Acquire));
        if let (Some(pool), Some(claim)) = (self.pool(loc), c.take_claim()) {
            pool.give_back(c.slot.load(Ordering::Acquire), claim);
        }
        self.free_cell(id.index, id.generation);
    }

    fn free_cell(&self, index: u32, generation: u32) {
        let c = &self.cells[index as usize];
        c.clear_handler();
        c.location.store(NO_LOCATION, Ordering::Release);
        c.control.store(
            pack_control(generation.wrapping_add(1), FREE, false),
            Ordering::Release,
        );
        self.mark_dirty(index);
        let pushed = self.free_cells.push(index);
        debug_assert!(pushed);
    }

    /// Moves a resident to `to`, which becomes its home (an explicit move; planned ones come from placement,
    /// give-back and bring-back, and keep the home).
    pub fn move_to(&self, id: ResidentId, to: LocationId) -> Result<(), MoveError> {
        let c = self
            .cells
            .get(id.index as usize)
            .ok_or(MoveError::NotResident)?;
        if c.control
            .compare_exchange(
                pack_control(id.generation, RESIDENT, false),
                pack_control(id.generation, MOVING, false),
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return Err(MoveError::NotResident);
        }
        let home = c.home.swap(to.0, Ordering::AcqRel);
        self.mark_dirty(id.index);
        self.start_move(id, to, false).inspect_err(|_| {
            c.home.store(home, Ordering::Release);
            if c.finish_active_or_claim_cancel(id.generation, MOVING) {
                self.mark_dirty(id.index);
            } else {
                self.release_claimed(id);
            }
        })
    }

    /// Runs `f` with the resident's location and slot address while no move can start (the owner reads or writes
    /// its data there); `None` while it moves or once it is gone. Keep `f` short: planned moves skip it meanwhile.
    pub fn with<R>(&self, id: ResidentId, f: impl FnOnce(LocationId, u64) -> R) -> Option<R> {
        let c = self.cells.get(id.index as usize)?;
        c.control
            .compare_exchange(
                pack_control(id.generation, RESIDENT, false),
                pack_control(id.generation, BUSY, false),
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .ok()?;
        self.mark_dirty(id.index);
        let loc = LocationId(c.location.load(Ordering::Acquire));
        let addr = self
            .pool(loc)
            .map_or(0, |p| p.address(c.slot.load(Ordering::Acquire)));
        let r = f(loc, addr);
        if c.finish_active_or_claim_cancel(id.generation, BUSY) {
            self.mark_dirty(id.index);
        } else {
            self.release_claimed(id);
        }
        Some(r)
    }

    /// Starts moving a resident whose cell this thread set to MOVING.
    fn start_move(&self, id: ResidentId, to: LocationId, give_back: bool) -> Result<(), MoveError> {
        let c = &self.cells[id.index as usize];
        let from = LocationId(c.location.load(Ordering::Acquire));
        let ti = self.tier(to).ok_or(MoveError::NoRoom)?;
        let fi = self.tier(from).ok_or(MoveError::NotResident)?;
        let bytes = self.pools[fi].slot_bytes.min(self.pools[ti].slot_bytes);
        if from == to {
            return Err(MoveError::NotResident);
        }
        let direct = self.copier(from, to);
        let stage_tier = match direct {
            Some(_) => None,
            None => {
                let s = self.staging.ok_or(MoveError::NoCopier)?;
                let sl = self.pools[s].location;
                if self.copier(from, sl).is_none() || self.copier(sl, to).is_none() {
                    return Err(MoveError::NoCopier);
                }
                Some(s)
            }
        };
        let owner = c.owner();
        // The destination first: its bytes are the owner's before anything is copied.
        let (dslot, dclaim) = self.pools[ti]
            .lease(owner, self.spillable(ti))
            .ok_or(MoveError::NoRoom)?;
        let stage = match stage_tier {
            // A staging slot is held only for the copy: firm.
            Some(s) => match self.pools[s].lease(owner, false) {
                Some((slot, claim)) => Some(Hop {
                    location: self.pools[s].location,
                    slot,
                    claim,
                }),
                None => {
                    self.pools[ti].give_back(dslot, dclaim);
                    return Err(MoveError::NoRoom);
                }
            },
            None => None,
        };
        let Some(sclaim) = c.take_claim() else {
            self.pools[ti].give_back(dslot, dclaim);
            if let Some(h) = stage {
                self.pools[self.tier(h.location).unwrap_or(0)].give_back(h.slot, h.claim);
            }
            return Err(MoveError::NotResident);
        };
        let source = Hop {
            location: from,
            slot: c.slot.load(Ordering::Acquire),
            claim: sclaim,
        };
        let dest = Hop {
            location: to,
            slot: dslot,
            claim: dclaim,
        };
        let first_to = stage.as_ref().map_or((to, dslot), |h| (h.location, h.slot));
        let started = self.copy((source.location, source.slot), first_to, bytes);
        match started {
            Ok(retired) => {
                self.in_flight.fetch_add(1, Ordering::AcqRel);
                self.moves_started.fetch_add(1, Ordering::AcqRel);
                let frame = self.checkout_move_frame(ActiveMove {
                    resident: id,
                    bytes,
                    from,
                    source: Some(source),
                    stage,
                    dest,
                    retired,
                    give_back,
                });
                if let Err(frame) = self.incoming_moves.offer(frame) {
                    // An unbounded queue never refuses; finish at once if it did.
                    self.finish_frame(frame);
                }
                // A copy to wait for, queued: the pump frame looks at the next visit, however far its back-off had come.
                self.source.events.fetch_add(1, Ordering::Release);
                Ok(())
            }
            Err(e) => {
                c.put_claim(source.claim);
                self.pools[ti].give_back(dest.slot, dest.claim);
                if let Some(h) = stage {
                    self.pools[self.tier(h.location).unwrap_or(0)].give_back(h.slot, h.claim);
                }
                Err(MoveError::Copy(e))
            }
        }
    }

    fn checkout_move_frame(&self, active: ActiveMove) -> TypedFrame<MoveFrame> {
        let mut frame = self
            .frame_pool
            .try_enter()
            .and_then(|mut pool| pool.get())
            .unwrap_or_else(|| {
                StepFrame::new(
                    FrameHeader::new(0),
                    MoveStepper::idle(),
                    self.frame_recycler.clone(),
                )
            });
        frame.stepper_mut().set_in_flight(active);
        frame
    }

    fn copier(&self, from: LocationId, to: LocationId) -> Option<&Arc<dyn Copier>> {
        self.copiers.iter().find(|c| c.joins(from, to))
    }

    fn copy(
        &self,
        (from, fslot): (LocationId, u32),
        (to, tslot): (LocationId, u32),
        bytes: u64,
    ) -> Result<Box<dyn Retired>, CopyError> {
        let copier = self.copier(from, to).ok_or_else(|| CopyError {
            what: "no copier".into(),
        })?;
        let (fp, tp) = (
            self.pool(from).ok_or_else(|| CopyError {
                what: "no pool".into(),
            })?,
            self.pool(to).ok_or_else(|| CopyError {
                what: "no pool".into(),
            })?,
        );
        // SAFETY: two leased slots of planned pools, `bytes` within each; the source slot is the resident's (nobody
        // writes it while it moves: the owner reads it only through `whereabouts`, which says it is moving), and the
        // destination slot was leased for this move.
        unsafe { copier.start(from, fp.address(fslot), to, tp.address(tslot), bytes) }
    }

    /// The slots the pools freed, ever: it changes when a slot is returned or its budget restored.
    fn frees(&self) -> u64 {
        self.pools
            .iter()
            .map(|p| p.frees.load(Ordering::Acquire))
            .fold(0, u64::wrapping_add)
    }

    /// Whether a slot freed since the last pump: a spilled resident's home may have room. A signal, so a pump
    /// follows it at once.
    fn pump_signalled(&self) -> bool {
        self.frees() != self.pumped_frees.load(Ordering::Acquire)
    }

    /// Whether a pump has to look again though nothing signaled: a move is in flight (its copy may have retired),
    /// the last pump could not bring a resident home, or a bring-back pass is deferred behind an in-flight index
    /// update. A poll, so a source paces it.
    fn pump_polling(&self) -> bool {
        self.in_flight() > 0
            || self.retry.load(Ordering::Acquire)
            || self.pending_bring_back.load(Ordering::Acquire)
    }

    /// Whether a pump has something to do: a slot freed since the last pump (a spilled resident's home may have
    /// room), a move is in flight (its copy may have retired), the last pump could not bring a resident home, or a
    /// bring-back pass is deferred. A few atomic loads; it queries no copy and scans no resident. [`Moves`] asks it
    /// before it pushes its pump frame, so an idle mover costs no frame (and a mover that only waits for copies is
    /// polled ever less often).
    pub fn pump_due(&self) -> bool {
        self.pump_signalled() || self.pump_polling()
    }

    /// Drives the moves: finishes those whose copy retired (or starts their second hop), then brings spilled
    /// residents home where slots are free. Returns the moves finished. Never waits; any thread may call it.
    ///
    /// This is the work of the pump frame that [`Moves`] pushes into a lattice (a worker runs it, as it runs any
    /// frame); the source's `request` and `pull` never run it. Slots that free during the pump (and one that frees
    /// while it runs) make the next one due.
    pub fn pump(&self) -> u32 {
        // Read before the scan: a slot that frees during it is not covered by this pump.
        self.pumped_frees.store(self.frees(), Ordering::Release);
        // `bring_back` sets it again if it must.
        self.retry.store(false, Ordering::Release);
        let finished = if let Some(mut parked) = self.parked.try_enter() {
            self.poll_parked(&mut parked)
        } else {
            0
        };
        self.bring_back();
        finished
    }

    fn poll_parked(&self, parked: &mut ParkedMoves) -> u32 {
        let mut batch = QueuedBatch::of(&parked.incoming);
        while let Some(frame) = batch.next(&mut parked.incoming) {
            parked.active.push(frame);
        }
        let mut finished = 0;
        parked.keep.clear();
        for mut frame in parked.active.drain(..) {
            let step = {
                let Some(task) = frame.stepper_mut().active_mut() else {
                    continue;
                };
                if !task.retired.retired() {
                    PollStep::Keep
                } else if task.stage.is_some() {
                    let c = &self.cells[task.resident.index as usize];
                    if unpack_cancelled(c.control.load(Ordering::Acquire)) {
                        // Resident released during Hop 1: skip Hop 2 and return all slots now.
                        PollStep::Finish
                    } else {
                        let stage = task.stage.take().expect("checked is_some");
                        // The first hop is done: the source goes back, the staging slot is copied on to the destination.
                        if let Some(source) = task.source.replace(stage) {
                            self.free_source(source, task.give_back);
                        }
                        task.give_back = false;
                        let from = task.source.as_ref().map(|h| (h.location, h.slot));
                        match from
                            .map(|f| self.copy(f, (task.dest.location, task.dest.slot), task.bytes))
                        {
                            Some(Ok(r)) => {
                                task.retired = r;
                                PollStep::Keep
                            }
                            _ => {
                                // Could not go on: the data stays in the staging slot, which becomes the resident's.
                                if let Some(staged) = task.source.take() {
                                    let dest = replace(&mut task.dest, staged);
                                    self.return_slot(dest);
                                }
                                PollStep::Finish
                            }
                        }
                    }
                } else {
                    PollStep::Finish
                }
            };
            match step {
                PollStep::Keep => parked.keep.push(frame),
                PollStep::Finish => {
                    self.finish_frame(frame);
                    finished += 1;
                }
            }
        }
        swap(&mut parked.active, &mut parked.keep);
        finished
    }

    /// The resident's old slot after its data left: back to its pool, or retired for a give-back spill.
    fn free_source(&self, hop: Hop, give_back: bool) {
        match self.pool(hop.location) {
            Some(pool) if give_back => {
                drop(hop.claim);
                pool.retire(hop.slot);
            }
            _ => self.return_slot(hop),
        }
    }

    fn return_slot(&self, hop: Hop) {
        match self.pool(hop.location) {
            Some(pool) => pool.give_back(hop.slot, hop.claim),
            None => drop(hop.claim),
        }
    }

    /// Releases remaining source/staging hops and finalizes the move on `frame`.
    fn finish_frame(&self, mut frame: TypedFrame<MoveFrame>) {
        let Some(mut task) = frame.stepper_mut().take_active() else {
            return;
        };
        if let Some(source) = task.source.take() {
            self.free_source(source, task.give_back);
        }
        if let Some(stage) = task.stage.take() {
            self.return_slot(stage);
        }
        self.finish_task(frame, task);
    }

    /// Makes the resident live at `task.dest` (or gives the destination back if it was released meanwhile) and
    /// enqueues `frame` as its owner's completion frame.
    fn finish_task(&self, mut frame: TypedFrame<MoveFrame>, task: ActiveMove) {
        self.in_flight.fetch_sub(1, Ordering::AcqRel);
        let id = task.resident;
        let c = &self.cells[id.index as usize];
        let dest = task.dest;
        let to = dest.location;
        let owner = c.owner();
        let handler = c.handler();
        let mut cancelled = unpack_cancelled(c.control.load(Ordering::Acquire));
        if cancelled {
            self.return_slot(dest);
            self.free_cell(id.index, id.generation);
        } else {
            c.location.store(to.0, Ordering::Release);
            c.slot.store(dest.slot, Ordering::Release);
            c.put_claim(dest.claim);
            if c.finish_active_or_claim_cancel(id.generation, MOVING) {
                self.mark_dirty(id.index);
            } else {
                cancelled = true;
                self.release_claimed(id);
            }
        }
        let done = MoveDone {
            resident: id,
            owner,
            from: task.from,
            to,
            cancelled,
        };
        if let Some(h) = handler {
            let owner_hash =
                mix_with_zero_check((u64::from(owner.slot) << 32) | u64::from(owner.generation));
            *frame.header_mut() = FrameHeader::new(owner_hash);
            frame.stepper_mut().set_ready(h, done);
            if let Err(mut frame) = self.ready_frames.offer(frame) {
                // An unbounded queue never refuses; deliver inline if it did rather than dropping the completion.
                if let Some((h, done)) = frame.stepper_mut().take_ready() {
                    h(done);
                }
            }
        }
    }

    /// Marks cell `index` for reconciliation into the per-tier heaps on the next index access.
    fn mark_dirty(&self, index: u32) {
        struct DirtyPushGuard<'a>(&'a Mover);
        impl Drop for DirtyPushGuard<'_> {
            fn drop(&mut self) {
                self.0.dirty_pushing.fetch_sub(1, Ordering::SeqCst);
            }
        }

        let c = &self.cells[index as usize];
        // Increment before `c.dirty.swap(true, SeqCst)` so no observer can see `c.dirty == true`
        // while `dirty_pushing == 0` before `index` is linked onto `dirty_head`.
        self.dirty_pushing.fetch_add(1, Ordering::SeqCst);
        let push_guard = DirtyPushGuard(self);
        if !c.dirty.swap(true, Ordering::SeqCst) {
            #[cfg(test)]
            self.hooks.after_dirty_swap(index);
            let mut head = self.dirty_head.load(Ordering::Acquire);
            loop {
                c.dirty_next.store(head, Ordering::Relaxed);
                match self.dirty_head.compare_exchange_weak(
                    head,
                    index,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => break,
                    Err(actual) => head = actual,
                }
            }
        }
        forget(push_guard);
        if self.dirty_pushing.fetch_sub(1, Ordering::SeqCst) == 1 && self.has_pending_index_work() {
            self.drain_index();
        }
    }

    /// Whether a resident of tier `t` can spill (a slower tier exists): its slot is then an elastic holding, so a
    /// higher-priority claim sees it as reclaimable and the give-back order comes to the mover.
    fn spillable(&self, t: usize) -> bool {
        t + 1 < self.pools.len()
    }

    fn has_pending_index_work(&self) -> bool {
        self.pending_evicts_flag.load(Ordering::SeqCst)
            || self.pending_bring_back.load(Ordering::SeqCst)
    }

    fn process_pending(&self, idx: &mut ResidentIndex) {
        if self.dirty_pushing.load(Ordering::SeqCst) != 0 {
            return;
        }
        if self.pending_evicts_flag.swap(false, Ordering::SeqCst) {
            while let Some(req) = idx
                .deferred_evict
                .take()
                .or_else(|| idx.pending_evicts.poll())
            {
                // Check after taking `req`: any `mark_dirty` that happened-before `req` was offered
                // incremented `dirty_pushing` before the offer. Defer if a push is still in flight
                // so the finishing pusher drains `req` after its cell lands on `dirty_head`.
                if self.dirty_pushing.load(Ordering::SeqCst) != 0 {
                    idx.deferred_evict = Some(req);
                    self.pending_evicts_flag.store(true, Ordering::SeqCst);
                    return;
                }
                for _ in 0..req.count {
                    if !self.evict_one(idx, req.tier, req.priority, req.give_back) {
                        break;
                    }
                }
            }
        }
        if self.pending_bring_back.swap(false, Ordering::SeqCst) {
            if self.dirty_pushing.load(Ordering::SeqCst) != 0 {
                self.pending_bring_back.store(true, Ordering::SeqCst);
            } else {
                self.bring_back_with_index(idx);
            }
        }
    }

    fn drain_index(&self) {
        loop {
            if self.dirty_pushing.load(Ordering::SeqCst) != 0 {
                return;
            }
            let Some(mut idx) = self.index.try_claim() else {
                return;
            };
            self.process_pending(&mut idx);
            idx.release_seq_cst();
            if !self.has_pending_index_work() {
                return;
            }
        }
    }

    /// Spills up to `count` lowest-priority residents of tier `tier` below `priority` to the next tier with a free
    /// slot. Executes directly when no dirty push is in flight and the index claim is uncontended, or defers to the
    /// finishing pusher or current claim holder.
    fn request_evict(&self, tier: usize, priority: Priority, count: u32, give_back: bool) {
        if count == 0 {
            return;
        }
        if self.dirty_pushing.load(Ordering::SeqCst) == 0
            && let Some(mut idx) = self.index.try_claim()
        {
            for _ in 0..count {
                if !self.evict_one(&mut idx, tier, priority, give_back) {
                    break;
                }
            }
            self.process_pending(&mut idx);
            idx.release_seq_cst();
            if self.has_pending_index_work() {
                self.drain_index();
            }
            return;
        }
        let _ = self.pending_evicts.offer(EvictRequest {
            tier,
            priority,
            count,
            give_back,
        });
        self.pending_evicts_flag.store(true, Ordering::SeqCst);
        self.drain_index();
    }

    /// Spills the lowest-priority resident of tier `t` below `priority` to the next tier with a free slot. Returns
    /// whether a move started.
    fn evict_one(
        &self,
        idx: &mut ResidentIndex,
        t: usize,
        priority: Priority,
        give_back: bool,
    ) -> bool {
        let loc = self.pools[t].location;
        idx.drain_dirty(self);
        loop {
            let Some((index, &(prio, _))) = idx.evictable[t].peek() else {
                return false;
            };
            if prio >= priority.0 {
                return false;
            }
            #[cfg(test)]
            self.hooks.record_index_step();
            let c = &self.cells[index];
            let cur = c.control.load(Ordering::Acquire);
            if unpack_state(cur) != RESIDENT || unpack_cancelled(cur) {
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            let generation = unpack_generation(cur);
            if c.control
                .compare_exchange(
                    cur,
                    pack_control(generation, MOVING, false),
                    Ordering::AcqRel,
                    Ordering::Acquire,
                )
                .is_err()
            {
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            let cur_loc = LocationId(c.location.load(Ordering::Acquire));
            let cur_prio = c.priority.load(Ordering::Acquire);
            let id = ResidentId {
                index: index as u32,
                generation,
            };
            // Verify location and priority match the heap entry (guards against concurrent
            // release + cell reuse between `drain_dirty` and the CAS).
            if cur_loc != loc || cur_prio != prio {
                if !c.finish_active_or_claim_cancel(generation, MOVING) {
                    self.release_claimed(id);
                }
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            let home = LocationId(c.home.load(Ordering::Acquire));
            let waiting = self.tier(home).filter(|&h| h < t);
            idx.sync_cell(index, None, None, waiting);
            for down in t + 1..self.pools.len() {
                if self
                    .start_move(id, self.pools[down].location, give_back)
                    .is_ok()
                {
                    return true;
                }
            }
            if !c.finish_active_or_claim_cancel(generation, MOVING) {
                self.release_claimed(id);
            }
            idx.refresh_cell(self, index);
            return false;
        }
    }

    /// Brings spilled residents home, highest priority first, while their home tiers have free slots.
    fn bring_back(&self) {
        if self.dirty_pushing.load(Ordering::SeqCst) == 0
            && let Some(mut idx) = self.index.try_claim()
        {
            self.bring_back_with_index(&mut idx);
            self.process_pending(&mut idx);
            idx.release_seq_cst();
            if self.has_pending_index_work() {
                self.drain_index();
            }
            return;
        }
        self.pending_bring_back.store(true, Ordering::SeqCst);
        self.drain_index();
    }

    fn bring_back_with_index(&self, idx: &mut ResidentIndex) {
        idx.drain_dirty(self);
        loop {
            let best = self
                .pools
                .iter()
                .enumerate()
                .filter(|(_, p)| p.free() > 0)
                .filter_map(|(h, _)| {
                    idx.spilled[h]
                        .peek()
                        .map(|(cell_idx, &Reverse((prio, _)))| (h, cell_idx, prio))
                })
                .max_by_key(|&(_, cell_idx, prio)| (prio, cell_idx));
            let Some((home_tier, index, prio)) = best else {
                // None to move now. One that is away from a home with room but not idle (busy in `with`, or
                // moving) is not forgotten: the room is a signal that this pump has consumed.
                let waiting = self
                    .pools
                    .iter()
                    .enumerate()
                    .any(|(h, p)| p.free() > 0 && idx.waiting_spilled[h] > 0);
                if waiting {
                    self.retry.store(true, Ordering::Release);
                }
                return;
            };
            #[cfg(test)]
            self.hooks.record_index_step();
            let c = &self.cells[index];
            let cur = c.control.load(Ordering::Acquire);
            if unpack_state(cur) != RESIDENT || unpack_cancelled(cur) {
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            let generation = unpack_generation(cur);
            if c.control
                .compare_exchange(
                    cur,
                    pack_control(generation, MOVING, false),
                    Ordering::AcqRel,
                    Ordering::Acquire,
                )
                .is_err()
            {
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            let home = LocationId(c.home.load(Ordering::Acquire));
            let loc = LocationId(c.location.load(Ordering::Acquire));
            let cur_prio = c.priority.load(Ordering::Acquire);
            let id = ResidentId {
                index: index as u32,
                generation,
            };
            if self.tier(home) != Some(home_tier)
                || !self.tier(loc).is_some_and(|lt| home_tier < lt)
                || cur_prio != prio
            {
                if !c.finish_active_or_claim_cancel(generation, MOVING) {
                    self.release_claimed(id);
                }
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            idx.sync_cell(index, None, None, Some(home_tier));
            if self.start_move(id, home, false).is_err() {
                if !c.finish_active_or_claim_cancel(generation, MOVING) {
                    self.release_claimed(id);
                }
                idx.refresh_cell(self, index);
                // The home has room and the move could not start: try again (paced).
                self.retry.store(true, Ordering::Release);
                return;
            }
            idx.drain_dirty(self);
        }
    }

    /// The give-back handler for the pools' owner (`OwnerSpec::on_give_back`): an order at a tier spills that tier's
    /// residents, lowest priority first, into the tiers below, and gives the freed slots' budget back. The slots
    /// come back (`TierPool::restore`) when [`Mover::restore`] finds room.
    pub fn give_back_handler(self: &Arc<Self>) -> GiveBackHandler {
        let weak = Arc::downgrade(self);
        Arc::new(move |order: GiveBack| {
            if let Some(m) = weak.upgrade() {
                m.give_back(order);
            }
        })
    }

    fn give_back(&self, order: GiveBack) {
        let Some(t) = self.tier(order.location) else {
            return;
        };
        let pool = &self.pools[t];
        let slots = order.bytes.div_ceil(pool.slot_bytes.max(1)) as u32;
        // Free slots go first, whoever the order names (the pool's owner holds them; residents' owners hold theirs
        // elastically too, and a free slot is cheaper to give than a spill).
        let retired = pool.retire_free(slots);
        // What free slots did not cover: spill residents (any priority: the order comes from above all of them); their
        // slots retire as the moves finish, the budget going back to the planner for the asker's next claim.
        if retired < slots {
            self.request_evict(t, Priority(u16::MAX), slots - retired, true);
        }
    }

    /// Takes back the budget of retired slots where the locations have room again (bring-back's first step).
    pub fn restore(&self) -> u32 {
        self.pools
            .iter()
            .map(|p| p.restore(&self.planner, p.retired()))
            .sum()
    }
}

impl Drop for Mover {
    fn drop(&mut self) {
        // Moves still in flight are dropped with their slots' claims (the copies were the caller's to finish).
        let parked = self.parked.get_mut();
        parked.active.clear();
        parked.keep.clear();
        while parked.incoming.poll().is_some() {}
        if let Some(mut inside) = self.source.inside.try_enter() {
            inside.held = None;
            while inside.ready.poll().is_some() {}
        }
        self.frame_pool.get_mut().close();
        for c in self.cells.iter() {
            drop(c.take_claim());
            c.clear_handler();
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Completions as frames

/// A `LatticeSource` of move completions: each runs its resident owner's handler as a frame routed by the owner's
/// hash.
///
/// `request` and `pull` hand out ready completion frames without polling copies or reconciling resident heaps. When a
/// pump is due ([`Mover::pump_due`]), `request` pushes the source's reusable pump frame (`KeySlot`, paced by
/// [`KeyPacing`]); `pull` never pushes or hands it out.
pub struct Moves {
    mover: Weak<Mover>,
    downstream: DownstreamSlot,
    /// What only the worker inside the source touches.
    inside: SourceCell<Inside>,
    /// The pump frame, while it is home.
    key: KeySlot<PumpFrame>,
    /// The back-off of the pump frame while it only polls (see [`KeyPacing`]); a freed slot is a signal and is never
    /// backed off.
    pacing: KeyPacing,
    /// Moves started, counted once queued: what gives the pump frame something new to look at.
    events: AtomicU64,
}

/// The key frame of a [`Moves`] source: its `execute` pumps the mover. Its id hash and starting
/// routing seed derive from the mover's address so distinct movers spread independently across
/// workers.
struct PumpFrame {
    mover: Weak<Mover>,
    /// Per-source push counter seeded from the mover's id hash so each push routes independently.
    seed: u64,
}

impl PumpFrame {
    fn new(mover: Weak<Mover>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(mover.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { mover, seed: id })
    }

    /// Unordered, and a new routing hash for each push: the pump may run on any worker.
    fn arm(frame: &mut TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.seed = body.seed.wrapping_add(1);
        header.randomize_hash(body.seed);
    }
}

impl Frame for PumpFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(mover) = self.mover.upgrade() {
            let source = &mover.source;
            let started = mover.moves_started();
            source.pacing.polling(source.events.load(Ordering::Acquire));
            // A pump that finished no move and started none found nothing: until its window is over a visit pushes this
            // frame only for something new, so that the handle reads unproductive and the worker parks.
            if mover.pump() > 0 || mover.moves_started() != started {
                source.pacing.found();
            } else {
                source.pacing.empty(source.events.load(Ordering::Acquire));
            }
        }
        Ok(())
    }

    /// The key goes home. (A mover that is gone has no home: the frame is dropped.)
    fn recycle(frame: TypedFrame<Self>) {
        if let Some(mover) = frame.mover.upgrade() {
            mover.source.key.home(frame);
        }
    }
}

impl Drop for PumpFrame {
    /// A key that is dropped without having run (a lattice that discarded it) must not strand the pump: a new
    /// one goes home. A key that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(mover) = self.mover.upgrade() {
            mover
                .source
                .key
                .home_replacement(PumpFrame::new(self.mover.clone()), |frame| {
                    frame.mover = Weak::new();
                });
        }
    }
}

/// The source's plain state.
struct Inside {
    /// Frames the lattice asked for and has not been given.
    demand: u64,
    /// The completion frame a `stop` refused, kept at the head: the next hand-out starts with it.
    held: Option<TypedFrame<MoveFrame>>,
    /// The single consumer end of the mover's unbounded ready-completion queue.
    ready: Consumer<TypedFrame<MoveFrame>, Single>,
}

impl fmt::Debug for Moves {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Moves").finish_non_exhaustive()
    }
}

impl Moves {
    fn new(
        mover: Weak<Mover>,
        ready: Consumer<TypedFrame<MoveFrame>, Single>,
        pacing: KeyPacing,
    ) -> Self {
        Moves {
            key: KeySlot::with_key(PumpFrame::new(mover.clone())),
            pacing,
            events: AtomicU64::new(0),
            mover,
            downstream: DownstreamSlot::new(),
            inside: SourceCell::new(Inside {
                demand: 0,
                held: None,
                ready,
            }),
        }
    }

    /// Emits up to `demand` completion frames into `consumer`, in the order they finished, stopping before one `stop`
    /// refuses (it stays first).
    fn emit(
        &self,
        inside: &mut Inside,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if self.mover.upgrade().is_none() {
            inside.held = None;
            while inside.ready.poll().is_some() {}
            return 0;
        }
        let mut n = 0;
        while n < demand {
            let Some(frame) = inside.held.take().or_else(|| inside.ready.poll()) else {
                break;
            };
            if stop(frame.as_box()) {
                inside.held = Some(frame);
                break;
            }
            consumer(frame.into_box());
            n += 1;
        }
        n
    }

    /// Pushes the queued completions (the held head first) within the demand a `request` banked. Only `request` calls it.
    fn push_banked(&self, inside: &mut Inside) {
        let Some(downstream) = self.downstream.fast_receiver() else {
            return;
        };
        let demand = inside.demand;
        if demand == 0 {
            return;
        }
        let emitted = self.emit(inside, &mut |f| downstream.push(f), &mut |_| false, demand);
        inside.demand -= emitted;
    }

    /// Whether the pump frame is wanted now: the source is not complete, there is a downstream, and a pump is due. A
    /// freed slot asks for a pump at once; only the polling (copies in flight, a resident that could not be brought
    /// home) is paced.
    fn key_due(&self) -> bool {
        if self.downstream.is_complete() || self.downstream.fast_receiver().is_none() {
            return false;
        }
        let Some(m) = self.mover.upgrade() else {
            return false;
        };
        m.pump_signalled()
            || (m.pump_polling() && self.pacing.due(self.events.load(Ordering::Acquire)))
    }

    /// Pushes the pump frame when a pump is due and the pump frame is home. The key is a control frame, not part of
    /// the demand (like a hot source's pushes), and there is at most one. Does nothing without a downstream. Only
    /// `request` calls it: the key is long, so no `pull` hands it out or pushes it.
    fn push_pump(&self) {
        let Some(downstream) = self.downstream.fast_receiver() else {
            return;
        };
        if !self.key_due() {
            return;
        }
        let Some(mut key) = self.key.take() else {
            return;
        };
        PumpFrame::arm(&mut key);
        downstream.push(key.into_box());
    }
}

impl LatticeSource for Moves {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let Some(mut inside) = self.inside.try_enter() else {
            return 0;
        };
        self.emit(&mut inside, consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() || self.downstream.fast_receiver().is_none()
        {
            return;
        }
        let Some(mut inside) = self.inside.try_enter() else {
            return;
        };
        inside.demand = inside.demand.saturating_add(demand);
        self.push_banked(&mut inside);
        self.push_pump();
    }

    fn complete(&self) {
        self.downstream.complete_and_fire();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

#[cfg(test)]
#[path = "../tests/unit/tiers.rs"]
mod tests;
