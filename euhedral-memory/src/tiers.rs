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

use std::cmp::Reverse;
use std::fmt;
use std::mem::forget;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU16, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock, Weak};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, RunnableFrame, TypedFrame};
use euhedral_core::generics::{KeyPacing, KeySlot, LatticeReceiver, LatticeSource, SourceCell};
use euhedral_data_structures::collections::IndexedHeap;
use euhedral_data_structures::queues::{Consumer, MpmcQueue, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::{DeviceQueue, Marker};
use euhedral_hashing::hasher_api::mix_with_zero_check;

use crate::backend::Retired;
use crate::planner::{Claim, GiveBack, GiveBackHandler, LocationId, OwnerId, Planner, Priority};

/// A lock-free queue's two ends.
type Queue<T> = (Producer<T, Multi>, Consumer<T, Multi>);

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

impl std::error::Error for CopyError {}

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
    pub queue: Arc<dyn DeviceQueue>,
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
    free: Queue<(u32, Claim)>,
    free_count: AtomicU32,
    /// Slots that became free, ever (a slot returned, or its budget restored): what a mover reads to see that a
    /// spilled resident's home may have room again.
    frees: AtomicU64,
    /// Slots whose budget was given back on order: (index) without a claim, until restored.
    retired: Queue<u32>,
    retired_count: AtomicU32,
}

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
    /// owned by `owner`. Claims the whole pool for the owner (elastic: free slots can be ordered back); `None` when
    /// the budget does not have it.
    pub fn new(
        planner: &Arc<Planner>,
        owner: OwnerId,
        location: LocationId,
        base: u64,
        slot_bytes: u64,
        count: u32,
    ) -> Option<Arc<Self>> {
        let n = (count as usize).next_power_of_two().max(16);
        let q = MpmcQueue::<(u32, Claim)>::new(n);
        let r = MpmcQueue::<u32>::new(n);
        let pool = TierPool {
            location,
            owner,
            base,
            slot_bytes,
            count,
            free: (q.producer(), q.consumer()),
            free_count: AtomicU32::new(0),
            frees: AtomicU64::new(0),
            retired: (r.producer(), r.consumer()),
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
        self.free_count.fetch_add(1, Ordering::AcqRel);
        let _ = self.free.0.offer((index, claim));
        self.frees.fetch_add(1, Ordering::Release);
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
        let (index, claim) = self.free.1.poll()?;
        self.free_count.fetch_sub(1, Ordering::AcqRel);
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
        let _ = self.retired.0.offer(index);
    }

    /// Gives the budget of up to `n` free slots back (a give-back order to the pool's owner); returns how many.
    pub fn retire_free(&self, n: u32) -> u32 {
        let mut done = 0;
        while done < n {
            let Some((index, claim)) = self.free.1.poll() else {
                break;
            };
            self.free_count.fetch_sub(1, Ordering::AcqRel);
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
            let Some(index) = self.retired.1.poll() else {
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
                    let _ = self.retired.0.offer(index);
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

const FREE: u32 = 0;
const RESIDENT: u32 = 1;
const MOVING: u32 = 2;
const BUSY: u32 = 3;

const NO_LOCATION: u16 = u16::MAX;
const NO_CELL: u32 = u32::MAX;

struct Cell {
    state: AtomicU32,
    generation: AtomicU32,
    owner: AtomicU64,
    priority: AtomicU16,
    home: AtomicU16,
    location: AtomicU16,
    slot: AtomicU32,
    claim: AtomicPtr<Claim>,
    handler: AtomicPtr<MoveHandler>,
    cancelled: AtomicBool,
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
            state: AtomicU32::new(FREE),
            generation: AtomicU32::new(0),
            owner: AtomicU64::new(0),
            priority: AtomicU16::new(0),
            home: AtomicU16::new(NO_LOCATION),
            location: AtomicU16::new(NO_LOCATION),
            slot: AtomicU32::new(0),
            claim: AtomicPtr::new(std::ptr::null_mut()),
            handler: AtomicPtr::new(std::ptr::null_mut()),
            cancelled: AtomicBool::new(false),
            dirty: AtomicBool::new(false),
            dirty_next: AtomicU32::new(NO_CELL),
        }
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
// Moves

struct Hop {
    location: LocationId,
    slot: u32,
    claim: Claim,
}

struct MoveTask {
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
        mover.record_index_step();
        let c = &mover.cells[index];
        let state = c.state.load(Ordering::Acquire);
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
                let _ = self.evictable[new_t].set(index, (prio, index));
            }
            (old, new) => {
                if let Some(old_t) = old {
                    let _ = self.evictable[old_t].remove(index);
                }
                if let Some((new_t, prio)) = new {
                    let _ = self.evictable[new_t].set(index, (prio, index));
                    self.cell_evict_tier[index] = Some(new_t);
                } else {
                    self.cell_evict_tier[index] = None;
                }
            }
        }

        match (self.cell_spilled_home[index], target_spilled) {
            (Some(old_h), Some((new_h, prio))) if old_h == new_h => {
                let _ = self.spilled[new_h].set(index, Reverse((prio, index)));
            }
            (old, new) => {
                if let Some(old_h) = old {
                    let _ = self.spilled[old_h].remove(index);
                }
                if let Some((new_h, prio)) = new {
                    let _ = self.spilled[new_h].set(index, Reverse((prio, index)));
                    self.cell_spilled_home[index] = Some(new_h);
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
    free_cells: Queue<u32>,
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
    moves: Queue<Box<MoveTask>>,
    in_flight: AtomicU32,
    /// Multi-producer end of the unbounded completion queue; its sole consumer lives in [`Moves`].
    done: Producer<(MoveHandler, MoveDone), Multi>,
    source: Arc<Moves>,
    moves_started: AtomicU64,
    /// The pools' `frees` as of the last pump: a change says a slot freed since, so a spilled resident may be able
    /// to come home.
    pumped_frees: AtomicU64,
    /// A pump found a spilled resident that it could not bring home although its home has room (the resident was
    /// busy, or the move could not start): the next pump is due, paced like the polling of copies.
    retry: AtomicBool,
    #[cfg(test)]
    index_steps: AtomicU64,
    #[cfg(test)]
    after_dirty_swap: OnceLock<Arc<dyn Fn(u32) + Send + Sync>>,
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
    /// moves pass through. Holds up to `residents` residents at once.
    pub fn new(
        planner: &Arc<Planner>,
        pools: Vec<Arc<TierPool>>,
        copiers: Vec<Arc<dyn Copier>>,
        staging: Option<LocationId>,
        residents: u32,
    ) -> Arc<Self> {
        assert!(
            residents < NO_CELL,
            "residents must be less than u32::MAX, got {residents}"
        );
        let n = (residents as usize).next_power_of_two().max(16);
        let cq = MpmcQueue::<u32>::new(n);
        let free_cells = (cq.producer(), cq.consumer());
        for i in 0..residents {
            let _ = free_cells.0.offer(i);
        }
        let mq = MpmcQueue::<Box<MoveTask>>::new(n);
        let dq = MpscQueue::<(MoveHandler, MoveDone)>::new(n);
        let done_producer = dq.producer();
        let done_consumer = dq.consumer();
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
        Arc::new_cyclic(|weak: &Weak<Mover>| Mover {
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
            moves: (mq.producer(), mq.consumer()),
            in_flight: AtomicU32::new(0),
            done: done_producer,
            source: Arc::new(Moves::new(weak.clone(), done_consumer)),
            moves_started: AtomicU64::new(0),
            pumped_frees: AtomicU64::new(frees),
            retry: AtomicBool::new(false),
            #[cfg(test)]
            index_steps: AtomicU64::new(0),
            #[cfg(test)]
            after_dirty_swap: OnceLock::new(),
        })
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

    fn cell(&self, id: ResidentId) -> Option<&Cell> {
        let c = self.cells.get(id.index as usize)?;
        (c.generation.load(Ordering::Acquire) == id.generation).then_some(c)
    }

    /// Where a resident is now (its location and slot address), `None` while it moves or once it is gone.
    pub fn whereabouts(&self, id: ResidentId) -> Option<(LocationId, u64)> {
        let c = self.cell(id)?;
        if c.state.load(Ordering::Acquire) != RESIDENT {
            return None;
        }
        let loc = LocationId(c.location.load(Ordering::Acquire));
        let pool = self.pool(loc)?;
        let addr = pool.address(c.slot.load(Ordering::Acquire));
        // Still the same resident at the same place (no move started in between).
        (c.state.load(Ordering::Acquire) == RESIDENT
            && c.generation.load(Ordering::Acquire) == id.generation)
            .then_some((loc, addr))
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
        let priority = self.planner.priority_of(owner);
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
        let Some(index) = self.free_cells.1.poll() else {
            self.pools[t].give_back(slot, claim);
            return Err(MoveError::NoRoom);
        };
        let c = &self.cells[index as usize];
        let generation = c.generation.load(Ordering::Acquire);
        c.owner.store(
            (u64::from(owner.slot) << 32) | u64::from(owner.generation),
            Ordering::Release,
        );
        c.priority.store(priority.0, Ordering::Release);
        c.home.store(home.0, Ordering::Release);
        c.location
            .store(self.pools[t].location.0, Ordering::Release);
        c.slot.store(slot, Ordering::Release);
        c.cancelled.store(false, Ordering::Release);
        c.put_claim(claim);
        c.clear_handler();
        c.handler
            .store(Box::into_raw(Box::new(on_moved)), Ordering::Release);
        c.state.store(RESIDENT, Ordering::Release);
        self.mark_dirty(index);
        Ok(ResidentId { index, generation })
    }

    /// Releases a resident: its slot goes back to its pool now, or, while it moves, both slots go back once the copy
    /// completed (its owner hears a cancelled move).
    pub fn release(&self, id: ResidentId) -> bool {
        let Some(c) = self.cell(id) else { return false };
        loop {
            match c.state.load(Ordering::Acquire) {
                RESIDENT => {
                    if c.state
                        .compare_exchange(RESIDENT, BUSY, Ordering::AcqRel, Ordering::Acquire)
                        .is_ok()
                    {
                        let loc = LocationId(c.location.load(Ordering::Acquire));
                        if let (Some(pool), Some(claim)) = (self.pool(loc), c.take_claim()) {
                            pool.give_back(c.slot.load(Ordering::Acquire), claim);
                        }
                        self.free_cell(id.index);
                        return true;
                    }
                }
                MOVING | BUSY => {
                    c.cancelled.store(true, Ordering::Release);
                    // The move's end sees the flag (it reads it after leaving MOVING only through `finish`).
                    return true;
                }
                _ => return false,
            }
        }
    }

    fn free_cell(&self, index: u32) {
        let c = &self.cells[index as usize];
        c.clear_handler();
        c.location.store(NO_LOCATION, Ordering::Release);
        c.generation.fetch_add(1, Ordering::AcqRel);
        c.state.store(FREE, Ordering::Release);
        self.mark_dirty(index);
        let _ = self.free_cells.0.offer(index);
    }

    /// Moves a resident to `to`, which becomes its home (an explicit move; planned ones come from placement,
    /// give-back and bring-back, and keep the home).
    pub fn move_to(&self, id: ResidentId, to: LocationId) -> Result<(), MoveError> {
        let c = self.cell(id).ok_or(MoveError::NotResident)?;
        if c.state
            .compare_exchange(RESIDENT, MOVING, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err(MoveError::NotResident);
        }
        let home = c.home.swap(to.0, Ordering::AcqRel);
        self.mark_dirty(id.index);
        self.start_move(id, to, false).inspect_err(|_| {
            c.home.store(home, Ordering::Release);
            c.state.store(RESIDENT, Ordering::Release);
            self.mark_dirty(id.index);
            if c.cancelled.swap(false, Ordering::AcqRel) {
                self.release(id);
            }
        })
    }

    /// Runs `f` with the resident's location and slot address while no move can start (the owner reads or writes
    /// its data there); `None` while it moves or once it is gone. Keep `f` short: planned moves skip it meanwhile.
    pub fn with<R>(&self, id: ResidentId, f: impl FnOnce(LocationId, u64) -> R) -> Option<R> {
        let c = self.cell(id)?;
        c.state
            .compare_exchange(RESIDENT, BUSY, Ordering::AcqRel, Ordering::Acquire)
            .ok()?;
        self.mark_dirty(id.index);
        let r = (c.generation.load(Ordering::Acquire) == id.generation).then(|| {
            let loc = LocationId(c.location.load(Ordering::Acquire));
            let addr = self
                .pool(loc)
                .map_or(0, |p| p.address(c.slot.load(Ordering::Acquire)));
            f(loc, addr)
        });
        c.state.store(RESIDENT, Ordering::Release);
        self.mark_dirty(id.index);
        // A release that came while it was busy.
        if c.cancelled.swap(false, Ordering::AcqRel) {
            self.release(id);
        }
        r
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
                let task = Box::new(MoveTask {
                    resident: id,
                    bytes,
                    from,
                    source: Some(source),
                    stage,
                    dest,
                    retired,
                    give_back,
                });
                if let Err(task) = self.moves.0.offer(task) {
                    // An unbounded queue never refuses; finish at once if it did.
                    self.finish(*task);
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
        let mut finished = 0;
        let mut keep = Vec::new();
        let limit = self.moves.1.size_long();
        let mut n = 0;
        while n < limit {
            let Some(mut task) = self.moves.1.poll() else {
                break;
            };
            n += 1;
            if !task.retired.retired() {
                keep.push(task);
                continue;
            }
            if let Some(stage) = task.stage.take() {
                // The first hop is done: the source goes back, the staging slot is copied on to the destination.
                if let Some(source) = task.source.replace(stage) {
                    self.free_source(source, task.give_back);
                }
                let from = task.source.as_ref().map(|h| (h.location, h.slot));
                match from.map(|f| self.copy(f, (task.dest.location, task.dest.slot), task.bytes)) {
                    Some(Ok(r)) => {
                        task.retired = r;
                        keep.push(task);
                    }
                    _ => {
                        // Could not go on: the data stays in the staging slot, which becomes the resident's.
                        if let Some(staged) = task.source.take() {
                            let dest = std::mem::replace(&mut task.dest, staged);
                            self.return_slot(dest);
                        }
                        self.finish_task(*task);
                        finished += 1;
                    }
                }
                continue;
            }
            self.finish(*task);
            finished += 1;
        }
        for t in keep {
            if let Err(t) = self.moves.0.offer(t) {
                self.finish(*t);
            }
        }
        self.bring_back();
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

    /// The copy to the destination completed: the source goes back, the resident is at the destination.
    fn finish(&self, mut task: MoveTask) {
        if let Some(source) = task.source.take() {
            self.free_source(source, task.give_back);
        }
        if let Some(stage) = task.stage.take() {
            self.return_slot(stage);
        }
        self.finish_task(task);
    }

    /// Makes the resident live at `task.dest` (or gives the destination back if it was released meanwhile) and
    /// queues its owner's completion.
    fn finish_task(&self, task: MoveTask) {
        self.in_flight.fetch_sub(1, Ordering::AcqRel);
        let id = task.resident;
        let c = &self.cells[id.index as usize];
        let cancelled = c.cancelled.load(Ordering::Acquire);
        let dest = task.dest;
        let to = dest.location;
        let done = MoveDone {
            resident: id,
            owner: c.owner(),
            from: task.from,
            to,
            cancelled,
        };
        let handler = c.handler();
        if cancelled {
            self.return_slot(dest);
            self.free_cell(id.index);
        } else {
            c.location.store(to.0, Ordering::Release);
            c.slot.store(dest.slot, Ordering::Release);
            c.put_claim(dest.claim);
            c.state.store(RESIDENT, Ordering::Release);
            self.mark_dirty(id.index);
            // A release that came between the flag's read and now: honour it.
            if c.cancelled.swap(false, Ordering::AcqRel) {
                self.release(id);
            }
        }
        if let Some(h) = handler
            && let Err((h, done)) = self.done.offer((h, done))
        {
            // An unbounded queue never refuses; deliver inline if it did rather than dropping the completion.
            h(done);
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
            if let Some(hook) = self.after_dirty_swap.get() {
                hook(index);
            }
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

    #[cfg(test)]
    #[inline]
    fn record_index_step(&self) {
        self.index_steps.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(not(test))]
    #[inline]
    fn record_index_step(&self) {}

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
            self.record_index_step();
            let c = &self.cells[index];
            if c.state
                .compare_exchange(RESIDENT, MOVING, Ordering::AcqRel, Ordering::Acquire)
                .is_err()
            {
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            let cur_loc = LocationId(c.location.load(Ordering::Acquire));
            let cur_prio = c.priority.load(Ordering::Acquire);
            let generation = c.generation.load(Ordering::Acquire);
            let id = ResidentId {
                index: index as u32,
                generation,
            };
            // Verify location and priority match the heap entry (guards against concurrent
            // release + cell reuse between `drain_dirty` and the CAS).
            if cur_loc != loc || cur_prio != prio {
                c.state.store(RESIDENT, Ordering::Release);
                if c.cancelled.swap(false, Ordering::AcqRel) {
                    self.release(id);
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
            c.state.store(RESIDENT, Ordering::Release);
            if c.cancelled.swap(false, Ordering::AcqRel) {
                self.release(id);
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
            self.record_index_step();
            let c = &self.cells[index];
            if c.state
                .compare_exchange(RESIDENT, MOVING, Ordering::AcqRel, Ordering::Acquire)
                .is_err()
            {
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            let home = LocationId(c.home.load(Ordering::Acquire));
            let loc = LocationId(c.location.load(Ordering::Acquire));
            let cur_prio = c.priority.load(Ordering::Acquire);
            let generation = c.generation.load(Ordering::Acquire);
            let id = ResidentId {
                index: index as u32,
                generation,
            };
            if self.tier(home) != Some(home_tier)
                || !self.tier(loc).is_some_and(|lt| home_tier < lt)
                || cur_prio != prio
            {
                c.state.store(RESIDENT, Ordering::Release);
                if c.cancelled.swap(false, Ordering::AcqRel) {
                    self.release(id);
                }
                idx.refresh_cell(self, index);
                idx.drain_dirty(self);
                continue;
            }
            idx.sync_cell(index, None, None, Some(home_tier));
            if self.start_move(id, home, false).is_err() {
                c.state.store(RESIDENT, Ordering::Release);
                if c.cancelled.swap(false, Ordering::AcqRel) {
                    self.release(id);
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
        while self.moves.1.poll().is_some() {}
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
/// Driving the moves ([`Mover::pump`]: asking each copy whether it retired, starting second hops, bringing spilled
/// residents home) is heavy work (a device query per copy in flight, reconciling resident heaps, copy submissions), and a
/// pull used to do it at every visit, so it is a frame's work: `request` and `pull` only hand out the completions that
/// are done. When a pump is due ([`Mover::pump_due`]), `request` pushes the source's one *pump frame*, whose `execute`
/// pumps on whichever worker it is routed to; once it has run, the frame goes home and the next `request` may push it
/// again. A pump is long work (a device query per copy, reconciling resident heaps, copy submissions), so the frame leaves only
/// through a `request`'s push. A `pull` neither pushes it nor hands it out (a worker handed it by a pull would run it
/// with the handle's lock held). A worker that has
/// no pump to run sees no frame. A pump that finished nothing is followed by a window of time (16 us, doubling to 100 us:
/// [`KeyPacing`]) in which a visit pushes the frame again only for something new, while the mover only polls (copies in
/// flight, a resident that could not be brought home); a freed slot, a new move or a find ends the window.
///
/// A finished move only enqueues its completion; the next worker `request` (or `pull`) that enters the source hands it
/// out, so no producer thread pushes.
pub struct Moves {
    mover: Weak<Mover>,
    downstream: OnceLock<Arc<dyn LatticeReceiver>>,
    /// What only the worker inside the source touches.
    inside: SourceCell<Inside>,
    complete: AtomicBool,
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
    /// The completion a `stop` refused, kept at the head: the next hand-out starts with it.
    held: Option<(MoveHandler, MoveDone)>,
    /// The single consumer end of the mover's unbounded completion queue.
    done: Consumer<(MoveHandler, MoveDone), Single>,
}

impl fmt::Debug for Moves {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Moves").finish_non_exhaustive()
    }
}

impl Moves {
    fn new(mover: Weak<Mover>, done: Consumer<(MoveHandler, MoveDone), Single>) -> Self {
        Moves {
            key: KeySlot::with_key(PumpFrame::new(mover.clone())),
            pacing: KeyPacing::new(),
            events: AtomicU64::new(0),
            mover,
            downstream: OnceLock::new(),
            inside: SourceCell::new(Inside {
                demand: 0,
                held: None,
                done,
            }),
            complete: AtomicBool::new(false),
        }
    }

    fn frame(handler: MoveHandler, done: MoveDone) -> FrameBox {
        let id = euhedral_hashing::hasher_api::mix_with_zero_check(
            (u64::from(done.owner.slot) << 32) | u64::from(done.owner.generation),
        );
        RunnableFrame::new(id, Arc::new(move || handler(done))).into_box()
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
            return 0;
        }
        let mut n = 0;
        while n < demand {
            let Some((handler, done)) = inside.held.take().or_else(|| inside.done.poll()) else {
                break;
            };
            let frame = Self::frame(handler.clone(), done);
            if stop(&frame) {
                inside.held = Some((handler, done));
                break;
            }
            consumer(frame);
            n += 1;
        }
        n
    }

    /// Pushes the queued completions (the held head first) within the demand a `request` banked. Only `request` calls it.
    fn push_banked(&self, inside: &mut Inside) {
        let Some(downstream) = self.downstream.get() else {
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
        if self.complete.load(Ordering::Acquire) || self.downstream.get().is_none() {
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
        let Some(downstream) = self.downstream.get() else {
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
        if self.complete.load(Ordering::Acquire) {
            downstream.on_complete();
            return;
        }
        if self.downstream.set(downstream.clone()).is_ok() {
            downstream.add_upstream(self);
        }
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
        if demand == 0 || self.complete.load(Ordering::Acquire) {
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
        if !self.complete.swap(true, Ordering::AcqRel)
            && let Some(d) = self.downstream.get()
        {
            d.on_complete();
        }
    }

    fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::planner::{LocationKind, LocationSpec, OwnerSpec, Scope};
    use std::collections::BTreeMap;
    use std::sync::atomic::AtomicUsize;
    use std::time::{Duration, Instant};

    const SLOT: u64 = 4096;

    struct StopGuard<'a>(&'a AtomicBool);

    impl Drop for StopGuard<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    #[allow(
        clippy::disallowed_methods,
        reason = "test-only deadline-bounded gate helper yields while waiting for another thread"
    )]
    fn wait_until(deadline: Instant, stop: &AtomicBool, what: &str, pred: impl Fn() -> bool) {
        while !pred() {
            assert!(
                !stop.load(Ordering::Acquire),
                "aborted while waiting for {what}"
            );
            assert!(
                Instant::now() < deadline,
                "hang guard expired waiting for {what}"
            );
            std::thread::yield_now();
        }
    }

    #[derive(Debug)]
    struct CopyGate {
        armed: AtomicBool,
        entered: AtomicBool,
        proceed: AtomicBool,
        stop: AtomicBool,
        deadline: Instant,
    }

    impl CopyGate {
        fn new(deadline: Instant) -> Arc<Self> {
            Arc::new(Self {
                armed: AtomicBool::new(false),
                entered: AtomicBool::new(false),
                proceed: AtomicBool::new(false),
                stop: AtomicBool::new(false),
                deadline,
            })
        }

        fn arm(&self) {
            self.stop.store(false, Ordering::Release);
            self.entered.store(false, Ordering::Release);
            self.proceed.store(false, Ordering::Release);
            self.armed.store(true, Ordering::Release);
        }

        fn wait_entered(&self, what: &str) {
            wait_until(self.deadline, &self.stop, what, || {
                self.entered.load(Ordering::Acquire)
            });
        }

        fn release(&self) {
            self.proceed.store(true, Ordering::Release);
        }
    }

    #[derive(Debug)]
    struct ImmediateCopier {
        pairs: Vec<(LocationId, LocationId)>,
        fail_next: AtomicBool,
        gate: OnceLock<Arc<CopyGate>>,
    }

    impl ImmediateCopier {
        fn new(pairs: Vec<(LocationId, LocationId)>) -> Self {
            Self {
                pairs,
                fail_next: AtomicBool::new(false),
                gate: OnceLock::new(),
            }
        }
    }

    impl Copier for ImmediateCopier {
        fn joins(&self, from: LocationId, to: LocationId) -> bool {
            self.pairs.contains(&(from, to))
        }

        unsafe fn start(
            &self,
            _from: LocationId,
            src: u64,
            _to: LocationId,
            dst: u64,
            bytes: u64,
        ) -> Result<Box<dyn Retired>, CopyError> {
            if let Some(gate) = self.gate.get()
                && gate.armed.swap(false, Ordering::AcqRel)
            {
                gate.entered.store(true, Ordering::Release);
                wait_until(gate.deadline, &gate.stop, "copy gate release", || {
                    gate.proceed.load(Ordering::Acquire)
                });
            }
            if self.fail_next.swap(false, Ordering::AcqRel) {
                return Err(CopyError {
                    what: "injected failure".into(),
                });
            }
            // SAFETY: mover leases valid non-overlapping host slots of `bytes` each.
            unsafe {
                std::ptr::copy_nonoverlapping(src as *const u8, dst as *mut u8, bytes as usize);
            }
            Ok(Box::new(|| true))
        }
    }

    struct TestRig {
        planner: Arc<Planner>,
        locations: [LocationId; 3],
        pools: Vec<Arc<TierPool>>,
        copier: Arc<ImmediateCopier>,
        mover: Arc<Mover>,
        _memory: Vec<Vec<u8>>,
    }

    fn make_rig(slots: [u32; 3], residents: u32) -> TestRig {
        let cap = |n: u32| u64::from(n) * SLOT;
        let planner = Planner::new([
            LocationSpec {
                kind: LocationKind::Device { ordinal: 0 },
                capacity: cap(slots[0]),
                reserve: 0,
            },
            LocationSpec {
                kind: LocationKind::HostPinned,
                capacity: cap(slots[1]),
                reserve: 0,
            },
            LocationSpec {
                kind: LocationKind::HostPageable,
                capacity: cap(slots[2]),
                reserve: 0,
            },
        ]);
        let locations = [LocationId(0), LocationId(1), LocationId(2)];
        let pool_owner = planner.open_owner(OwnerSpec::new("pools", Priority(1), Scope::Process));
        let mut memory = Vec::new();
        let mut pools = Vec::new();
        for (&loc, n) in locations.iter().zip(slots) {
            let block = vec![0u8; (SLOT as usize) * (n as usize)];
            let base = block.as_ptr() as u64;
            memory.push(block);
            pools.push(TierPool::new(&planner, pool_owner, loc, base, SLOT, n).unwrap());
        }
        let [a, b, c] = locations;
        let copier = Arc::new(ImmediateCopier::new(vec![(a, b), (b, a), (b, c), (c, b)]));
        let mover = Mover::new(
            &planner,
            pools.clone(),
            vec![copier.clone()],
            Some(b),
            residents,
        );
        TestRig {
            planner,
            locations,
            pools,
            copier,
            mover,
            _memory: memory,
        }
    }

    fn noop() -> MoveHandler {
        Arc::new(|_| {})
    }

    fn settle(mover: &Mover) {
        for _ in 0..32 {
            mover.pump();
            if mover.in_flight() == 0 {
                return;
            }
        }
        panic!("moves did not settle");
    }

    /// Reconciles pending dirty cells and verifies that every heap entry and waiting counter in
    /// `ResidentIndex` matches a ground-truth scan of `mover.cells` with zero stale entries.
    fn assert_index_matches_cells(mover: &Mover) {
        assert_eq!(
            mover.dirty_pushing.load(Ordering::Acquire),
            0,
            "dirty_pushing must return to zero when settled"
        );
        let mut idx = mover
            .index
            .try_claim()
            .expect("single-threaded invariant check must claim index");
        assert!(
            idx.deferred_evict.is_none(),
            "deferred_evict must be empty when settled"
        );
        idx.drain_dirty(mover);
        assert_eq!(
            mover.dirty_head.load(Ordering::Acquire),
            NO_CELL,
            "dirty stack must be empty after drain_dirty"
        );
        for (i, c) in mover.cells.iter().enumerate() {
            assert!(
                !c.dirty.load(Ordering::Acquire),
                "cell {i} must not remain dirty after drain_dirty"
            );
        }

        let tiers = mover.pools.len();
        let mut exp_evict: Vec<BTreeMap<usize, (u16, usize)>> = vec![BTreeMap::new(); tiers];
        let mut exp_spilled: Vec<BTreeMap<usize, Reverse<(u16, usize)>>> =
            vec![BTreeMap::new(); tiers];
        let mut exp_waiting = vec![0usize; tiers];

        for (i, c) in mover.cells.iter().enumerate() {
            let state = c.state.load(Ordering::Acquire);
            let loc_tier = mover.tier(LocationId(c.location.load(Ordering::Acquire)));
            let home_tier = mover.tier(LocationId(c.home.load(Ordering::Acquire)));
            let prio = c.priority.load(Ordering::Acquire);
            match state {
                RESIDENT => {
                    let lt = loc_tier.expect("RESIDENT cell has a valid tier");
                    exp_evict[lt].insert(i, (prio, i));
                    assert_eq!(idx.cell_evict_tier[i], Some(lt));
                    if let Some(ht) = home_tier
                        && ht < lt
                    {
                        exp_spilled[ht].insert(i, Reverse((prio, i)));
                        assert_eq!(idx.cell_spilled_home[i], Some(ht));
                    } else {
                        assert_eq!(idx.cell_spilled_home[i], None);
                    }
                    assert_eq!(idx.cell_waiting_home[i], None);
                }
                BUSY | MOVING => {
                    assert_eq!(idx.cell_evict_tier[i], None);
                    assert_eq!(idx.cell_spilled_home[i], None);
                    if let (Some(ht), Some(lt)) = (home_tier, loc_tier)
                        && ht < lt
                    {
                        exp_waiting[ht] += 1;
                        assert_eq!(idx.cell_waiting_home[i], Some(ht));
                    } else {
                        assert_eq!(idx.cell_waiting_home[i], None);
                    }
                }
                FREE => {
                    assert_eq!(idx.cell_evict_tier[i], None);
                    assert_eq!(idx.cell_spilled_home[i], None);
                    assert_eq!(idx.cell_waiting_home[i], None);
                }
                other => panic!("unexpected cell state {other}"),
            }
        }

        for t in 0..tiers {
            let got_evict: BTreeMap<usize, (u16, usize)> =
                idx.evictable[t].iter().map(|(s, &k)| (s, k)).collect();
            assert_eq!(got_evict, exp_evict[t], "evictable[{t}] mismatch");

            let got_spilled: BTreeMap<usize, Reverse<(u16, usize)>> =
                idx.spilled[t].iter().map(|(s, &k)| (s, k)).collect();
            assert_eq!(got_spilled, exp_spilled[t], "spilled[{t}] mismatch");

            assert_eq!(
                idx.waiting_spilled[t], exp_waiting[t],
                "waiting_spilled[{t}] mismatch"
            );
        }
    }

    #[test]
    fn resident_index_matches_ground_truth_across_all_transitions() {
        let r = make_rig([2, 2, 2], 8);
        let [a, b, c] = r.locations;
        let lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));
        let mid = r
            .planner
            .open_owner(OwnerSpec::new("mid", Priority(50), Scope::Process));
        let hi = r
            .planner
            .open_owner(OwnerSpec::new("hi", Priority(90), Scope::Process));

        assert_index_matches_cells(&r.mover);

        // Place at home and trigger eviction on full tier 0.
        let r0 = r.mover.place(lo, a, SLOT, noop()).unwrap();
        let r1 = r.mover.place(mid, a, SLOT, noop()).unwrap();
        assert_index_matches_cells(&r.mover);

        // Tier 0 full: placing `hi` evicts `r0` (lowest priority) and places `hi` in tier 1.
        let r2 = r.mover.place(hi, a, SLOT, noop()).unwrap();
        assert_index_matches_cells(&r.mover);
        settle(&r.mover);
        assert_index_matches_cells(&r.mover);
        assert_eq!(r.mover.whereabouts(r2).unwrap().0, a);
        assert_eq!(r.mover.whereabouts(r0).unwrap().0, b);

        // Two-hop move from a -> c through staging b, including failure rollback.
        r.copier.fail_next.store(true, Ordering::Release);
        assert!(r.mover.move_to(r2, c).is_err());
        assert_index_matches_cells(&r.mover);

        r.mover.move_to(r2, c).unwrap();
        assert_index_matches_cells(&r.mover);
        settle(&r.mover);
        assert_index_matches_cells(&r.mover);
        assert_eq!(r.mover.whereabouts(r2).unwrap().0, c);
        // `r0` (spilled from a) should have been brought back to a when `r2` left a.
        assert_eq!(r.mover.whereabouts(r0).unwrap().0, a);

        // `with` transitions RESIDENT -> BUSY -> RESIDENT, and a release while BUSY cleans up.
        r.mover
            .with(r0, |_, _| {
                assert_index_matches_cells(&r.mover);
                assert!(r.mover.release(r0));
            })
            .unwrap();
        assert_index_matches_cells(&r.mover);
        assert!(r.mover.whereabouts(r0).is_none());

        // Release while MOVING cancels cleanly and frees cell.
        r.mover.move_to(r1, b).unwrap();
        assert_index_matches_cells(&r.mover);
        assert!(r.mover.release(r1));
        settle(&r.mover);
        assert_index_matches_cells(&r.mover);

        // Cell reuse across generations with a different priority and home.
        let reused = r.mover.place(hi, a, SLOT, noop()).unwrap();
        assert_index_matches_cells(&r.mover);

        // Give-back spills and retires slots; restore brings them back.
        r.mover.give_back(GiveBack {
            owner: lo,
            location: a,
            bytes: 2 * SLOT,
        });
        assert_index_matches_cells(&r.mover);
        settle(&r.mover);
        assert_index_matches_cells(&r.mover);
        assert_eq!(r.mover.whereabouts(reused).unwrap().0, b);

        assert_eq!(r.mover.restore(), 2);
        settle(&r.mover);
        assert_index_matches_cells(&r.mover);
        assert_eq!(r.mover.whereabouts(reused).unwrap().0, a);

        // Cleanup all remaining residents.
        assert!(r.mover.release(reused));
        assert!(r.mover.release(r2));
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn evict_and_bring_back_preserve_exact_priority_and_index_tie_breaking() {
        let r = make_rig([3, 6, 6], 16);
        let [a, b, _] = r.locations;
        let same_lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(20), Scope::Process));
        let same_hi = r
            .planner
            .open_owner(OwnerSpec::new("hi", Priority(80), Scope::Process));

        // Occupy cells 0, 1, 2 at tier 0 with equal priority 20.
        let c0 = r.mover.place(same_lo, a, SLOT, noop()).unwrap();
        let c1 = r.mover.place(same_lo, a, SLOT, noop()).unwrap();
        let c2 = r.mover.place(same_lo, a, SLOT, noop()).unwrap();
        assert!(c0.index < c1.index && c1.index < c2.index);

        // Give-back 1 slot: among equal priorities, lowest cell index (`c0`) must be evicted first.
        r.mover.give_back(GiveBack {
            owner: same_lo,
            location: a,
            bytes: SLOT,
        });
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(c0).unwrap().0, b);
        assert_eq!(r.mover.whereabouts(c1).unwrap().0, a);
        assert_eq!(r.mover.whereabouts(c2).unwrap().0, a);

        // Give-back 1 more slot: `c1` must be evicted before `c2`.
        r.mover.give_back(GiveBack {
            owner: same_lo,
            location: a,
            bytes: SLOT,
        });
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(c1).unwrap().0, b);
        assert_eq!(r.mover.whereabouts(c2).unwrap().0, a);

        // Now `c0` (index 0) and `c1` (index 1) are both spilled from tier `a` at priority 20.
        // Restore 1 slot: among equal priorities, highest cell index (`c1`) must come back first
        // (matching `Iterator::max_by_key`).
        assert_eq!(r.pools[0].restore(&r.planner, 1), 1);
        settle(&r.mover);
        assert_eq!(
            r.mover.whereabouts(c1).unwrap().0,
            a,
            "highest index wins bring-back tie"
        );
        assert_eq!(r.mover.whereabouts(c0).unwrap().0, b);

        // Spill `c1` again, and also spill a higher-priority resident `h` at a higher index:
        // higher priority must come back before lower priority.
        r.mover.give_back(GiveBack {
            owner: same_lo,
            location: a,
            bytes: 2 * SLOT,
        });
        settle(&r.mover);
        assert_eq!(r.pools[0].free(), 0);
        // `c0`, `c1`, `c2` are all in `b`. Restore 1 slot and place `same_hi`, then give-back to spill `h` too.
        assert_eq!(r.pools[0].restore(&r.planner, 1), 1);
        let h = r.mover.place(same_hi, a, SLOT, noop()).unwrap();
        assert_eq!(r.mover.whereabouts(h).unwrap().0, a);
        r.mover.give_back(GiveBack {
            owner: same_hi,
            location: a,
            bytes: SLOT,
        });
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(h).unwrap().0, b);

        // Restore 1 slot: `h` (priority 80) beats `c0`, `c1`, `c2` (priority 20).
        assert_eq!(r.pools[0].restore(&r.planner, 1), 1);
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(h).unwrap().0, a);
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn idle_pump_evict_bring_back_and_give_back_do_not_scan_all_residents() {
        const R: u32 = 512;
        const K: u32 = 32;
        let r = make_rig([R, R, R], R);
        let [a, b, _] = r.locations;

        // Fill tier 0 with R residents across varied priorities.
        let owners: Vec<_> = (0..16u16)
            .map(|p| {
                r.planner.open_owner(OwnerSpec::new(
                    "tier-owner",
                    Priority(10 + p * 5),
                    Scope::Process,
                ))
            })
            .collect();
        let mut ids = Vec::with_capacity(R as usize);
        for i in 0..R {
            ids.push(
                r.mover
                    .place(owners[(i as usize) % owners.len()], a, SLOT, noop())
                    .unwrap(),
            );
        }

        // Initial pump reconciles the placed residents into the heaps.
        r.mover.pump();
        let cap_before = {
            let idx = r.mover.index.try_claim().unwrap();
            (
                idx.evictable[0].capacity(),
                idx.evictable[0].slot_capacity(),
                idx.spilled[0].capacity(),
                idx.spilled[0].slot_capacity(),
            )
        };

        // 1. Idle pumps with R residents must touch zero resident cells.
        r.mover.index_steps.store(0, Ordering::Relaxed);
        for _ in 0..16 {
            r.mover.pump();
        }
        assert_eq!(
            r.mover.index_steps.load(Ordering::Relaxed),
            0,
            "idle pumps must not scan all {R} residents"
        );

        // 2. Evicting K residents via give-back must scale with O(K), not O(K * R).
        r.mover.index_steps.store(0, Ordering::Relaxed);
        r.mover.give_back(GiveBack {
            owner: owners[0],
            location: a,
            bytes: u64::from(K) * SLOT,
        });
        let evict_steps = r.mover.index_steps.load(Ordering::Relaxed);
        assert_eq!(r.mover.in_flight(), K);
        assert!(
            evict_steps <= u64::from(K) * 4,
            "give_back of {K} from {R} residents took {evict_steps} steps"
        );
        settle(&r.mover);
        // Verify the K evicted residents are in tier b.
        let at_b = ids
            .iter()
            .filter(|id| r.mover.whereabouts(**id).unwrap().0 == b)
            .count();
        assert_eq!(at_b, K as usize);

        // 3. Restoring K slots and bringing back K spilled residents must scale with O(K), not O(K * R).
        assert_eq!(r.mover.restore(), K);
        r.mover.index_steps.store(0, Ordering::Relaxed);
        r.mover.pump();
        let bring_back_steps = r.mover.index_steps.load(Ordering::Relaxed);
        assert_eq!(r.mover.in_flight(), K);
        assert!(
            bring_back_steps <= u64::from(K) * 4,
            "bring_back of {K} among {R} residents took {bring_back_steps} steps"
        );
        settle(&r.mover);
        assert!(
            ids.iter()
                .all(|id| r.mover.whereabouts(*id).unwrap().0 == a)
        );

        // 4. Preallocated IndexedHeaps never reallocated in steady state.
        let cap_after = {
            let idx = r.mover.index.try_claim().unwrap();
            (
                idx.evictable[0].capacity(),
                idx.evictable[0].slot_capacity(),
                idx.spilled[0].capacity(),
                idx.spilled[0].slot_capacity(),
            )
        };
        assert_eq!(
            cap_before, cap_after,
            "heaps must not allocate in steady state"
        );
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn contended_evict_and_bring_back_handoff_drops_no_work() {
        let r = make_rig([1, 2, 2], 8);
        let [a, b, _] = r.locations;
        let lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));
        let low = r.mover.place(lo, a, SLOT, noop()).unwrap();

        // Hold the index claim to exercise the contended handoff path deterministically on one thread.
        // Use `give_back = true` so tier `a`'s slot retires and `low` stays in `b` until restored.
        let mut guard = r.mover.index.try_claim().expect("uncontended");
        r.mover.request_evict(0, Priority(50), 1, true);
        assert_eq!(r.mover.in_flight(), 0, "deferred while claim is held");
        assert!(r.mover.pending_evicts_flag.load(Ordering::SeqCst));

        // Holder processes pending work and releases: the deferred eviction starts cleanly.
        r.mover.process_pending(&mut guard);
        guard.release_seq_cst();
        assert_eq!(
            r.mover.in_flight(),
            1,
            "deferred eviction executed on handoff"
        );
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(low).unwrap().0, b);

        // Restore tier `a`'s retired slot, then exercise contended `bring_back` handoff.
        assert_eq!(r.mover.restore(), 1);
        let mut guard = r.mover.index.try_claim().expect("uncontended");
        r.mover.bring_back();
        assert_eq!(
            r.mover.in_flight(),
            0,
            "bring_back deferred while claim is held"
        );
        assert!(r.mover.pending_bring_back.load(Ordering::SeqCst));

        r.mover.process_pending(&mut guard);
        guard.release_seq_cst();
        assert_eq!(
            r.mover.in_flight(),
            1,
            "deferred bring_back executed on handoff"
        );
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(low).unwrap().0, a);
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn gated_contended_handoff_and_drain_index_recheck_across_threads() {
        let r = make_rig([2, 4, 4], 16);
        let [a, b, _] = r.locations;
        let lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));
        let r0 = r.mover.place(lo, a, SLOT, noop()).unwrap();
        let r1 = r.mover.place(lo, a, SLOT, noop()).unwrap();

        let deadline = Instant::now() + Duration::from_secs(10);
        let gate = CopyGate::new(deadline);
        r.copier.gate.set(gate.clone()).expect("gate unset");

        // 1. Contended `request_evict` handoff while another thread holds `index` inside `evict_one`.
        gate.arm();
        std::thread::scope(|scope| {
            let _stop = StopGuard(&gate.stop);
            let mover = &r.mover;
            let holder = scope.spawn(move || {
                mover.give_back(GiveBack {
                    owner: lo,
                    location: a,
                    bytes: SLOT,
                });
            });
            gate.wait_entered("evict copy start");
            // `holder` is paused inside `copier.start`, holding `self.index`.
            r.mover.give_back(GiveBack {
                owner: lo,
                location: a,
                bytes: SLOT,
            });
            assert!(
                r.mover.pending_evicts_flag.load(Ordering::SeqCst),
                "second give_back must defer while index is held"
            );
            gate.release();
            holder.join().unwrap();
        });
        assert_eq!(
            r.mover.in_flight(),
            2,
            "both evictions must start with no dropped work"
        );
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(r0).unwrap().0, b);
        assert_eq!(r.mover.whereabouts(r1).unwrap().0, b);
        assert_eq!(r.pools[0].free(), 0);

        // 2. Contended `bring_back` handoff + concurrent `mark_dirty` while `index` is held.
        assert_eq!(r.pools[0].restore(&r.planner, 1), 1);
        gate.arm();
        std::thread::scope(|scope| {
            let _stop = StopGuard(&gate.stop);
            let mover = &r.mover;
            let holder = scope.spawn(move || {
                mover.pump();
            });
            gate.wait_entered("bring-back copy start");
            // Restore the second slot and mark `r0` dirty concurrently while `holder` holds `index`.
            assert_eq!(r.pools[0].restore(&r.planner, 1), 1);
            assert!(r.mover.with(r0, |loc, _| loc == b).unwrap());
            r.mover.pump();
            assert!(
                r.mover.pending_bring_back.load(Ordering::SeqCst),
                "concurrent pump must defer bring_back while index is held"
            );
            gate.release();
            holder.join().unwrap();
        });
        assert_eq!(
            r.mover.in_flight(),
            2,
            "deferred bring_back must run after holder finishes first move"
        );
        settle(&r.mover);
        assert_eq!(r.mover.pump(), 0);
        assert_eq!(r.mover.whereabouts(r0).unwrap().0, a);
        assert_eq!(r.mover.whereabouts(r1).unwrap().0, a);
        assert!(!r.mover.pump_due());
        assert_index_matches_cells(&r.mover);

        // 3. Explicit `drain_index()` post-release re-check handshake across threads.
        r.mover.give_back(GiveBack {
            owner: lo,
            location: a,
            bytes: SLOT,
        });
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(r0).unwrap().0, b);
        assert_eq!(r.mover.restore(), 1);

        let enqueued = AtomicBool::new(false);
        let stop = AtomicBool::new(false);
        std::thread::scope(|scope| {
            let _stop = StopGuard(&stop);
            let guard = r.mover.index.try_claim().expect("uncontended claim");
            let mover = &r.mover;
            let enqueued_ref = &enqueued;
            let contender = scope.spawn(move || {
                mover.bring_back();
                enqueued_ref.store(true, Ordering::Release);
            });
            wait_until(deadline, &stop, "contender bring_back deferral", || {
                enqueued.load(Ordering::Acquire)
            });
            assert_eq!(r.mover.in_flight(), 0);
            assert!(r.mover.pending_bring_back.load(Ordering::SeqCst));
            // Release without calling `process_pending`, then let `drain_index()` reclaim and drain.
            guard.release_seq_cst();
            r.mover.drain_index();
            contender.join().unwrap();
        });
        assert_eq!(
            r.mover.in_flight(),
            1,
            "drain_index() must reclaim and execute deferred bring_back"
        );
        settle(&r.mover);
        assert_eq!(r.mover.pump(), 0);
        assert_eq!(r.mover.whereabouts(r0).unwrap().0, a);
        assert!(!r.mover.pump_due());
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn concurrent_mark_dirty_evict_bring_back_and_give_back_preserve_invariants() {
        const ROUNDS: usize = 64;
        let r = make_rig([4, 8, 8], 32);
        let [a, _, _] = r.locations;
        let lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));
        let hi = r
            .planner
            .open_owner(OwnerSpec::new("hi", Priority(90), Scope::Process));

        let deadline = Instant::now() + Duration::from_secs(10);
        let stop = AtomicBool::new(false);
        let ready = AtomicUsize::new(0);
        let workers_done = AtomicBool::new(false);

        let surviving_lo = std::thread::scope(|scope| {
            let _stop = StopGuard(&stop);
            let mover = &r.mover;
            let stop_ref = &stop;
            let ready_ref = &ready;
            let done_ref = &workers_done;

            let t_lo = scope.spawn(move || {
                ready_ref.fetch_add(1, Ordering::AcqRel);
                wait_until(deadline, stop_ref, "all 4 threads ready (lo)", || {
                    ready_ref.load(Ordering::Acquire) == 4
                });
                let mut live = Vec::new();
                for _ in 0..ROUNDS {
                    if let Ok(id) = mover.place(lo, a, SLOT, noop()) {
                        let _ = mover.with(id, |_, _| {});
                        live.push(id);
                    }
                    if live.len() > 3 {
                        let old = live.remove(0);
                        let _ = mover.release(old);
                    }
                }
                live
            });

            let t_hi = scope.spawn(move || {
                ready_ref.fetch_add(1, Ordering::AcqRel);
                wait_until(deadline, stop_ref, "all 4 threads ready (hi)", || {
                    ready_ref.load(Ordering::Acquire) == 4
                });
                for _ in 0..ROUNDS {
                    if let Ok(id) = mover.place(hi, a, SLOT, noop()) {
                        let _ = mover.with(id, |_, _| {});
                        let _ = mover.release(id);
                    }
                }
            });

            let t_gb = scope.spawn(move || {
                ready_ref.fetch_add(1, Ordering::AcqRel);
                wait_until(
                    deadline,
                    stop_ref,
                    "all 4 threads ready (give_back)",
                    || ready_ref.load(Ordering::Acquire) == 4,
                );
                for round in 0..ROUNDS {
                    if round % 2 == 0 {
                        mover.give_back(GiveBack {
                            owner: lo,
                            location: a,
                            bytes: SLOT,
                        });
                    } else {
                        let _ = mover.restore();
                    }
                }
            });

            let t_pump = scope.spawn(move || {
                ready_ref.fetch_add(1, Ordering::AcqRel);
                wait_until(deadline, stop_ref, "all 4 threads ready (pump)", || {
                    ready_ref.load(Ordering::Acquire) == 4
                });
                while !done_ref.load(Ordering::Acquire) {
                    assert!(
                        !stop_ref.load(Ordering::Acquire),
                        "aborted during concurrent pump"
                    );
                    assert!(
                        Instant::now() < deadline,
                        "hang guard expired waiting for workers to finish"
                    );
                    let _ = mover.pump();
                }
            });

            let live = t_lo.join().unwrap();
            t_hi.join().unwrap();
            t_gb.join().unwrap();
            done_ref.store(true, Ordering::Release);
            t_pump.join().unwrap();
            live
        });

        // Settle all in-flight moves (including any give-back spills), restore retired slots, then
        // settle again so every surviving resident comes home to tier `a`.
        settle(&r.mover);
        let _ = r.mover.restore();
        settle(&r.mover);
        assert_eq!(r.mover.pump(), 0);
        assert_index_matches_cells(&r.mover);
        assert!(
            !r.mover.pump_due(),
            "settled mover must not remain pump_due"
        );
        for &id in &surviving_lo {
            assert_eq!(
                r.mover
                    .whereabouts(id)
                    .expect("surviving resident is live")
                    .0,
                a,
                "spilled resident must not be stranded when home tier has free slots"
            );
            assert!(r.mover.release(id));
        }
        settle(&r.mover);
        let _ = r.mover.restore();
        settle(&r.mover);
        assert_eq!(r.mover.pump(), 0);
        assert_index_matches_cells(&r.mover);
        assert_eq!(r.pools[0].free(), 4);
        assert_eq!(r.pools[1].free(), 8);
        assert_eq!(r.pools[2].free(), 8);
        assert!(r.planner.end_owner(lo).is_clean());
        assert!(r.planner.end_owner(hi).is_clean());
    }

    fn install_dirty_gate(mover: &Mover, cell: u32, gate: &Arc<CopyGate>) {
        let gate_hook = gate.clone();
        mover
            .after_dirty_swap
            .set(Arc::new(move |idx| {
                if idx == cell && gate_hook.armed.swap(false, Ordering::AcqRel) {
                    gate_hook.entered.store(true, Ordering::Release);
                    wait_until(
                        gate_hook.deadline,
                        &gate_hook.stop,
                        "dirty swap gate release",
                        || gate_hook.proceed.load(Ordering::Acquire),
                    );
                }
            }))
            .ok()
            .expect("after_dirty_swap hook unset");
    }

    #[test]
    fn mark_dirty_coalescing_window_does_not_drop_give_back() {
        let r = make_rig([1, 2, 2], 1);
        let [a, b, _] = r.locations;
        let lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));
        let old_id = r.mover.place(lo, a, SLOT, noop()).unwrap();
        assert_eq!(old_id.index, 0);
        r.mover.pump();

        let deadline = Instant::now() + Duration::from_secs(10);
        let with_gate = CopyGate::new(deadline);
        let dirty_gate = CopyGate::new(deadline);
        install_dirty_gate(&r.mover, 0, &dirty_gate);

        let new_id = std::thread::scope(|scope| {
            let _stop_with = StopGuard(&with_gate.stop);
            let _stop_dirty = StopGuard(&dirty_gate.stop);
            let mover = &r.mover;
            let with_gate_ref = &with_gate;
            with_gate.arm();
            let worker = scope.spawn(move || {
                mover
                    .with(old_id, |_, _| {
                        with_gate_ref.entered.store(true, Ordering::Release);
                        wait_until(
                            with_gate_ref.deadline,
                            &with_gate_ref.stop,
                            "with gate release",
                            || with_gate_ref.proceed.load(Ordering::Acquire),
                        );
                    })
                    .expect("old resident is live");
            });

            // Reconcile while cell 0 is BUSY so `evictable[0]` is empty and `cells[0].dirty == false`.
            with_gate.wait_entered("worker entered with(old_id)");
            r.mover.pump();

            // Pause worker right between `c.dirty.swap(true)` and `dirty_head` CAS.
            dirty_gate.arm();
            with_gate.release();
            dirty_gate.wait_entered("worker paused after dirty.swap(true)");

            // Reuse cell 0 strictly while the worker holds `cells[0].dirty == true` unpushed.
            assert!(r.mover.release(old_id));
            let new_id = r.mover.place(lo, a, SLOT, noop()).unwrap();
            assert_eq!(new_id.index, 0);

            // Strictly after `place` returned `Ok(new_id)`, order tier `a` to give back its slot.
            r.mover.give_back(GiveBack {
                owner: lo,
                location: a,
                bytes: SLOT,
            });

            dirty_gate.release();
            worker.join().unwrap();
            new_id
        });

        assert_eq!(
            r.mover.in_flight(),
            1,
            "give_back must not be dropped when mark_dirty coalesces"
        );
        settle(&r.mover);
        assert_eq!(
            r.mover.whereabouts(new_id).unwrap().0,
            b,
            "new resident must be evicted to tier b"
        );
        assert_eq!(r.pools[0].retired(), 1);
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn mark_dirty_coalescing_window_does_not_strand_spilled_resident() {
        let r = make_rig([1, 2, 2], 2);
        let [a, b, _] = r.locations;
        let lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));
        let hi = r
            .planner
            .open_owner(OwnerSpec::new("hi", Priority(90), Scope::Process));
        let old_id = r.mover.place(lo, b, SLOT, noop()).unwrap();
        let occ = r.mover.place(hi, a, SLOT, noop()).unwrap();
        assert_eq!(old_id.index, 0);
        r.mover.pump();

        let deadline = Instant::now() + Duration::from_secs(10);
        let with_gate = CopyGate::new(deadline);
        let dirty_gate = CopyGate::new(deadline);
        install_dirty_gate(&r.mover, 0, &dirty_gate);

        let new_id = std::thread::scope(|scope| {
            let _stop_with = StopGuard(&with_gate.stop);
            let _stop_dirty = StopGuard(&dirty_gate.stop);
            let mover = &r.mover;
            let with_gate_ref = &with_gate;
            with_gate.arm();
            let worker = scope.spawn(move || {
                mover
                    .with(old_id, |_, _| {
                        with_gate_ref.entered.store(true, Ordering::Release);
                        wait_until(
                            with_gate_ref.deadline,
                            &with_gate_ref.stop,
                            "with gate release",
                            || with_gate_ref.proceed.load(Ordering::Acquire),
                        );
                    })
                    .expect("old resident is live");
            });

            // Reconcile while cell 0 is BUSY at home `b` so `spilled[0]` is empty,
            // `waiting_spilled[0] == 0`, and `cells[0].dirty == false`.
            with_gate.wait_entered("worker entered with(old_id)");
            r.mover.pump();

            // Pause worker right between `c.dirty.swap(true)` and `dirty_head` CAS.
            dirty_gate.arm();
            with_gate.release();
            dirty_gate.wait_entered("worker paused after dirty.swap(true)");

            // Release `old_id` and place a spilled resident (`home = a, loc = b`) into cell 0.
            assert!(r.mover.release(old_id));
            let new_id = r.mover.place(lo, a, SLOT, noop()).unwrap();
            assert_eq!(new_id.index, 0);
            assert_eq!(r.mover.whereabouts(new_id).unwrap().0, b);

            // Release the tier `a` occupant and pump while the worker is still paused.
            assert!(r.mover.release(occ));
            r.mover.pump();
            assert!(
                r.mover.pump_due(),
                "pump_due must remain true while bring_back is deferred behind an in-flight dirty push"
            );

            dirty_gate.release();
            worker.join().unwrap();
            new_id
        });

        assert_eq!(
            r.mover.in_flight(),
            1,
            "deferred bring_back must start moving the spilled resident home once the dirty push lands"
        );
        assert!(r.mover.pump_due());
        settle(&r.mover);
        assert_eq!(r.mover.pump(), 0);
        assert_eq!(
            r.mover.whereabouts(new_id).unwrap().0,
            a,
            "spilled resident must not be stranded when its home tier has a free slot"
        );
        assert!(!r.mover.pump_due());
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn process_pending_defers_evict_when_dirty_push_is_in_flight() {
        let r = make_rig([2, 4, 4], 2);
        let [a, b, _] = r.locations;
        let lo = r
            .planner
            .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));
        let r0 = r.mover.place(lo, a, SLOT, noop()).unwrap();
        let r1 = r.mover.place(lo, a, SLOT, noop()).unwrap();
        assert_eq!(r0.index, 0);
        assert_eq!(r1.index, 1);
        r.mover.pump();

        let deadline = Instant::now() + Duration::from_secs(10);
        let copy_gate = CopyGate::new(deadline);
        let with_gate = CopyGate::new(deadline);
        let dirty_gate = CopyGate::new(deadline);
        r.copier.gate.set(copy_gate.clone()).expect("gate unset");
        install_dirty_gate(&r.mover, 0, &dirty_gate);

        let new_r0 = std::thread::scope(|scope| {
            let _stop_copy = StopGuard(&copy_gate.stop);
            let _stop_with = StopGuard(&with_gate.stop);
            let _stop_dirty = StopGuard(&dirty_gate.stop);
            let mover = &r.mover;
            let with_gate_ref = &with_gate;

            // 1. Mark cell 0 BUSY and reconcile so `evictable[0]` contains only `r1`.
            with_gate.arm();
            let worker = scope.spawn(move || {
                mover
                    .with(r0, |_, _| {
                        with_gate_ref.entered.store(true, Ordering::Release);
                        wait_until(
                            with_gate_ref.deadline,
                            &with_gate_ref.stop,
                            "with gate release",
                            || with_gate_ref.proceed.load(Ordering::Acquire),
                        );
                    })
                    .expect("r0 is live");
            });
            with_gate.wait_entered("worker entered with(r0)");
            r.mover.pump();

            // 2. Start an eviction of `r1` and pause that thread inside `copier.start` holding `index`.
            copy_gate.arm();
            let holder = scope.spawn(move || {
                mover.give_back(GiveBack {
                    owner: lo,
                    location: a,
                    bytes: SLOT,
                });
            });
            copy_gate.wait_entered("holder paused inside copier.start");

            // 3. Pause worker between `cells[0].dirty.swap(true)` and `dirty_head` CAS, then reuse cell 0.
            dirty_gate.arm();
            with_gate.release();
            dirty_gate.wait_entered("worker paused after dirty.swap(true)");

            assert!(r.mover.release(r0));
            let new_r0 = r.mover.place(lo, a, SLOT, noop()).unwrap();
            assert_eq!(new_r0.index, 0);

            // 4. Queue a second `give_back` while `holder` still holds `index` and `worker` is mid-push.
            r.mover.give_back(GiveBack {
                owner: lo,
                location: a,
                bytes: SLOT,
            });

            // 5. Let `holder` finish its first eviction and reach `process_pending` while `worker` is still paused.
            copy_gate.release();
            holder.join().unwrap();

            // 6. Now let `worker` finish `mark_dirty(0)` and drain the deferred eviction.
            dirty_gate.release();
            worker.join().unwrap();
            new_r0
        });

        assert_eq!(
            r.mover.in_flight(),
            2,
            "deferred give_back must execute once the in-flight dirty push lands"
        );
        settle(&r.mover);
        assert_eq!(r.mover.whereabouts(new_r0).unwrap().0, b);
        assert_eq!(r.mover.whereabouts(r1).unwrap().0, b);
        assert_eq!(r.pools[0].retired(), 2);
        assert_index_matches_cells(&r.mover);
    }

    #[test]
    fn two_movers_spread_pump_frame_routing_hashes() {
        const PUSHES: usize = 8;
        let rig_a = make_rig([2, 2, 2], 8);
        let rig_b = make_rig([2, 2, 2], 8);
        let mut key_a = PumpFrame::new(Arc::downgrade(&rig_a.mover));
        let mut key_b = PumpFrame::new(Arc::downgrade(&rig_b.mover));

        assert_ne!(
            key_a.header().id_hash(),
            key_b.header().id_hash(),
            "distinct Moves sources must not share a key-frame id hash"
        );
        let (mut seq_a, mut seq_b) = (Vec::with_capacity(PUSHES), Vec::with_capacity(PUSHES));
        for _ in 0..PUSHES {
            PumpFrame::arm(&mut key_a);
            PumpFrame::arm(&mut key_b);
            seq_a.push(key_a.header().routing_hash());
            seq_b.push(key_b.header().routing_hash());
        }
        assert!(!key_a.header().is_ordered(), "pump frame must be unordered");
        assert!(!key_b.header().is_ordered(), "pump frame must be unordered");
        for k in 0..PUSHES {
            assert_ne!(seq_a[k], seq_b[k], "two Moves sources collided on push {k}");
        }
        for k in 1..PUSHES {
            assert_ne!(seq_a[k - 1], seq_a[k], "mover A must advance routing hash");
            assert_ne!(seq_b[k - 1], seq_b[k], "mover B must advance routing hash");
        }
        let first_xor = seq_a[0] ^ seq_b[0];
        assert!(
            (1..PUSHES).any(|k| (seq_a[k] ^ seq_b[k]) != first_xor),
            "routing hashes across Moves sources must not differ only by a constant XOR"
        );
    }
}
