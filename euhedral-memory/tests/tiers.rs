//! Moves between tiers, without a device: three host-memory locations stand for a fast, a middle and a slow tier,
//! joined by a copier whose copies retire a few checks after they start (as an asynchronous copy does).
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
use std::collections::HashSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::time::Duration;

use euhedral_core::frames::{Failure, FrameBox, FrameHeader};
use euhedral_core::generics::{
    AbstractExecutor, AlreadyAttached, KeyPacing, LatticeReceiver, LatticeSource, LatticeTerminal,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_memory::{
    ClaimResult, Copier, CopyError, GiveBack, LocationId, LocationKind, LocationSpec, MoveDone,
    MoveError, MoveHandler, Mover, MoverOptions, MoverOptionsError, OwnerId, OwnerSpec, Planner,
    Priority, Retired, Scope, TierPool,
};

const KIB: u64 = 1 << 10;
const SLOT: u64 = 64 * KIB;

/// Copies at once but reports completion only after `delay` checks; joins the listed pairs only.
#[derive(Debug)]
struct SlowCopier {
    pairs: Vec<(LocationId, LocationId)>,
    delay: u32,
    copies: AtomicU64,
}

struct Countdown(AtomicU32);

impl Retired for Countdown {
    fn retired(&self) -> bool {
        self.0
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| n.checked_sub(1))
            .is_err()
    }
}

impl Copier for SlowCopier {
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
        // SAFETY: the mover's contract: two leased slots of host memory, `bytes` each.
        unsafe { std::ptr::copy_nonoverlapping(src as *const u8, dst as *mut u8, bytes as usize) };
        self.copies.fetch_add(1, Ordering::Relaxed);
        Ok(Box::new(Countdown(AtomicU32::new(self.delay))))
    }
}

struct Rig {
    planner: Arc<Planner>,
    locations: [LocationId; 3],
    pools: Vec<Arc<TierPool>>,
    mover: Arc<Mover>,
    pool_owner: OwnerId,
    _memory: Vec<Vec<u64>>,
}

/// Three tiers of `slots` slots each; `fast` <-> `slow` has no copier (moves between them stage through the middle).
fn rig(slots: [u32; 3], residents: u32) -> Rig {
    // Each location's budget is its tier's pool: the tiers hold all of it.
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
    let pool_owner = planner.open_owner(OwnerSpec::new("tiers", Priority(1), Scope::Process));
    let mut memory = Vec::new();
    let mut pools = Vec::new();
    for (l, n) in locations.iter().zip(slots) {
        let block = vec![0u64; (SLOT as usize / 8) * n as usize];
        let base = block.as_ptr() as u64;
        memory.push(block);
        pools.push(TierPool::new(&planner, pool_owner, *l, base, SLOT, n).unwrap());
    }
    let [a, b, c] = locations;
    let copier: Arc<dyn Copier> = Arc::new(SlowCopier {
        pairs: vec![(a, b), (b, a), (b, c), (c, b)],
        delay: 2,
        copies: AtomicU64::new(0),
    });
    let mover = Mover::new(&planner, pools.clone(), vec![copier], Some(b), residents);
    Rig {
        planner,
        locations,
        pools,
        mover,
        pool_owner,
        _memory: memory,
    }
}

/// Writes `seed`'s pattern into the resident's slot (no move meanwhile).
fn put(m: &Mover, id: euhedral_memory::ResidentId, seed: u64) -> bool {
    m.with(id, |_, addr| fill(addr, seed)).is_some()
}

/// Whether the resident's slot holds `seed`'s pattern, and where it is.
fn check(m: &Mover, id: euhedral_memory::ResidentId, seed: u64) -> Option<(LocationId, bool)> {
    m.with(id, |l, addr| (l, holds(addr, seed)))
}

fn fill(addr: u64, seed: u64) {
    // SAFETY: a slot of the rig's host memory, SLOT bytes.
    let words = unsafe { std::slice::from_raw_parts_mut(addr as *mut u64, (SLOT / 8) as usize) };
    for (i, w) in words.iter_mut().enumerate() {
        *w = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ i as u64;
    }
}

fn holds(addr: u64, seed: u64) -> bool {
    // SAFETY: as in `fill`.
    let words = unsafe { std::slice::from_raw_parts(addr as *const u64, (SLOT / 8) as usize) };
    words
        .iter()
        .enumerate()
        .all(|(i, w)| *w == seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ i as u64)
}

fn held(p: &Planner, name: &str, l: LocationId) -> u64 {
    p.snapshot().owner(name, l)
}

fn quiet() -> MoveHandler {
    Arc::new(|_| {})
}

fn settle(m: &Mover) {
    for _ in 0..100 {
        m.pump();
        if m.in_flight() == 0 {
            return;
        }
    }
    panic!("moves did not finish");
}

#[test]
fn moves_between_every_pair_keep_the_bytes_and_the_accounts() {
    let r = rig([2, 2, 2], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let [a, b, c] = r.locations;
    let id = r.mover.place(o, a, SLOT, quiet()).unwrap();
    assert_eq!(r.mover.whereabouts(id).unwrap().0, a);
    assert!(put(&r.mover, id, 7));
    assert_eq!(held(&r.planner, "consumer", a), SLOT);
    for to in [b, c, a, c, b, a] {
        let from = r.mover.whereabouts(id).unwrap().0;
        r.mover.move_to(id, to).unwrap();
        // In flight: the destination is the owner's already, the source still is.
        assert_eq!(
            held(&r.planner, "consumer", to),
            SLOT,
            "{from:?} -> {to:?}: the destination is claimed first"
        );
        assert_eq!(
            held(&r.planner, "consumer", from),
            SLOT,
            "{from:?} -> {to:?}: the source is kept while copying"
        );
        assert!(
            r.mover.whereabouts(id).is_none(),
            "moving: no address to read"
        );
        settle(&r.mover);
        let (now, intact) = check(&r.mover, id, 7).unwrap();
        assert_eq!(now, to);
        assert!(intact, "{from:?} -> {to:?}: the bytes came along");
        for l in r.locations {
            assert_eq!(
                held(&r.planner, "consumer", l),
                if l == to { SLOT } else { 0 }
            );
        }
    }
    // The location totals never moved: the pools' slots changed hands only.
    for (pool, l) in r.pools.iter().zip(r.locations) {
        assert_eq!(
            r.planner.snapshot().used(l),
            u64::from(pool.capacity()) * SLOT
        );
    }
    assert!(r.mover.release(id));
    for pool in &r.pools {
        assert_eq!(pool.free(), pool.capacity());
    }
    assert_eq!(held(&r.planner, "consumer", a), 0);
}

#[test]
fn a_move_released_midway_gives_both_slots_back() {
    let r = rig([2, 2, 2], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let [a, b, _] = r.locations;
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    let s = seen.clone();
    let id = r
        .mover
        .place(o, a, SLOT, Arc::new(move |d| s.lock().unwrap().push(d)))
        .unwrap();
    r.mover.move_to(id, b).unwrap();
    assert!(r.mover.release(id), "released while the copy runs");
    settle(&r.mover);
    // The completion, as a frame of the mover's source.
    let source = r.mover.moves();
    let n = source.pull(
        &mut |f| {
            DefaultExecutor::new().run(f);
        },
        &mut |_| false,
        8,
    );
    assert_eq!(n, 1);
    let done = seen.lock().unwrap().clone();
    assert!(done[0].cancelled && done[0].from == a && done[0].to == b);
    for l in r.locations {
        assert_eq!(held(&r.planner, "consumer", l), 0);
    }
    for pool in &r.pools {
        assert_eq!(pool.free(), pool.capacity());
    }
    assert!(r.mover.whereabouts(id).is_none());
    assert_eq!(r.mover.move_to(id, a), Err(MoveError::NotResident));
}

#[test]
fn a_higher_priority_resident_evicts_a_lower_one_and_spilled_ones_come_back() {
    let r = rig([2, 4, 4], 8);
    let [a, b, _] = r.locations;
    let lo = r
        .planner
        .open_owner(OwnerSpec::new("low", Priority(10), Scope::Process));
    let hi = r
        .planner
        .open_owner(OwnerSpec::new("high", Priority(90), Scope::Process));
    let l1 = r.mover.place(lo, a, SLOT, quiet()).unwrap();
    let l2 = r.mover.place(lo, a, SLOT, quiet()).unwrap();
    assert!(put(&r.mover, l1, 1) && put(&r.mover, l2, 2));
    // The fast tier is full: the high-priority resident starts one tier down and a low one is spilled for it.
    let h = r.mover.place(hi, a, SLOT, quiet()).unwrap();
    assert_eq!(r.mover.whereabouts(h).unwrap().0, b);
    assert!(put(&r.mover, h, 3));
    assert_eq!(r.mover.in_flight(), 1, "one eviction");
    settle(&r.mover);
    // Brought home as soon as the evicted slot was free.
    settle(&r.mover);
    assert_eq!(
        check(&r.mover, h, 3),
        Some((a, true)),
        "the high-priority resident is home, its bytes with it"
    );
    let places: Vec<LocationId> = [l1, l2]
        .iter()
        .map(|id| r.mover.whereabouts(*id).unwrap().0)
        .collect();
    assert_eq!(
        places.iter().filter(|l| **l == a).count(),
        1,
        "one low resident stays, one was spilled"
    );
    for (id, seed) in [(l1, 1), (l2, 2)] {
        assert!(check(&r.mover, id, seed).unwrap().1);
    }
    // The low one goes, and the spilled low one comes back.
    let home = if places[0] == a { l1 } else { l2 };
    let spilled = if places[0] == a { l2 } else { l1 };
    r.mover.release(home);
    r.mover.pump();
    settle(&r.mover);
    assert_eq!(r.mover.whereabouts(spilled).unwrap().0, a);
}

#[test]
fn a_give_back_order_to_the_tiers_spills_and_hands_the_budget_back() {
    let r = rig([4, 4, 4], 8);
    let [a, _, _] = r.locations;
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let ids: Vec<_> = (0..3)
        .map(|_| r.mover.place(o, a, SLOT, quiet()).unwrap())
        .collect();
    // The fast location is full (the pool holds all of it); something above everything needs two slots' worth.
    let urgent = r
        .planner
        .open_owner(OwnerSpec::new("urgent", Priority(1000), Scope::Process));
    let orders = match r.planner.claim_or_reclaim(urgent, a, 2 * SLOT, "x") {
        ClaimResult::Reclaiming(o) => o,
        other => panic!("{other:?}"),
    };
    // The pool's owner holds the free slot and the residents' owner its spillable slots, both elastically: the
    // orders go to them, and the mover carries them out.
    assert!(
        orders
            .iter()
            .all(|x| x.owner == r.pool_owner || x.owner == o)
    );
    assert!(orders.iter().any(|x| x.owner == r.pool_owner));
    let handler = r.mover.give_back_handler();
    for o in orders {
        handler(o);
    }
    settle(&r.mover);
    // One free slot went at once; one resident was spilled, and the next order takes its slot.
    let free_now = match r.planner.claim_or_reclaim(urgent, a, 2 * SLOT, "x") {
        ClaimResult::Granted(c) => Some(c),
        ClaimResult::Reclaiming(more) => {
            for o in more {
                handler(o);
            }
            settle(&r.mover);
            match r.planner.claim_or_reclaim(urgent, a, 2 * SLOT, "x") {
                ClaimResult::Granted(c) => Some(c),
                other => panic!("{other:?}"),
            }
        }
        ClaimResult::Refused(s) => panic!("{s:?}"),
    };
    assert!(free_now.is_some());
    assert_eq!(r.pools[0].retired(), 2);
    let at_a = ids
        .iter()
        .filter(|id| r.mover.whereabouts(**id).unwrap().0 == a)
        .count();
    assert_eq!(at_a, 2, "the residents that fit stay");
    // The urgent claim goes: the slots' budget comes back and the spilled resident with it.
    drop(free_now);
    assert_eq!(r.mover.restore(), 2);
    settle(&r.mover);
    settle(&r.mover);
    assert!(
        ids.iter()
            .all(|id| r.mover.whereabouts(*id).unwrap().0 == a)
    );
}

#[test]
fn many_owners_move_at_once_without_locks() {
    let r = Arc::new(rig([8, 16, 32], 64));
    let [a, b, c] = r.locations;
    let threads: Vec<_> = (0..8u64)
        .map(|t| {
            let r = r.clone();
            std::thread::spawn(move || {
                let name: &'static str = Box::leak(format!("owner {t}").into_boxed_str());
                let o = r.planner.open_owner(OwnerSpec::new(
                    name,
                    Priority(10 + t as u16),
                    Scope::Process,
                ));
                let mut mine = Vec::new();
                for k in 0..4 {
                    if let Ok(id) = r.mover.place(o, [a, b, c][k % 3], SLOT, quiet()) {
                        // Fill wherever it is now; a placement that moves later carries the bytes along.
                        while !put(&r.mover, id, t * 100 + k as u64) {
                            r.mover.pump();
                        }
                        mine.push((id, t * 100 + k as u64));
                    }
                }
                let mut accepted = 0u64;
                for round in 0..50 {
                    for (id, _) in &mine {
                        let to = [a, b, c][(round + id.index as usize) % 3];
                        accepted += u64::from(r.mover.move_to(*id, to).is_ok());
                    }
                    r.mover.pump();
                }
                for _ in 0..1000 {
                    r.mover.pump();
                    if mine
                        .iter()
                        .all(|(id, _)| r.mover.whereabouts(*id).is_some())
                    {
                        break;
                    }
                }
                for (id, seed) in &mine {
                    let intact = loop {
                        match check(&r.mover, *id, *seed) {
                            Some((_, ok)) => break ok,
                            None => {
                                r.mover.pump();
                            }
                        }
                    };
                    assert!(intact, "owner {t}: bytes intact after the moves");
                    assert!(r.mover.release(*id));
                }
                for l in r.locations {
                    assert_eq!(
                        r.planner.snapshot().owner(name, l),
                        0,
                        "owner {t} holds nothing at the end"
                    );
                }
                accepted
            })
        })
        .collect();
    let accepted: u64 = threads.into_iter().map(|t| t.join().unwrap()).sum();
    settle(&r.mover);
    for pool in &r.pools {
        assert_eq!(pool.free(), pool.capacity(), "every slot came back");
    }
    assert!(
        r.mover.moves_started() >= accepted,
        "every accepted move started: {} started, {accepted} accepted",
        r.mover.moves_started()
    );
}

#[test]
fn a_host_copier_copies_rows_between_layouts_with_their_own_pitches() {
    use euhedral_memory::{HostCopier, PitchedCopy};
    const ROW: usize = 6;
    const ROWS: usize = 4;
    let source: Vec<u8> = (0..(10 * ROWS) as u8).collect();
    let mut target = vec![0xEEu8; 8 * ROWS];
    let l = LocationId(0);
    let copier = HostCopier::new([l]);
    // SAFETY: both layouts are live vectors long enough for every row, and they do not overlap.
    let test = unsafe {
        copier.start_pitched(
            l,
            l,
            PitchedCopy {
                src: source.as_ptr() as u64,
                src_pitch: 10,
                dst: target.as_mut_ptr() as u64,
                dst_pitch: 8,
                row_bytes: ROW as u64,
                rows: ROWS as u64,
            },
        )
    }
    .unwrap();
    assert!(test.retired(), "a host copy is done when it returns");
    for row in 0..ROWS {
        assert_eq!(
            &target[row * 8..row * 8 + ROW],
            &source[row * 10..row * 10 + ROW]
        );
        assert!(
            target[row * 8 + ROW..(row + 1) * 8]
                .iter()
                .all(|&b| b == 0xEE)
        );
    }
    // A pitch shorter than the row is refused.
    // SAFETY: refused before any range is used.
    let refused = unsafe {
        copier.start_pitched(
            l,
            l,
            PitchedCopy {
                src: 0,
                src_pitch: 2,
                dst: 0,
                dst_pitch: 8,
                row_bytes: ROW as u64,
                rows: 1,
            },
        )
    };
    assert!(refused.is_err());
}

// ---------------------------------------------------------------------------------------------------------------
// The source hands frames out; the moves are driven by a frame (a worker), not by the source's request or pull.

/// Counts how often a copy is asked whether it retired.
struct Queried {
    queries: Arc<AtomicU32>,
    left: AtomicU32,
}

impl Retired for Queried {
    fn retired(&self) -> bool {
        self.queries.fetch_add(1, Ordering::Relaxed);
        self.left
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| n.checked_sub(1))
            .is_err()
    }
}

#[derive(Debug)]
struct QueriedCopier {
    pairs: Vec<(LocationId, LocationId)>,
    queries: Arc<AtomicU32>,
    /// How many queries say "not yet" before a copy retires.
    left: u32,
}

impl Copier for QueriedCopier {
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
        // SAFETY: the mover's contract: two leased slots of host memory, `bytes` each.
        unsafe { std::ptr::copy_nonoverlapping(src as *const u8, dst as *mut u8, bytes as usize) };
        Ok(Box::new(Queried {
            queries: self.queries.clone(),
            left: AtomicU32::new(self.left),
        }))
    }
}

/// A receiver that keeps what the source pushes, to be run by the test as a worker would.
#[derive(Default)]
struct Keep {
    frames: std::sync::Mutex<Vec<FrameBox>>,
}

impl Keep {
    fn take(&self) -> Vec<FrameBox> {
        std::mem::take(&mut *self.frames.lock().unwrap())
    }

    /// Runs every frame kept, as a worker's executor does, and returns how many.
    fn run(&self) -> usize {
        let frames = self.take();
        let n = frames.len();
        for frame in frames {
            DefaultExecutor::new().run(frame);
        }
        n
    }

    /// Runs every frame kept and returns each one's id hash, routing hash and whether it is ordered, as it was pushed.
    fn run_noting(&self) -> Vec<(u64, u64, bool)> {
        let frames = self.take();
        let mut pushed = Vec::with_capacity(frames.len());
        for frame in frames {
            let header = frame.header();
            pushed.push((header.id_hash(), header.routing_hash(), header.is_ordered()));
            DefaultExecutor::new().run(frame);
        }
        pushed
    }
}

impl LatticeTerminal for Keep {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Keep {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// A rig whose copies count how often they are asked whether they retired, with one resident moving from the
/// fast tier to the middle one.
fn moving_rig() -> (Rig, Arc<AtomicU32>, Arc<std::sync::Mutex<Vec<MoveDone>>>) {
    moving_rig_with(2)
}

/// As [`moving_rig`], with a copy that retires after `left` queries.
fn moving_rig_with(left: u32) -> (Rig, Arc<AtomicU32>, Arc<std::sync::Mutex<Vec<MoveDone>>>) {
    let mut r = rig([2, 2, 2], 8);
    let queries = Arc::new(AtomicU32::new(0));
    let [a, b, c] = r.locations;
    let copier: Arc<dyn Copier> = Arc::new(QueriedCopier {
        pairs: vec![(a, b), (b, a), (b, c), (c, b)],
        queries: queries.clone(),
        left,
    });
    r.mover = Mover::new(&r.planner, r.pools.clone(), vec![copier], Some(b), 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    let s = seen.clone();
    let id = r
        .mover
        .place(o, a, SLOT, Arc::new(move |d| s.lock().unwrap().push(d)))
        .unwrap();
    r.mover.move_to(id, b).unwrap();
    assert_eq!(r.mover.in_flight(), 1);
    (r, queries, seen)
}

#[test]
fn a_request_or_pull_of_the_moves_source_drives_no_move_and_a_frame_does() {
    let (r, queries, seen) = moving_rig();
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());

    // A pull hands out what is done and nothing else: it does not ask the copy whether it retired.
    assert_eq!(
        source.pull(&mut |_| panic!("nothing is done"), &mut |_| false, 8),
        0
    );
    assert_eq!(queries.load(Ordering::Relaxed), 0, "a pull polls no copy");
    assert_eq!(
        keep.frames.lock().unwrap().len(),
        0,
        "and pushes no pump frame: that is long, so only a request sends it"
    );

    // A request pushes one frame to drive the moves; it polls no copy itself.
    source.request(8);
    assert_eq!(
        queries.load(Ordering::Relaxed),
        0,
        "a request polls no copy"
    );
    assert_eq!(keep.frames.lock().unwrap().len(), 1, "one frame to pump");
    // That frame is the only one out: a request while it is away pushes no second.
    source.request(8);
    assert_eq!(keep.frames.lock().unwrap().len(), 1, "one pump at a time");

    // The worker that runs the frame polls the copy, as many times as the requests that follow ask it to (a poll that
    // found nothing is followed by a window of time in which a visit pushes nothing).
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    loop {
        keep.run();
        if r.mover.in_flight() == 0 {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "the copy never retired"
        );
        source.request(8);
    }
    assert!(queries.load(Ordering::Relaxed) >= 2, "the frame polled it");
    assert_eq!(r.mover.in_flight(), 0, "and finished the move");

    // The completion is a frame of the source, run like any other (the handler is the owner's).
    assert!(
        seen.lock().unwrap().is_empty(),
        "the handler runs in a frame"
    );
    source.request(8);
    assert!(keep.run() >= 1);
    assert_eq!(seen.lock().unwrap().len(), 1);
}

/// The pump frames a source pushes for `PUSHES` moves, each move followed by one request that pushes the pump and one
/// that pushes the completion.
fn pump_frames_pushed_by_requests<const PUSHES: usize>(
    r: &Rig,
    seen: &std::sync::Mutex<Vec<MoveDone>>,
) -> Vec<(u64, u64, bool)> {
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    let mut pushed = Vec::with_capacity(PUSHES);
    for _ in 0..PUSHES {
        source.request(8);
        let pumps = keep.run_noting();
        assert_eq!(pumps.len(), 1, "a request pushes the pump and nothing else");
        pushed.extend(pumps);
        assert_eq!(r.mover.in_flight(), 0, "the pump finished the move");
        // The completion is a frame too. Its resident moves back, which is a new move.
        source.request(8);
        keep.run();
        let done = *seen.lock().unwrap().last().expect("the move ended");
        r.mover.move_to(done.resident, done.from).unwrap();
    }
    pushed
}

#[test]
fn two_movers_spread_their_pump_frames_across_workers() {
    const PUSHES: usize = 8;
    let (rig_a, _, seen_a) = moving_rig_with(0);
    let (rig_b, _, seen_b) = moving_rig_with(0);
    let from_a = pump_frames_pushed_by_requests::<PUSHES>(&rig_a, &seen_a);
    let from_b = pump_frames_pushed_by_requests::<PUSHES>(&rig_b, &seen_b);

    assert_ne!(
        from_a[0].0, from_b[0].0,
        "distinct sources must not share a pump frame id hash"
    );
    for (source, pushed) in [("A", &from_a), ("B", &from_b)] {
        assert!(
            pushed.iter().all(|(id, ..)| *id == pushed[0].0),
            "source {source} pushes one pump frame"
        );
        assert!(
            pushed.iter().all(|(_, _, ordered)| !ordered),
            "source {source}'s pump frame is unordered"
        );
        for k in 1..PUSHES {
            assert_ne!(
                pushed[k - 1].1,
                pushed[k].1,
                "source {source} must advance its routing hash"
            );
        }
    }
    for k in 0..PUSHES {
        assert_ne!(from_a[k].1, from_b[k].1, "two sources collided on push {k}");
    }
    let first_xor = from_a[0].1 ^ from_b[0].1;
    assert!(
        (1..PUSHES).any(|k| (from_a[k].1 ^ from_b[k].1) != first_xor),
        "routing hashes across sources must not differ only by a constant XOR"
    );
}

#[test]
fn a_source_with_nothing_in_flight_pushes_no_pump_frame() {
    let r = rig([2, 2, 2], 8);
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    for _ in 0..4 {
        source.request(8);
    }
    assert!(keep.take().is_empty(), "the absence of work is the signal");
}

#[test]
fn a_freed_slot_asks_for_one_pump_to_bring_a_spilled_resident_home() {
    let r = rig([1, 2, 2], 8);
    let [a, b, _] = r.locations;
    let lo = r
        .planner
        .open_owner(OwnerSpec::new("low", Priority(10), Scope::Process));
    let hi = r
        .planner
        .open_owner(OwnerSpec::new("high", Priority(90), Scope::Process));
    let low = r.mover.place(lo, a, SLOT, quiet()).unwrap();
    let high = r.mover.place(hi, a, SLOT, quiet()).unwrap();
    settle(&r.mover);
    // The high-priority resident took the fast tier's slot and the low one was spilled below it.
    assert_eq!(r.mover.whereabouts(high).unwrap().0, a);
    assert_eq!(r.mover.whereabouts(low).unwrap().0, b);
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    // The eviction's completion goes out first, as a frame like any other.
    source.request(8);
    keep.run();
    source.request(8);
    assert!(
        keep.take().is_empty(),
        "nothing is due while the slot is taken"
    );
    // The high one leaves: its slot is free at home, and the spilled one is due to come back.
    r.mover.release(high);
    source.request(8);
    assert_eq!(keep.run(), 1, "one pump frame");
    settle(&r.mover);
    assert_eq!(r.mover.whereabouts(low).unwrap().0, a, "brought home");
    source.request(8);
    keep.run();
    source.request(8);
    assert!(keep.take().is_empty(), "and nothing is due again");
}

#[test]
fn a_copy_that_never_retires_is_polled_ever_less_often_and_the_source_reads_unproductive_between() {
    // A worker that finds nothing to do parks only if the handle it visits reads unproductive: a visit that
    // pushes a frame does not. So between polls, a visit must push nothing.
    let (r, queries, _seen) = moving_rig_with(u32::MAX);
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    let started = std::time::Instant::now();
    let mut visits = 0_u32;
    let mut pushes = 0;
    while started.elapsed() < std::time::Duration::from_millis(30) {
        if visits.is_multiple_of(2) {
            source.pull(&mut |_| panic!("nothing is done"), &mut |_| false, 8);
        } else {
            source.request(8);
        }
        visits += 1;
        pushes += keep.run();
    }
    let elapsed = started.elapsed().as_micros() as usize;
    let polls = queries.load(Ordering::Relaxed) as usize;
    assert_eq!(
        polls, pushes,
        "one query per pump frame, and nothing else queries"
    );
    assert!(polls >= 4, "it is still polled ({polls})");
    // The window between polls grows from 16 us to 100 us, whatever the visit rate: after the first four polls, one
    // per 100 us of the run at most.
    assert!(
        polls <= 6 + elapsed / 100,
        "{polls} polls in {elapsed} us and {visits} visits: the back-off did not grow"
    );
    // A new move is polled at the next visit, however far the back-off had grown.
    let before = queries.load(Ordering::Relaxed);
    let [a, b, _] = r.locations;
    let o = r
        .planner
        .open_owner(OwnerSpec::new("second", Priority(50), Scope::Process));
    let id = r.mover.place(o, a, SLOT, quiet()).unwrap();
    r.mover.move_to(id, b).unwrap();
    source.request(8);
    assert_eq!(keep.run(), 1, "a new move asks for a pump at once");
    assert!(queries.load(Ordering::Relaxed) > before);
}

#[test]
fn a_freed_slot_asks_for_a_pump_whatever_the_back_off() {
    let (r, _queries, _seen) = moving_rig_with(u32::MAX);
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    for visit in 0..2_000 {
        if visit % 2 == 0 {
            source.pull(&mut |_| panic!("nothing is done"), &mut |_| false, 8);
        } else {
            source.request(8);
        }
        keep.run();
    }
    // A slot frees: the next visit pushes the pump, back-off or not.
    let [a, ..] = r.locations;
    let o = r
        .planner
        .open_owner(OwnerSpec::new("other", Priority(50), Scope::Process));
    let id = r.mover.place(o, a, SLOT, quiet()).unwrap();
    keep.run();
    r.mover.release(id);
    source.request(8);
    assert_eq!(keep.run(), 1);
}

#[test]
fn a_resident_busy_when_its_home_frees_still_comes_home() {
    let r = rig([1, 2, 2], 8);
    let [a, b, _] = r.locations;
    let lo = r
        .planner
        .open_owner(OwnerSpec::new("low", Priority(10), Scope::Process));
    let hi = r
        .planner
        .open_owner(OwnerSpec::new("high", Priority(90), Scope::Process));
    let low = r.mover.place(lo, a, SLOT, quiet()).unwrap();
    let high = r.mover.place(hi, a, SLOT, quiet()).unwrap();
    settle(&r.mover);
    assert_eq!(r.mover.whereabouts(high).unwrap().0, a);
    assert_eq!(r.mover.whereabouts(low).unwrap().0, b);
    // The home slot frees, and a pump runs, while the spilled resident is busy (its owner is inside `with`).
    r.mover
        .with(low, |_, _| {
            assert!(r.mover.release(high));
            r.mover.pump();
        })
        .expect("resident and idle");
    assert!(
        r.mover.pump_due(),
        "the pump could not move the busy resident: another is due"
    );
    settle(&r.mover);
    assert_eq!(r.mover.whereabouts(low).unwrap().0, a, "brought home");
}

#[test]
fn a_pull_pushes_and_hands_out_no_key_a_request_pushes_it_and_a_key_out_is_never_out_twice() {
    let (r, queries, _seen) = moving_rig_with(u32::MAX);
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    // A pump is due (a move is in flight and new) and the frame is home: a pull, whatever it is asked, hands out and
    // pushes nothing. The pump is long (a device query per copy, a scan of every resident), so only a request sends it.
    for demand in [1, 8, u64::MAX] {
        for stop in [false, true] {
            assert_eq!(
                source.pull(
                    &mut |_| panic!("a key is not handed out by a pull"),
                    &mut |_| stop,
                    demand
                ),
                0
            );
        }
    }
    assert_eq!(keep.frames.lock().unwrap().len(), 0, "no pull pushed it");
    assert_eq!(queries.load(Ordering::Relaxed), 0);
    source.request(1);
    assert_eq!(keep.frames.lock().unwrap().len(), 1, "a request pushes it");
    // It is out: neither another request nor a pull sends a second.
    source.request(1);
    source.pull(
        &mut |_| panic!("a key is not handed out by a pull"),
        &mut |_| false,
        8,
    );
    assert_eq!(keep.frames.lock().unwrap().len(), 1);
}

/// A resident of `r` at the fast tier, moved to the middle one, whose completion handler logs into `seen`.
fn moved(
    r: &Rig,
    owner: OwnerId,
    seen: &Arc<std::sync::Mutex<Vec<MoveDone>>>,
) -> euhedral_memory::ResidentId {
    let [a, b, _] = r.locations;
    let s = seen.clone();
    let id = r
        .mover
        .place(owner, a, SLOT, Arc::new(move |d| s.lock().unwrap().push(d)))
        .unwrap();
    r.mover.move_to(id, b).unwrap();
    id
}

#[test]
fn a_completion_finished_after_demand_was_banked_is_delivered_by_the_next_request() {
    let r = rig([2, 2, 2], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    // The lattice asked for frames, and nothing was done yet.
    source.request(8);
    assert_eq!(keep.frames.lock().unwrap().len(), 0);
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    moved(&r, o, &seen);
    // The move finishes on the pump's thread: it only enqueues the completion, it pushes nothing.
    settle(&r.mover);
    assert_eq!(
        keep.frames.lock().unwrap().len(),
        0,
        "a finished move pushes nothing"
    );
    // The next request that a worker makes delivers it, within the demand banked before and now.
    source.request(1);
    keep.run();
    assert_eq!(seen.lock().unwrap().len(), 1);
}

#[test]
fn completions_are_pushed_only_within_the_demand_asked_for() {
    let r = rig([4, 4, 4], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    for _ in 0..3 {
        moved(&r, o, &seen);
    }
    settle(&r.mover);
    source.request(2);
    // (A pump frame may come too: it is a control frame, not part of the demand.)
    keep.run();
    assert_eq!(seen.lock().unwrap().len(), 2, "two asked for, two pushed");
    source.request(5);
    keep.run();
    assert_eq!(seen.lock().unwrap().len(), 3, "the third, and no more");
}

#[test]
fn a_stop_matched_completion_stays_first() {
    let r = rig([4, 4, 4], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    let first = moved(&r, o, &seen);
    let second = moved(&r, o, &seen);
    settle(&r.mover);
    let source = r.mover.moves();
    // A worker whose stop refuses the first completion takes none, and it stays at the head.
    assert_eq!(source.pull(&mut |_| panic!("refused"), &mut |_| true, 8), 0);
    let mut frames = Vec::new();
    assert_eq!(source.pull(&mut |f| frames.push(f), &mut |_| false, 8), 2);
    for f in frames {
        DefaultExecutor::new().run(f);
    }
    let order: Vec<_> = seen.lock().unwrap().iter().map(|d| d.resident).collect();
    assert_eq!(
        order,
        vec![first, second],
        "the refused one is not sent to the back"
    );
}

#[test]
fn completions_are_pushed_one_request_at_a_time() {
    let r = rig([4, 4, 4], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    for _ in 0..3 {
        moved(&r, o, &seen);
    }
    settle(&r.mover);
    source.request(1);
    source.request(1);
    keep.run();
    assert_eq!(seen.lock().unwrap().len(), 2, "two asked for, two pushed");
}

#[test]
fn a_pull_pushes_nothing_and_leaves_the_banked_demand_to_the_next_request() {
    let r = rig([4, 4, 4], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    // Demand for one is banked while nothing is done; the moves finish after.
    source.request(1);
    keep.run();
    for _ in 0..4 {
        moved(&r, o, &seen);
    }
    settle(&r.mover);
    let mut none = |_: FrameBox| panic!("no demand of its own");
    assert_eq!(source.pull(&mut none, &mut |_| false, 0), 0);
    keep.run();
    assert_eq!(seen.lock().unwrap().len(), 0, "a pull pushes nothing");
    let mut handed = Vec::new();
    assert_eq!(source.pull(&mut |f| handed.push(f), &mut |_| false, 1), 1);
    keep.run();
    assert_eq!(
        seen.lock().unwrap().len(),
        0,
        "it hands out to its consumer"
    );
    // One banked, one more asked, so exactly two are pushed. A pull that took its hand-out from the bank would push
    // one; one that banked its demand would push three.
    source.request(1);
    keep.run();
    assert_eq!(seen.lock().unwrap().len(), 2);
}

#[test]
fn a_completion_a_pull_refused_is_pushed_first_by_the_next_request() {
    let r = rig([4, 4, 4], 8);
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    let first = moved(&r, o, &seen);
    let second = moved(&r, o, &seen);
    settle(&r.mover);
    let source = r.mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    assert_eq!(source.pull(&mut |_| panic!("refused"), &mut |_| true, 8), 0);
    source.request(8);
    keep.run();
    let order: Vec<_> = seen.lock().unwrap().iter().map(|d| d.resident).collect();
    assert_eq!(order, vec![first, second]);
}

#[test]
fn more_than_one_chunk_of_move_completions_delivers_every_completion_without_dropping() {
    use std::sync::Mutex;

    // 8 residents gives a 16-slot initial chunk; 81 completions cross multiple chunks and exceed 64.
    let r = rig([4, 4, 4], 8);
    let [a, b, _] = r.locations;
    let owner = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<Mutex<Vec<MoveDone>>> = Arc::default();
    let make_handler = || -> MoveHandler {
        let log = seen.clone();
        Arc::new(move |done| log.lock().unwrap().push(done))
    };
    let r0 = r.mover.place(owner, a, SLOT, make_handler()).unwrap();
    let r1 = r.mover.place(owner, b, SLOT, make_handler()).unwrap();
    let doomed = r.mover.place(owner, a, SLOT, make_handler()).unwrap();

    let mut expected = Vec::new();
    let mut loc0 = a;
    let mut loc1 = b;
    for _ in 0..40 {
        let next0 = if loc0 == a { b } else { a };
        r.mover.move_to(r0, next0).unwrap();
        settle(&r.mover);
        expected.push((r0, loc0, next0, false));
        loc0 = next0;

        let next1 = if loc1 == a { b } else { a };
        r.mover.move_to(r1, next1).unwrap();
        settle(&r.mover);
        expected.push((r1, loc1, next1, false));
        loc1 = next1;
    }
    // One cancelled completion queued alongside the normal ones.
    r.mover.move_to(doomed, b).unwrap();
    assert!(r.mover.release(doomed));
    settle(&r.mover);
    expected.push((doomed, a, b, true));
    assert_eq!(expected.len(), 81);

    // Drain part by pull and the rest by request across multiple chunks.
    let source = r.mover.moves();
    let mut pulled = Vec::new();
    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 30), 30);
    for f in pulled {
        DefaultExecutor::new().run(f);
    }
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    source.request(expected.len() as u64);
    keep.run();

    let got: Vec<_> = seen
        .lock()
        .unwrap()
        .iter()
        .map(|d| (d.resident, d.from, d.to, d.cancelled))
        .collect();
    assert_eq!(got, expected);
}

#[test]
fn tier_pool_free_retire_restore_lifo_and_drop_accounting() {
    use std::collections::HashSet;

    let planner = Planner::new([LocationSpec {
        kind: LocationKind::Device { ordinal: 0 },
        capacity: 4 * SLOT,
        reserve: 0,
    }]);
    let dev = LocationId(0);
    let pool_owner = planner.open_owner(OwnerSpec::new("pool", Priority(1), Scope::Process));
    let lessee = planner.open_owner(OwnerSpec::new("lessee", Priority(50), Scope::Plan(1)));
    let blocker = planner.open_owner(OwnerSpec::new("blocker", Priority(90), Scope::Plan(2)));

    // Oversized construction fails cleanly and releases partial claims.
    assert!(TierPool::new(&planner, pool_owner, dev, 0x1000, SLOT, 5).is_none());
    assert_eq!(planner.free(dev), 4 * SLOT);

    let pool = TierPool::new(&planner, pool_owner, dev, 0x1000, SLOT, 4).unwrap();
    assert_eq!(pool.free(), 4);
    assert_eq!(pool.retired(), 0);
    assert_eq!(planner.free(dev), 0);

    // Lease all 4 slots: distinct indices covering 0..4, then None.
    let mut leased = Vec::new();
    for _ in 0..4 {
        leased.push(pool.lease(lessee, true).unwrap());
    }
    assert!(pool.lease(lessee, true).is_none());
    assert_eq!(pool.free(), 0);
    assert_eq!(held(&planner, "lessee", dev), 4 * SLOT);
    let all_indices: HashSet<u32> = leased.iter().map(|&(idx, _)| idx).collect();
    assert_eq!(all_indices, HashSet::from([0, 1, 2, 3]));

    // Return two slots: LIFO reuse hands back the most recently returned index first.
    let (idx_a, claim_a) = leased.pop().unwrap();
    let (idx_b, claim_b) = leased.pop().unwrap();
    pool.give_back(idx_a, claim_a);
    pool.give_back(idx_b, claim_b);
    assert_eq!(pool.free(), 2);
    let (re0, c0) = pool.lease(lessee, true).unwrap();
    let (re1, c1) = pool.lease(lessee, true).unwrap();
    assert_eq!([re0, re1], [idx_b, idx_a]);
    leased.push((re0, c0));
    leased.push((re1, c1));

    for (idx, claim) in leased.drain(..) {
        pool.give_back(idx, claim);
    }
    assert_eq!(pool.free(), 4);

    // Retire 3 free slots, partially block restoration, then restore the rest.
    assert_eq!(pool.retire_free(3), 3);
    assert_eq!((pool.free(), pool.retired()), (1, 3));
    assert_eq!(planner.free(dev), 3 * SLOT);

    let block_claim = planner.claim(blocker, dev, 2 * SLOT, "block").unwrap();
    assert_eq!(pool.restore(&planner, 3), 1);
    assert_eq!((pool.free(), pool.retired()), (2, 2));
    assert_eq!(planner.free(dev), 0);

    drop(block_claim);
    assert_eq!(pool.restore(&planner, 3), 2);
    assert_eq!((pool.free(), pool.retired()), (4, 0));
    assert_eq!(planner.free(dev), 0);

    // Every slot index 0..4 survived retire/partial-restore without loss or duplication.
    let mut after: Vec<_> = (0..4).map(|_| pool.lease(lessee, false).unwrap()).collect();
    let after_indices: HashSet<u32> = after.iter().map(|&(idx, _)| idx).collect();
    assert_eq!(after_indices, HashSet::from([0, 1, 2, 3]));
    for (idx, claim) in after.drain(..) {
        pool.give_back(idx, claim);
    }

    // Duplicate or out-of-bounds give_back is safely refused without corrupting counts or claims.
    let extra_dup = planner.claim(blocker, dev, 0, "dup").unwrap();
    pool.give_back(0, extra_dup);
    let extra_oob = planner.claim(blocker, dev, 0, "oob").unwrap();
    pool.give_back(99, extra_oob);
    assert_eq!(pool.free(), 4);
    assert_eq!(planner.free(dev), 0);

    // Transfer failure on an ended lessee returns the slot and its claim back to the free stack.
    assert!(planner.end_owner(lessee).is_clean());
    assert!(pool.lease(lessee, false).is_none());
    assert_eq!(pool.free(), 4);
    assert_eq!(planner.free(dev), 0);

    // Dropping the pool releases every held claim back to the planner cleanly.
    drop(pool);
    assert_eq!(planner.free(dev), 4 * SLOT);
    assert!(planner.end_owner(pool_owner).is_clean());
    assert!(planner.end_owner(blocker).is_clean());
}

#[test]
fn two_hop_early_cancel_skips_hop_two_and_returns_all_slots() {
    let mut r = rig([2, 2, 2], 8);
    let [a, b, c] = r.locations;
    let copier = Arc::new(SlowCopier {
        pairs: vec![(a, b), (b, a), (b, c), (c, b)],
        delay: 2,
        copies: AtomicU64::new(0),
    });
    r.mover = Mover::new(
        &r.planner,
        r.pools.clone(),
        vec![copier.clone()],
        Some(b),
        8,
    );

    let owner = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    let log = seen.clone();
    let id = r
        .mover
        .place(
            owner,
            a,
            SLOT,
            Arc::new(move |d| log.lock().unwrap().push(d)),
        )
        .unwrap();
    assert!(put(&r.mover, id, 42));

    // Start a 2-hop move a -> b (staging) -> c.
    r.mover.move_to(id, c).unwrap();
    assert_eq!(copier.copies.load(Ordering::Acquire), 1, "Hop 1 started");
    assert_eq!(r.mover.in_flight(), 1);
    assert_eq!(r.pools[0].free(), 1, "source slot held");
    assert_eq!(r.pools[1].free(), 1, "staging slot held");
    assert_eq!(r.pools[2].free(), 1, "dest slot held");

    // Pump once while Hop 1 is still pending, then release the resident before Hop 1 retires.
    assert_eq!(r.mover.pump(), 0);
    assert_eq!(copier.copies.load(Ordering::Acquire), 1);
    assert!(r.mover.release(id));

    // Settle Hop 1: Hop 2 must never be started.
    settle(&r.mover);
    assert_eq!(
        copier.copies.load(Ordering::Acquire),
        1,
        "Hop 2 copy must never start after early cancel"
    );
    assert_eq!(r.mover.in_flight(), 0);
    assert!(r.mover.whereabouts(id).is_none());
    for pool in &r.pools {
        assert_eq!(
            pool.free(),
            pool.capacity(),
            "all slots returned cleanly after early cancel"
        );
    }

    let source = r.mover.moves();
    let n = source.pull(&mut |f| DefaultExecutor::new().run(f), &mut |_| false, 8);
    assert_eq!(n, 1);
    let done = seen.lock().unwrap().clone();
    assert_eq!(
        done,
        vec![MoveDone {
            resident: id,
            owner,
            from: a,
            to: c,
            cancelled: true,
        }]
    );
    assert!(r.planner.end_owner(owner).is_clean());
}

#[test]
fn two_hop_give_back_early_cancel_retires_source_and_skips_hop_two() {
    // Tier order: [a, c, b] where b is staging, so evicting a -> c uses 2 hops (a -> b -> c).
    let cap = |n: u32| u64::from(n) * SLOT;
    let planner = Planner::new([
        LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: cap(2),
            reserve: 0,
        },
        LocationSpec {
            kind: LocationKind::HostPageable,
            capacity: cap(2),
            reserve: 0,
        },
        LocationSpec {
            kind: LocationKind::HostPinned,
            capacity: cap(2),
            reserve: 0,
        },
    ]);
    let [a, c, b] = [LocationId(0), LocationId(1), LocationId(2)];
    let pool_owner = planner.open_owner(OwnerSpec::new("tiers", Priority(1), Scope::Process));
    let mut memory = Vec::new();
    let mut pools = Vec::new();
    for l in [a, c, b] {
        let block = vec![0u64; (SLOT as usize / 8) * 2];
        let base = block.as_ptr() as u64;
        memory.push(block);
        pools.push(TierPool::new(&planner, pool_owner, l, base, SLOT, 2).unwrap());
    }
    let copier = Arc::new(SlowCopier {
        pairs: vec![(a, b), (b, a), (b, c), (c, b)],
        delay: 2,
        copies: AtomicU64::new(0),
    });
    let mover = Mover::new(&planner, pools.clone(), vec![copier.clone()], Some(b), 8);

    let owner = planner.open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    let log = seen.clone();
    let id = mover
        .place(
            owner,
            a,
            SLOT,
            Arc::new(move |d| log.lock().unwrap().push(d)),
        )
        .unwrap();

    // Order tier `a` to give back both slots: 1 free slot retires immediately, 1 resident spills a -> b -> c.
    let handler = mover.give_back_handler();
    handler(GiveBack {
        owner: pool_owner,
        location: a,
        bytes: 2 * SLOT,
    });
    assert_eq!(copier.copies.load(Ordering::Acquire), 1, "Hop 1 started");
    assert_eq!(mover.in_flight(), 1);
    assert_eq!(pools[0].retired(), 1);

    // Release while Hop 1 is still in flight.
    assert_eq!(mover.pump(), 0);
    assert!(mover.release(id));
    settle(&mover);

    assert_eq!(
        copier.copies.load(Ordering::Acquire),
        1,
        "Hop 2 must not start on give-back early cancel"
    );
    assert_eq!(pools[0].retired(), 2, "source slot retired for give-back");
    assert_eq!(pools[0].free(), 0);
    assert_eq!(pools[1].free(), 2, "dest slot returned to free");
    assert_eq!(pools[2].free(), 2, "staging slot returned to free");

    let source = mover.moves();
    assert_eq!(
        source.pull(&mut |f| DefaultExecutor::new().run(f), &mut |_| false, 8),
        1
    );
    let done = seen.lock().unwrap().clone();
    assert_eq!(done.len(), 1);
    assert!(done[0].cancelled && done[0].from == a && done[0].to == c);
    assert!(planner.end_owner(owner).is_clean());
    drop((mover, pools, memory));
}

#[test]
fn two_hop_give_back_spill_completes_and_returns_staging_slot() {
    // Tier order: [a, c, b] where b is staging, so evicting a -> c uses 2 hops (a -> b -> c).
    let cap = |n: u32| u64::from(n) * SLOT;
    let planner = Planner::new([
        LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: cap(2),
            reserve: 0,
        },
        LocationSpec {
            kind: LocationKind::HostPageable,
            capacity: cap(2),
            reserve: 0,
        },
        LocationSpec {
            kind: LocationKind::HostPinned,
            capacity: cap(2),
            reserve: 0,
        },
    ]);
    let [a, c, b] = [LocationId(0), LocationId(1), LocationId(2)];
    let pool_owner = planner.open_owner(OwnerSpec::new("tiers", Priority(1), Scope::Process));
    let mut memory = Vec::new();
    let mut pools = Vec::new();
    for l in [a, c, b] {
        let block = vec![0u64; (SLOT as usize / 8) * 2];
        let base = block.as_ptr() as u64;
        memory.push(block);
        pools.push(TierPool::new(&planner, pool_owner, l, base, SLOT, 2).unwrap());
    }
    let copier = Arc::new(SlowCopier {
        pairs: vec![(a, b), (b, a), (b, c), (c, b)],
        delay: 2,
        copies: AtomicU64::new(0),
    });
    let mover = Mover::new(&planner, pools.clone(), vec![copier.clone()], Some(b), 8);

    let owner = planner.open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    let log = seen.clone();
    let id = mover
        .place(
            owner,
            a,
            SLOT,
            Arc::new(move |d| log.lock().unwrap().push(d)),
        )
        .unwrap();
    let (placed_loc, src_addr) = mover.whereabouts(id).expect("placed resident has location");
    assert_eq!(placed_loc, a);
    // SAFETY: `src_addr` is a live `SLOT`-byte resident slot owned by this test.
    unsafe { (src_addr as *mut u64).write(0xCAFE_BABE_1234_5678) };

    // Order tier `a` to give back both slots: 1 free slot retires immediately, 1 resident spills
    // `a -> b -> c` without cancellation.
    let handler = mover.give_back_handler();
    handler(GiveBack {
        owner: pool_owner,
        location: a,
        bytes: 2 * SLOT,
    });
    assert_eq!(copier.copies.load(Ordering::Acquire), 1, "Hop 1 started");
    assert_eq!(mover.in_flight(), 1);
    assert_eq!(pools[0].retired(), 1);

    // Let Hop 1 finish, hand off to Hop 2 (clearing `task.give_back`), and settle completely.
    settle(&mover);

    assert_eq!(
        copier.copies.load(Ordering::Acquire),
        2,
        "both Hop 1 and Hop 2 must complete"
    );
    assert_eq!(pools[0].retired(), 2, "source slot retired for give-back");
    assert_eq!(pools[0].free(), 0);
    assert_eq!(
        pools[2].retired(),
        0,
        "staging slot must not be retired on Hop 2 completion"
    );
    assert_eq!(
        pools[2].free(),
        2,
        "staging slot must return to free capacity"
    );
    assert_eq!(pools[1].free(), 1, "destination holds the resident");
    let (dst_loc, dst_addr) = mover.whereabouts(id).expect("moved resident has location");
    assert_eq!(dst_loc, c);
    // SAFETY: `dst_addr` is the resident's live `SLOT`-byte destination slot.
    let arrived = unsafe { (dst_addr as *const u64).read() };
    assert_eq!(arrived, 0xCAFE_BABE_1234_5678);

    let source = mover.moves();
    assert_eq!(
        source.pull(&mut |f| DefaultExecutor::new().run(f), &mut |_| false, 8),
        1
    );
    let done = seen.lock().unwrap().clone();
    assert_eq!(done.len(), 1);
    assert!(!done[0].cancelled && done[0].from == a && done[0].to == c);

    assert!(mover.release(id));
    assert_eq!(pools[1].free(), 2);
    assert!(planner.end_owner(owner).is_clean());
    drop((mover, pools, memory));
}

#[test]
fn move_frames_recycle_across_repeated_moves_through_moves_source() {
    let r = rig([8, 8, 8], 16);
    let [a, b, _] = r.locations;
    let owner = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let completed = Arc::new(AtomicU32::new(0));
    let mut ids = Vec::new();
    for _ in 0..4 {
        let count = completed.clone();
        ids.push(
            r.mover
                .place(
                    owner,
                    a,
                    SLOT,
                    Arc::new(move |_| {
                        count.fetch_add(1, Ordering::AcqRel);
                    }),
                )
                .unwrap(),
        );
    }

    // Wave 1: run 4 moves concurrently, capture their 4 distinct MoveFrame addresses, then execute and recycle.
    for &id in &ids {
        r.mover.move_to(id, b).unwrap();
    }
    settle(&r.mover);
    let source = r.mover.moves();
    let mut wave1_frames = Vec::new();
    assert_eq!(
        source.pull(&mut |f| wave1_frames.push(f), &mut |_| false, 8),
        4
    );
    let wave1_addrs: HashSet<usize> = wave1_frames
        .iter()
        .map(|f| f.header() as *const FrameHeader as usize)
        .collect();
    assert_eq!(wave1_addrs.len(), 4);
    for f in wave1_frames {
        DefaultExecutor::new().run(f);
    }
    assert_eq!(completed.load(Ordering::Acquire), 4);

    // Allocate decoy objects between waves to rule out incidental allocator address reuse.
    let _decoys: Vec<Box<[u64; 24]>> = (0..64).map(|_| Box::new([0u64; 24])).collect();

    // Wave 2: move all 4 residents back and deliver through `request` + `Keep`.
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());
    for &id in &ids {
        r.mover.move_to(id, a).unwrap();
    }
    settle(&r.mover);
    source.request(8);
    let wave2_frames = keep.take();
    // Filter out any pump frame (unordered); completion frames are ordered by owner id hash.
    let completion_frames: Vec<FrameBox> = wave2_frames
        .into_iter()
        .filter(|f| f.header().is_ordered())
        .collect();
    assert_eq!(completion_frames.len(), 4);
    let wave2_addrs: HashSet<usize> = completion_frames
        .iter()
        .map(|f| f.header() as *const FrameHeader as usize)
        .collect();
    assert_eq!(
        wave2_addrs, wave1_addrs,
        "MoveFrames must be recycled from Mover's FrameManager pool"
    );
    for f in completion_frames {
        DefaultExecutor::new().run(f);
    }
    assert_eq!(completed.load(Ordering::Acquire), 8);
}

#[test]
fn mover_options_validation_accepts_valid_and_rejects_invalid_windows() {
    let defaults = MoverOptions::default();
    let copied_defaults: MoverOptions = defaults;
    assert_eq!(copied_defaults, defaults);
    assert_eq!(defaults.pacing_base, KeyPacing::BASE_WINDOW);
    assert_eq!(defaults.pacing_max, KeyPacing::MAX_WINDOW);
    assert!(defaults.validate().is_ok());

    let custom = MoverOptions {
        pacing_base: Duration::from_micros(50),
        pacing_max: Duration::from_millis(5),
    };
    assert!(custom.validate().is_ok());

    let equal = MoverOptions {
        pacing_base: Duration::from_micros(25),
        pacing_max: Duration::from_micros(25),
    };
    assert!(equal.validate().is_ok());

    let zero_base = MoverOptions {
        pacing_base: Duration::ZERO,
        pacing_max: Duration::from_micros(100),
    };
    let err = zero_base.validate().unwrap_err();
    let copied_err: MoverOptionsError = err;
    assert_eq!(copied_err, err);
    assert_eq!(
        err,
        MoverOptionsError::ZeroPacingBase {
            pacing_base: Duration::ZERO
        }
    );
    assert!(
        err.to_string().contains("0ns"),
        "error message must name rejected value: {err}"
    );

    let both_zero = MoverOptions {
        pacing_base: Duration::ZERO,
        pacing_max: Duration::ZERO,
    };
    assert_eq!(
        both_zero.validate(),
        Err(MoverOptionsError::ZeroPacingBase {
            pacing_base: Duration::ZERO
        })
    );

    let max_below_base = MoverOptions {
        pacing_base: Duration::from_micros(200),
        pacing_max: Duration::from_micros(50),
    };
    let err = max_below_base.validate().unwrap_err();
    assert_eq!(
        err,
        MoverOptionsError::PacingMaxBelowBase {
            pacing_base: Duration::from_micros(200),
            pacing_max: Duration::from_micros(50),
        }
    );
    let msg = err.to_string();
    assert!(
        msg.contains("50") && msg.contains("200"),
        "error message must name both rejected values: {msg}"
    );

    let zero_max = MoverOptions {
        pacing_base: Duration::from_micros(10),
        pacing_max: Duration::ZERO,
    };
    assert_eq!(
        zero_max.validate(),
        Err(MoverOptionsError::PacingMaxBelowBase {
            pacing_base: Duration::from_micros(10),
            pacing_max: Duration::ZERO,
        })
    );

    // `Mover::with_options` rejects invalid options before constructing and accepts valid ones.
    let r = rig([2, 2, 2], 8);
    let [a, b, _] = r.locations;
    let copier: Arc<dyn Copier> = Arc::new(SlowCopier {
        pairs: vec![(a, b), (b, a)],
        delay: 1,
        copies: AtomicU64::new(0),
    });
    assert_eq!(
        Mover::with_options(
            &r.planner,
            r.pools.clone(),
            vec![copier.clone()],
            Some(b),
            8,
            zero_base,
        )
        .unwrap_err(),
        MoverOptionsError::ZeroPacingBase {
            pacing_base: Duration::ZERO
        }
    );
    assert_eq!(
        Mover::with_options(
            &r.planner,
            r.pools.clone(),
            vec![copier.clone()],
            Some(b),
            8,
            max_below_base,
        )
        .unwrap_err(),
        MoverOptionsError::PacingMaxBelowBase {
            pacing_base: Duration::from_micros(200),
            pacing_max: Duration::from_micros(50),
        }
    );
    let built = Mover::with_options(
        &r.planner,
        r.pools.clone(),
        vec![copier],
        Some(b),
        8,
        custom.clone(),
    )
    .unwrap();
    assert_eq!(built.options(), custom);
}

#[test]
fn mover_with_options_wires_custom_pacing_windows_to_moves() {
    let r = rig([2, 2, 2], 8);
    let [a, b, _] = r.locations;
    let queries = Arc::new(AtomicU32::new(0));
    let copier: Arc<dyn Copier> = Arc::new(QueriedCopier {
        pairs: vec![(a, b), (b, a)],
        queries: queries.clone(),
        left: 2,
    });
    let options = MoverOptions {
        pacing_base: Duration::from_secs(3600),
        pacing_max: Duration::from_secs(3600),
    };
    let mover = Mover::with_options(
        &r.planner,
        r.pools.clone(),
        vec![copier],
        Some(b),
        8,
        options.clone(),
    )
    .unwrap();
    assert_eq!(mover.options(), options);

    let owner = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let id1 = mover.place(owner, a, SLOT, quiet()).unwrap();
    mover.move_to(id1, b).unwrap();

    let source = mover.moves();
    let keep = Arc::new(Keep::default());
    source.clone().add_downstream(keep.clone());

    // First request pushes the pump frame; its empty poll opens the 3600s backoff window.
    source.request(8);
    assert_eq!(keep.run(), 1);
    assert_eq!(queries.load(Ordering::Acquire), 1);

    // Next request inside the long backoff window must push no pump frame.
    source.request(8);
    assert!(
        keep.take().is_empty(),
        "configured long pacing window must suppress immediate blind re-poll"
    );

    // Starting a new move increments events and bypasses the backoff immediately.
    let id2 = mover.place(owner, a, SLOT, quiet()).unwrap();
    mover.move_to(id2, b).unwrap();
    source.request(8);
    assert_eq!(
        keep.run(),
        1,
        "new move event must bypass the long backoff window"
    );
}

#[derive(Default)]
struct RecordingReceiver {
    upstreams: AtomicU32,
    completes: AtomicU32,
    frames: std::sync::Mutex<Vec<FrameBox>>,
    errors: std::sync::Mutex<Vec<Failure>>,
}

impl LatticeTerminal for RecordingReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {
        self.upstreams.fetch_add(1, Ordering::AcqRel);
    }
}

impl LatticeReceiver for RecordingReceiver {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {
        self.completes.fetch_add(1, Ordering::AcqRel);
    }

    fn on_error(&self, error: Failure) {
        self.errors.lock().unwrap().push(error);
    }
}

#[test]
fn moves_downstream_slot_rejects_duplicate_attach_and_completes_late_attach() {
    let r = rig([2, 2, 2], 8);
    let source = r.mover.moves();
    let first = Arc::new(RecordingReceiver::default());
    let second = Arc::new(RecordingReceiver::default());

    source.clone().add_downstream(first.clone());
    assert_eq!(first.upstreams.load(Ordering::Acquire), 1);
    assert!(first.errors.lock().unwrap().is_empty());
    assert_eq!(first.completes.load(Ordering::Acquire), 0);

    // Second attach reports AlreadyAttached via on_error and leaves the first receiver untouched.
    source.clone().add_downstream(second.clone());
    assert_eq!(second.upstreams.load(Ordering::Acquire), 0);
    assert_eq!(second.completes.load(Ordering::Acquire), 0);
    {
        let errs = second.errors.lock().unwrap();
        assert_eq!(errs.len(), 1);
        assert!(
            errs[0].downcast_ref::<AlreadyAttached>().is_some(),
            "duplicate attach error must be AlreadyAttached"
        );
    }
    assert!(first.errors.lock().unwrap().is_empty());

    // First receiver still receives completions.
    let o = r
        .planner
        .open_owner(OwnerSpec::new("consumer", Priority(50), Scope::Process));
    let seen: Arc<std::sync::Mutex<Vec<MoveDone>>> = Arc::default();
    moved(&r, o, &seen);
    settle(&r.mover);
    source.request(8);
    let pushed: Vec<FrameBox> = std::mem::take(&mut *first.frames.lock().unwrap());
    assert!(!pushed.is_empty());
    for f in pushed {
        DefaultExecutor::new().run(f);
    }
    assert_eq!(seen.lock().unwrap().len(), 1);
    assert!(second.frames.lock().unwrap().is_empty());

    // Complete is delivered once to the attached receiver and is idempotent.
    assert!(!source.is_complete());
    source.complete();
    assert!(source.is_complete());
    assert_eq!(first.completes.load(Ordering::Acquire), 1);
    assert_eq!(second.completes.load(Ordering::Acquire), 0);
    source.complete();
    assert_eq!(first.completes.load(Ordering::Acquire), 1);

    // Attaching after complete notifies on_complete immediately with no error or add_upstream.
    let r2 = rig([2, 2, 2], 8);
    let source2 = r2.mover.moves();
    source2.complete();
    assert!(source2.is_complete());
    let late = Arc::new(RecordingReceiver::default());
    source2.clone().add_downstream(late.clone());
    assert_eq!(late.completes.load(Ordering::Acquire), 1);
    assert_eq!(late.upstreams.load(Ordering::Acquire), 0);
    assert!(late.errors.lock().unwrap().is_empty());
}

#[test]
fn moves_fires_on_complete_once_and_at_once_when_registered_late() {
    let r = rig([2, 2, 2], 4);
    let moves = r.mover.moves();
    let fired = Arc::new(AtomicU32::new(0));
    let count = |fired: &Arc<AtomicU32>| {
        let fired = fired.clone();
        Box::new(move || {
            fired.fetch_add(1, Ordering::SeqCst);
        }) as Box<dyn FnOnce() + Send>
    };
    assert!(moves.on_complete(count(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 0, "not before the completion");
    moves.complete();
    moves.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "once");
    assert!(moves.on_complete(count(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 2, "registered after: at once");
}
