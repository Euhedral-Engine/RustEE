use super::*;
use crate::planner::{LocationKind, LocationSpec, OwnerSpec, Scope};
use std::collections::BTreeMap;
use std::sync::OnceLock;
use std::sync::atomic::AtomicUsize;
use std::time::{Duration, Instant};

#[derive(Default)]
pub(super) struct Hooks {
    pub(super) index_steps: AtomicU64,
    pub(super) after_dirty_swap: OnceLock<Arc<dyn Fn(u32) + Send + Sync>>,
}

impl Hooks {
    pub(super) fn record_index_step(&self) {
        self.index_steps.fetch_add(1, Ordering::Relaxed);
    }

    pub(super) fn after_dirty_swap(&self, index: u32) {
        if let Some(hook) = self.after_dirty_swap.get() {
            hook(index);
        }
    }
}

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
    let mut exp_spilled: Vec<BTreeMap<usize, Reverse<(u16, usize)>>> = vec![BTreeMap::new(); tiers];
    let mut exp_waiting = vec![0usize; tiers];

    for (i, c) in mover.cells.iter().enumerate() {
        let state = c.state();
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
    r.mover.hooks.index_steps.store(0, Ordering::Relaxed);
    for _ in 0..16 {
        r.mover.pump();
    }
    assert_eq!(
        r.mover.hooks.index_steps.load(Ordering::Relaxed),
        0,
        "idle pumps must not scan all {R} residents"
    );

    // 2. Evicting K residents via give-back must scale with O(K), not O(K * R).
    r.mover.hooks.index_steps.store(0, Ordering::Relaxed);
    r.mover.give_back(GiveBack {
        owner: owners[0],
        location: a,
        bytes: u64::from(K) * SLOT,
    });
    let evict_steps = r.mover.hooks.index_steps.load(Ordering::Relaxed);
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
    r.mover.hooks.index_steps.store(0, Ordering::Relaxed);
    r.mover.pump();
    let bring_back_steps = r.mover.hooks.index_steps.load(Ordering::Relaxed);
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
        .hooks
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
fn finish_task_does_not_steal_cancel_flag_after_lifo_cell_reuse() {
    let r = make_rig([2, 2, 2], 4);
    let [a, b, _] = r.locations;
    let lo = r
        .planner
        .open_owner(OwnerSpec::new("lo", Priority(10), Scope::Process));

    let id0 = r.mover.place(lo, a, SLOT, noop()).unwrap();
    assert_eq!(id0.index, 0);
    // Reconcile cell 0 so `cells[0].dirty == false` before starting the move.
    r.mover.pump();
    r.mover.move_to(id0, b).unwrap();
    // Drain dirty from `move_to` so `finish_task`'s `mark_dirty(0)` enters `after_dirty_swap`.
    {
        let mut idx = r.mover.index.try_claim().unwrap();
        idx.drain_dirty(&r.mover);
    }

    let deadline = Instant::now() + Duration::from_secs(10);
    let dirty_gate = CopyGate::new(deadline);
    install_dirty_gate(&r.mover, id0.index, &dirty_gate);
    dirty_gate.arm();

    let id1 = std::thread::scope(|scope| {
        let _stop = StopGuard(&dirty_gate.stop);
        let mover = &r.mover;
        let pumper = scope.spawn(move || {
            mover.pump();
        });
        // `pumper` is paused inside `finish_task(id0)` right after transitioning cell 0 to RESIDENT.
        dirty_gate.wait_entered("finish_task paused in mark_dirty(0)");

        // Release `id0`, immediately reuse cell 0 via LIFO `free_cells` as `id1` (gen + 1),
        // start moving `id1`, and cancel `id1` while `pumper` is still inside `finish_task(id0)`.
        assert!(r.mover.release(id0));
        let id1 = r.mover.place(lo, a, SLOT, noop()).unwrap();
        assert_eq!(id1.index, id0.index);
        assert_eq!(id1.generation, id0.generation + 1);
        r.mover.move_to(id1, b).unwrap();
        assert!(r.mover.release(id1));

        // Let `finish_task(id0)` finish: it must NOT clear `id1`'s cancel bit.
        dirty_gate.release();
        pumper.join().unwrap();
        id1
    });

    // Settling must honor `id1`'s cancellation and free every slot and cell cleanly.
    settle(&r.mover);
    assert!(r.mover.whereabouts(id1).is_none());
    assert!(!r.mover.release(id0), "stale generation release is a no-op");
    assert_eq!(r.pools[0].free(), 2);
    assert_eq!(r.pools[1].free(), 2);
    assert_index_matches_cells(&r.mover);
    assert!(r.planner.end_owner(lo).is_clean());
}

#[test]
fn move_frame_pool_recycles_frames_including_after_panicking_handler() {
    use euhedral_core::generics::AbstractExecutor;
    use euhedral_core::impls::DefaultExecutor;

    let r = make_rig([2, 2, 2], 8);
    let [a, b, _] = r.locations;
    let owner = r
        .planner
        .open_owner(OwnerSpec::new("owner", Priority(50), Scope::Process));
    let panic_next = Arc::new(AtomicBool::new(false));
    let panic_flag = panic_next.clone();
    let id = r
        .mover
        .place(
            owner,
            a,
            SLOT,
            Arc::new(move |_| {
                if panic_flag.swap(false, Ordering::AcqRel) {
                    panic!("deliberate handler panic");
                }
            }),
        )
        .unwrap();

    let source = r.mover.moves();
    let mut target = b;
    for round in 0..6 {
        if round == 2 {
            panic_next.store(true, Ordering::Release);
        }
        r.mover.move_to(id, target).unwrap();
        settle(&r.mover);
        let mut frames = Vec::new();
        assert_eq!(source.pull(&mut |f| frames.push(f), &mut |_| false, 4), 1);
        for f in frames {
            DefaultExecutor::new().run(f);
        }
        target = if target == b { a } else { b };
    }

    let recycled = r
        .mover
        .frame_pool
        .try_enter()
        .expect("pool uncontended")
        .total_recycled();
    assert!(
        recycled >= 5,
        "expected MoveFrames to recycle across all rounds including after panic, got {recycled}"
    );
}

#[test]
fn mover_with_options_sets_key_pacing_windows_on_source() {
    let r = make_rig([2, 2, 2], 8);
    let [_, b, _] = r.locations;
    let options = MoverOptions {
        pacing_base: Duration::from_micros(75),
        pacing_max: Duration::from_millis(2),
    };
    let mover = Mover::with_options(
        &r.planner,
        r.pools.clone(),
        vec![r.copier.clone()],
        Some(b),
        8,
        options,
    )
    .unwrap();
    assert_eq!(mover.source.pacing.base_window(), Duration::from_micros(75));
    assert_eq!(mover.source.pacing.max_window(), Duration::from_millis(2));
}
