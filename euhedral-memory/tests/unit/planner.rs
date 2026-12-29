use std::sync::OnceLock;

use super::*;

type OwnerHook = OnceLock<Arc<dyn Fn(OwnerId) + Send + Sync>>;

#[derive(Default)]
pub(super) struct Hooks {
    before_pin_cas: OwnerHook,
    after_pin_cas: OwnerHook,
    before_owner_retire: OwnerHook,
    before_report_name: OwnerHook,
    before_owner_slot_take: OnceLock<Arc<dyn Fn(&'static str) + Send + Sync>>,
    pub(super) after_order_offer: OnceLock<Arc<dyn Fn() + Send + Sync>>,
    pub(super) on_graph_slot_live: OnceLock<Arc<dyn Fn(usize) + Send + Sync>>,
    tree_visits: AtomicU64,
    admit_item_visits: AtomicU64,
}

impl Hooks {
    pub(super) fn on_before_pin_cas(&self, owner: OwnerId) {
        if let Some(hook) = self.before_pin_cas.get() {
            hook(owner);
        }
    }

    pub(super) fn on_after_pin_cas(&self, owner: OwnerId) {
        if let Some(hook) = self.after_pin_cas.get() {
            hook(owner);
        }
    }

    pub(super) fn on_before_owner_retire(&self, owner: OwnerId) {
        if let Some(hook) = self.before_owner_retire.get() {
            hook(owner);
        }
    }

    pub(super) fn on_before_report_name(&self, owner: OwnerId) {
        if let Some(hook) = self.before_report_name.get() {
            hook(owner);
        }
    }

    pub(super) fn on_before_owner_slot_take(&self, name: &'static str) {
        if let Some(hook) = self.before_owner_slot_take.get() {
            hook(name);
        }
    }

    pub(super) fn on_after_order_offer(&self) {
        if let Some(hook) = self.after_order_offer.get() {
            hook();
        }
    }

    pub(super) fn on_graph_slot_live(&self, slot_idx: usize) {
        if let Some(hook) = self.on_graph_slot_live.get() {
            hook(slot_idx);
        }
    }
}

impl Planner {
    pub(super) fn record_tree_visit(&self) {
        self.hooks.tree_visits.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn take_tree_visits(&self) -> u64 {
        self.hooks.tree_visits.swap(0, Ordering::Relaxed)
    }

    pub(crate) fn record_admit_item_visit(&self) {
        self.hooks.admit_item_visits.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn take_admit_item_visits(&self) -> u64 {
        self.hooks.admit_item_visits.swap(0, Ordering::Relaxed)
    }
}

const GIB: u64 = 1 << 30;

#[test]
fn orders_pending_never_underflows_when_drained_immediately_after_offer() {
    let p = Planner::new([LocationSpec {
        kind: LocationKind::Device { ordinal: 0 },
        capacity: 10 * GIB,
        reserve: 0,
    }]);
    let dev = p.location(LocationKind::Device { ordinal: 0 }).unwrap();
    let low = p.open_owner(
        OwnerSpec::new("elastic", Priority(1), Scope::Epoch(1)).on_give_back(Arc::new(|_| {})),
    );
    let _held = p.elastic(low, dev, 0, 10 * GIB, "slots").unwrap();
    let high = p.open_owner(OwnerSpec::new("high", Priority(100), Scope::Plan(1)));

    let observed = Arc::new(AtomicU64::new(u64::MAX - 1));
    let drained = Arc::new(AtomicU64::new(0));
    {
        let p_hook = Arc::downgrade(&p);
        let observed = observed.clone();
        let drained = drained.clone();
        let _ = p.hooks.after_order_offer.set(Arc::new(move || {
            let p_hook = p_hook.upgrade().expect("planner alive during test hook");
            let source = p_hook.give_backs();
            let n = source.pull(&mut |_| {}, &mut |_| false, 1);
            drained.store(n, Ordering::Release);
            observed.store(p_hook.orders_pending(), Ordering::Release);
        }));
    }

    assert!(matches!(
        p.claim_or_reclaim(high, dev, GIB, "x"),
        ClaimResult::Reclaiming(_)
    ));
    assert_eq!(drained.load(Ordering::Acquire), 1, "order was drained");
    assert_eq!(
        observed.load(Ordering::Acquire),
        0,
        "orders_pending must not underflow when drained right after offer"
    );
    assert_eq!(p.orders_pending(), 0);
}

#[test]
fn orders_pending_stays_unchanged_while_stop_refuses_frame() {
    let p = Planner::new([LocationSpec {
        kind: LocationKind::Device { ordinal: 0 },
        capacity: 10 * GIB,
        reserve: 0,
    }]);
    let dev = p.location(LocationKind::Device { ordinal: 0 }).unwrap();
    let low = p.open_owner(
        OwnerSpec::new("elastic", Priority(1), Scope::Epoch(1)).on_give_back(Arc::new(|_| {})),
    );
    let _held = p.elastic(low, dev, 0, 10 * GIB, "slots").unwrap();
    let high = p.open_owner(OwnerSpec::new("high", Priority(100), Scope::Plan(1)));

    assert!(matches!(
        p.claim_or_reclaim(high, dev, GIB, "x"),
        ClaimResult::Reclaiming(_)
    ));
    assert_eq!(p.orders_pending(), 1);

    let mut seen_in_stop = None;
    let pulled = p.give_backs().pull(
        &mut |_| panic!("refused frame must not reach consumer"),
        &mut |_| {
            seen_in_stop = Some(p.orders_pending());
            true
        },
        1,
    );
    assert_eq!(pulled, 0);
    assert_eq!(
        seen_in_stop,
        Some(1),
        "orders_pending must not decrement before stop accepts the frame"
    );
    assert_eq!(p.orders_pending(), 1);
}

#[test]
fn end_owner_tears_down_deep_and_wide_trees_in_exact_post_order_and_linear_visits() {
    const N: usize = 512;
    let p = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: (N as u64 + 32) * 1024,
            reserve: 0,
        }],
        N + 32,
    );
    let dev = LocationId(0);

    // First exercise a mixed wide/deep tree where a recycled child slot sits below its parent slot.
    let placeholder = p.open_owner(OwnerSpec::new("placeholder", Priority(1), Scope::Plan(1)));
    let root = p.open_owner(OwnerSpec::new("root", Priority(10), Scope::Plan(1)));
    let child_b = p.open_owner(OwnerSpec::new("b", Priority(10), Scope::Plan(1)).child_of(root));
    assert!(p.end_owner(placeholder).is_clean());
    // Recycled slot 0 becomes child_a of `root` (slot 1), so child_a.slot < root.slot < child_b.slot.
    let child_a = p.open_owner(OwnerSpec::new("a", Priority(10), Scope::Plan(1)).child_of(root));
    assert!(child_a.slot < root.slot);
    let grand_a =
        p.open_owner(OwnerSpec::new("a1", Priority(10), Scope::Plan(1)).child_of(child_a));
    let grand_b =
        p.open_owner(OwnerSpec::new("b1", Priority(10), Scope::Plan(1)).child_of(child_b));

    let claims = [
        p.claim(root, dev, 1, "r").unwrap(),
        p.claim(child_a, dev, 2, "a").unwrap(),
        p.claim(child_b, dev, 3, "b").unwrap(),
        p.claim(grand_a, dev, 4, "a1").unwrap(),
        p.claim(grand_b, dev, 5, "b1").unwrap(),
    ];
    let report = p.end_owner(root);
    let leak_names: Vec<&str> = report.leaks.iter().map(|l| l.owner).collect();
    // Ascending slot order among children: child_a (slot 0) before child_b (slot 2); post-order within each.
    assert_eq!(leak_names, vec!["a1", "a", "b1", "b", "root"]);
    drop(claims);

    // Now verify O(n) scaling and exact leaf-to-root order on a deep chain of N owners.
    let p2 = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: (N as u64 + 1) * (N as u64),
            reserve: 0,
        }],
        N,
    );
    let mut chain = Vec::with_capacity(N);
    let mut chain_claims = Vec::with_capacity(N);
    let mut parent = None;
    for depth in 0..N {
        let mut spec = OwnerSpec::new("node", Priority(10), Scope::Epoch(1));
        if let Some(par) = parent {
            spec = spec.child_of(par);
        }
        let id = p2.open_owner(spec);
        chain_claims.push(p2.claim(id, dev, (depth + 1) as u64, "c").unwrap());
        chain.push(id);
        parent = Some(id);
    }
    let _ = p2.take_tree_visits();
    let report = p2.end_owner(chain[0]);
    let visits = p2.take_tree_visits();
    let bytes: Vec<u64> = report.leaks.iter().map(|l| l.bytes).collect();
    let expected: Vec<u64> = (1..=N as u64).rev().collect();
    assert_eq!(bytes, expected, "deep chain tears down leaf-to-root");
    assert!(
        visits <= 3 * N as u64,
        "end_owner must scale linearly: got {visits} visits for {N} owners"
    );
    drop(chain_claims);
}

#[test]
fn end_scope_tears_down_forest_in_exact_order_and_linear_visits() {
    const N: usize = 512;
    let p = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: (N as u64 + 16) * 1024,
            reserve: 0,
        }],
        N + 16,
    );
    let dev = LocationId(0);
    let bystander = p.open_owner(OwnerSpec::new("keep", Priority(10), Scope::Process));
    let keep_claim = p.claim(bystander, dev, 777, "keep").unwrap();

    // Build a forest of 2-level trees in Scope::Epoch(42), plus cross-scope children that must
    // also be torn down with their parent.
    let mut claims = Vec::new();
    let mut expected_bytes = Vec::new();
    for i in 0..(N / 2) {
        let parent = p.open_owner(OwnerSpec::new("parent", Priority(10), Scope::Epoch(42)));
        let child_scope = if i % 2 == 0 {
            Scope::Epoch(42)
        } else {
            Scope::Lease(i as u64)
        };
        let child =
            p.open_owner(OwnerSpec::new("child", Priority(10), child_scope).child_of(parent));
        let p_bytes = (i as u64) * 2 + 1;
        let c_bytes = (i as u64) * 2 + 2;
        claims.push(p.claim(parent, dev, p_bytes, "p").unwrap());
        claims.push(p.claim(child, dev, c_bytes, "c").unwrap());
        expected_bytes.push(c_bytes);
        expected_bytes.push(p_bytes);
    }

    let _ = p.take_tree_visits();
    let report = p.end_scope(Scope::Epoch(42));
    let visits = p.take_tree_visits();
    let got_bytes: Vec<u64> = report.leaks.iter().map(|l| l.bytes).collect();
    assert_eq!(got_bytes, expected_bytes);
    assert!(
        visits <= 3 * (N as u64 + 16),
        "end_scope must scale linearly: got {visits} visits for {N} owners"
    );
    assert!(p.slot(bystander).live(), "other scopes remain live");
    drop(claims);
    drop(keep_claim);
    assert!(p.end_owner(bystander).is_clean());
}

#[test]
fn end_owner_handles_deep_chain_without_stack_overflow() {
    const DEPTH: usize = 4096;
    let p = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: GIB,
            reserve: 0,
        }],
        DEPTH,
    );
    let mut parent = None;
    let mut root = None;
    for _ in 0..DEPTH {
        let mut spec = OwnerSpec::new("deep", Priority(10), Scope::Plan(1));
        if let Some(par) = parent {
            spec = spec.child_of(par);
        }
        let id = p.open_owner(spec);
        if root.is_none() {
            root = Some(id);
        }
        parent = Some(id);
    }
    let _ = p.take_tree_visits();
    assert!(p.end_owner(root.unwrap()).is_clean());
    let visits = p.take_tree_visits();
    assert!(visits <= 3 * DEPTH as u64, "got {visits} visits");
    // Every slot was recycled, so opening DEPTH more owners succeeds.
    let mut reopened = Vec::with_capacity(DEPTH);
    for _ in 0..DEPTH {
        reopened.push(p.open_owner(OwnerSpec::new("re", Priority(10), Scope::Plan(2))));
    }
    assert!(p.end_scope(Scope::Plan(2)).is_clean());
}

#[test]
fn child_graph_discards_slot_recycled_mid_snapshot_without_ending_new_owner() {
    let p = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: GIB,
            reserve: 0,
        }],
        4,
    );
    let root = p.open_owner(OwnerSpec::new("root", Priority(10), Scope::Epoch(1)));
    let child = p.open_owner(OwnerSpec::new("child", Priority(10), Scope::Epoch(1)).child_of(root));
    assert_eq!(root.slot, 0);
    assert_eq!(child.slot, 1);

    let reopened: Arc<OnceLock<OwnerId>> = Arc::new(OnceLock::new());
    {
        let p_hook = p.clone();
        let reopened = reopened.clone();
        let _ = p.hooks.on_graph_slot_live.set(Arc::new(move |slot_idx| {
            // `ChildGraph::build` walks slots in reverse (`1`, then `0`).
            if slot_idx == child.slot as usize {
                // Recycle `child`'s slot: increments generation while stale `parent`/`scope` remain.
                let _ = p_hook.end_owner(child);
            } else if slot_idx == root.slot as usize {
                // Reopen the recycled slot for an unrelated owner before `end_tree_with_graph` runs.
                let bystander =
                    p_hook.open_owner(OwnerSpec::new("bystander", Priority(10), Scope::Process));
                assert_eq!(bystander.slot, child.slot);
                assert_eq!(bystander.generation, child.generation + 1);
                let _ = reopened.set(bystander);
            }
        }));
    }

    assert!(p.end_owner(root).is_clean());
    let bystander = *reopened
        .get()
        .expect("hook reopened recycled slot as bystander");
    assert!(
        p.slot(bystander).is(bystander) && p.slot(bystander).live(),
        "unrelated owner reusing a recycled slot must not be ended by a torn ChildGraph snapshot"
    );
    assert!(p.end_owner(bystander).is_clean());

    // Same torn-read protection for `end_scope`: a recycled slot whose stale `scope` matched
    // the target scope must not be ended after being reopened in another scope.
    let p2 = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: GIB,
            reserve: 0,
        }],
        4,
    );
    let first = p2.open_owner(OwnerSpec::new("first", Priority(10), Scope::Epoch(2)));
    let second = p2.open_owner(OwnerSpec::new("second", Priority(10), Scope::Epoch(2)));
    let reopened_scope: Arc<OnceLock<OwnerId>> = Arc::new(OnceLock::new());
    {
        let p_hook = p2.clone();
        let reopened_scope = reopened_scope.clone();
        let _ = p2.hooks.on_graph_slot_live.set(Arc::new(move |slot_idx| {
            if slot_idx == second.slot as usize {
                let _ = p_hook.end_owner(second);
            } else if slot_idx == first.slot as usize {
                let bystander = p_hook.open_owner(OwnerSpec::new(
                    "scope-bystander",
                    Priority(10),
                    Scope::Process,
                ));
                assert_eq!(bystander.slot, second.slot);
                assert_eq!(bystander.generation, second.generation + 1);
                let _ = reopened_scope.set(bystander);
            }
        }));
    }
    assert!(p2.end_scope(Scope::Epoch(2)).is_clean());
    let scope_bystander = *reopened_scope
        .get()
        .expect("hook reopened recycled slot during end_scope");
    assert!(
        p2.slot(scope_bystander).is(scope_bystander) && p2.slot(scope_bystander).live(),
        "unrelated owner reusing a recycled slot must not be ended by end_scope"
    );
    assert!(p2.end_owner(scope_bystander).is_clean());
}

#[test]
fn overlapping_owner_requests_can_take_the_fresh_slot_and_the_returned_slot() {
    use euhedral_data_structures::sync::LifecycleMutex;
    use std::sync::mpsc::channel;
    use std::time::Duration;

    let planner = Planner::with_owners([], 2);
    let original = planner.open_owner(OwnerSpec::new("original", Priority(1), Scope::Process));
    let (arrived, waiting) = channel();
    let (resume_first, first_ready) = channel();
    let (resume_second, second_ready) = channel();
    let first_ready = LifecycleMutex::new(first_ready);
    let second_ready = LifecycleMutex::new(second_ready);
    let deadline = Duration::from_secs(10);
    let installed = planner
        .hooks
        .before_owner_slot_take
        .set(Arc::new(move |name| {
            arrived.send(name).unwrap();
            let ready = match name {
                "first" => &first_ready,
                "second" => &second_ready,
                _ => panic!("unexpected owner request: {name}"),
            };
            ready
                .lock()
                .recv_timeout(deadline)
                .expect("owner request was never released");
        }));
    assert!(installed.is_ok());

    let (first, second) = std::thread::scope(|scope| {
        let first = scope
            .spawn(|| planner.open_owner(OwnerSpec::new("first", Priority(2), Scope::Process)));
        let second = scope
            .spawn(|| planner.open_owner(OwnerSpec::new("second", Priority(3), Scope::Process)));
        let mut requests = [
            waiting
                .recv_timeout(deadline)
                .expect("first request never reached admission"),
            waiting
                .recv_timeout(deadline)
                .expect("second request never reached admission"),
        ];
        requests.sort_unstable();
        assert_eq!(requests, ["first", "second"]);
        assert!(planner.end_owner(original).is_clean());
        resume_first.send(()).unwrap();
        let first = first.join().unwrap();
        resume_second.send(()).unwrap();
        (
            first,
            second
                .join()
                .expect("second outstanding request failed despite the returned slot"),
        )
    });

    assert_eq!(planner.priority_of(first), Some(Priority(2)));
    assert_eq!(planner.priority_of(second), Some(Priority(3)));
    assert_eq!(planner.priority_of(original), None);
}

#[test]
fn an_owner_slot_stays_distinct_after_crossing_the_32_bit_generation_boundary() {
    let planner = Planner::with_owners([], 2);
    let spec = OwnerSpec::new("owner", Priority(1), Scope::Process);
    let stale = planner.open_owner(spec.clone());
    assert!(planner.end_owner(stale).is_clean());

    planner
        .slot(stale)
        .generation
        .store(u64::from(u32::MAX), Ordering::Relaxed);
    let last_u32 = planner.open_owner(spec.clone());
    assert!(planner.end_owner(last_u32).is_clean());
    let current = planner.open_owner(spec);
    let child =
        planner.open_owner(OwnerSpec::new("child", Priority(2), Scope::Process).child_of(current));

    assert_eq!(current.slot, stale.slot);
    assert_eq!(current.generation, u64::from(u32::MAX) + 1);
    assert_eq!(planner.priority_of(stale), None);
    assert_eq!(planner.priority_of(last_u32), None);
    assert!(planner.end_owner(stale).is_clean());
    assert_eq!(planner.priority_of(child), Some(Priority(2)));
    assert!(planner.end_owner(current).is_clean());
    assert_eq!(planner.priority_of(child), None);
}

fn owner_gate(
    hook: &OwnerHook,
    matches: impl Fn(OwnerId) -> bool + Send + Sync + 'static,
) -> (std::sync::mpsc::Receiver<()>, std::sync::mpsc::Sender<()>) {
    use euhedral_data_structures::sync::LifecycleMutex;
    use std::sync::atomic::AtomicBool;
    use std::sync::mpsc::channel;

    let (arrived, waiting) = channel();
    let (resume, ready) = channel();
    let ready = LifecycleMutex::new(ready);
    let used = AtomicBool::new(false);
    assert!(
        hook.set(Arc::new(move |candidate| {
            if matches(candidate) && !used.swap(true, Ordering::Relaxed) {
                arrived.send(()).unwrap();
                ready
                    .lock()
                    .recv_timeout(std::time::Duration::from_secs(10))
                    .expect("owner operation was never released");
            }
        }))
        .is_ok()
    );
    (waiting, resume)
}

#[test]
fn an_outstanding_retirement_cannot_end_the_replacement_owner() {
    use std::time::Duration;

    let planner = Planner::with_owners([], 1);
    let old = planner.open_owner(OwnerSpec::new("old", Priority(1), Scope::Process));
    let (paused, resume) = owner_gate(&planner.hooks.before_owner_retire, move |candidate| {
        candidate == old
    });
    let replacement = std::thread::scope(|scope| {
        let retirement = scope.spawn(|| planner.end_owner(old));
        paused
            .recv_timeout(Duration::from_secs(10))
            .expect("retirement never reached its LIVE change");
        assert!(planner.end_owner(old).is_clean());
        let replacement =
            planner.try_open_owner(OwnerSpec::new("replacement", Priority(2), Scope::Process));
        resume.send(()).unwrap();
        assert!(retirement.join().unwrap().is_clean());
        replacement.unwrap_or_else(|spec| planner.try_open_owner(spec).unwrap())
    });

    assert_eq!(planner.priority_of(replacement), Some(Priority(2)));
    assert!(planner.end_owner(replacement).is_clean());
    assert!(
        planner
            .try_open_owner(OwnerSpec::new("reused", Priority(3), Scope::Process))
            .is_ok()
    );
}

#[test]
fn a_stale_claim_returns_the_last_temporary_pin_after_a_replacement_ends() {
    use std::time::Duration;

    let planner = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::HostPageable,
            capacity: 1,
            reserve: 0,
        }],
        1,
    );
    let location = LocationId(0);
    let old = planner.open_owner(OwnerSpec::new("old", Priority(1), Scope::Process));
    let stale_claim = move |candidate| {
        candidate == old && std::thread::current().name() == Some("stale planner claim")
    };
    let (before, resume_before) = owner_gate(&planner.hooks.before_pin_cas, stale_claim);
    let (after, resume_after) = owner_gate(&planner.hooks.after_pin_cas, stale_claim);
    std::thread::scope(|scope| {
        let claim = std::thread::Builder::new()
            .name("stale planner claim".into())
            .spawn_scoped(scope, || planner.claim(old, location, 1, "stale"))
            .unwrap();
        before
            .recv_timeout(Duration::from_secs(10))
            .expect("stale claim never reached the pin CAS");
        assert!(planner.end_owner(old).is_clean());
        let replacement =
            planner.open_owner(OwnerSpec::new("replacement", Priority(2), Scope::Process));
        resume_before.send(()).unwrap();
        after
            .recv_timeout(Duration::from_secs(10))
            .expect("stale claim never acquired its temporary pin");
        assert!(planner.end_owner(replacement).is_clean());
        resume_after.send(()).unwrap();
        assert!(claim.join().unwrap().is_err());
    });

    assert_eq!(planner.free(location), 1);
    assert!(
        planner
            .try_open_owner(OwnerSpec::new("reused", Priority(3), Scope::Process))
            .is_ok()
    );
}

#[test]
fn snapshot_keeps_an_owner_name_with_its_sampled_claim_during_reuse() {
    use std::time::Duration;

    let planner = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::HostPageable,
            capacity: 1,
            reserve: 0,
        }],
        1,
    );
    let location = LocationId(0);
    let owner = planner.open_owner(OwnerSpec::new("prior", Priority(1), Scope::Plan(1)));
    let claim = planner.claim(owner, location, 1, "snapshot").unwrap();
    let (sampled, resume) = owner_gate(&planner.hooks.before_report_name, move |candidate| {
        candidate == owner
    });

    let (snapshot, competing) = std::thread::scope(|scope| {
        let report = scope.spawn(|| planner.snapshot());
        sampled
            .recv_timeout(Duration::from_secs(10))
            .expect("snapshot never sampled the first owner's claim");
        assert!(!planner.end_owner(owner).is_clean());
        drop(claim);
        let competing =
            planner.try_open_owner(OwnerSpec::new("later", Priority(2), Scope::Plan(2)));
        resume.send(()).unwrap();
        (report.join().unwrap(), competing)
    });

    assert_eq!(snapshot.owners, [("prior", Scope::Plan(1), location, 1)]);
    let refused =
        competing.expect_err("the snapshot must pin the first owner until its row is collected");
    assert!(planner.try_open_owner(refused).is_ok());
}

#[test]
fn baseline_check_reports_the_retired_owner_while_its_final_claim_is_returned() {
    use std::time::Duration;

    let planner = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::HostPageable,
            capacity: 1,
            reserve: 0,
        }],
        1,
    );
    let location = LocationId(0);
    let baseline = planner.snapshot();
    let owner = planner.open_owner(OwnerSpec::new("prior", Priority(1), Scope::Plan(1)));
    let claim = planner.claim(owner, location, 1, "baseline").unwrap();
    assert!(!planner.end_owner(owner).is_clean());
    let (sampled, resume) = owner_gate(&planner.hooks.before_report_name, move |candidate| {
        candidate == owner
    });

    let (report, competing) = std::thread::scope(|scope| {
        let report = scope.spawn(|| planner.check_baseline(&baseline));
        sampled
            .recv_timeout(Duration::from_secs(10))
            .expect("baseline check never sampled the retired owner's claim");
        drop(claim);
        let competing =
            planner.try_open_owner(OwnerSpec::new("later", Priority(2), Scope::Plan(2)));
        resume.send(()).unwrap();
        (report.join().unwrap(), competing)
    });

    assert_eq!(report.leaks.len(), 1);
    let leak = &report.leaks[0];
    assert_eq!(
        (leak.owner, leak.scope, leak.location, leak.bytes),
        ("prior", Scope::Plan(1), location, 1)
    );
    let refused = competing
        .expect_err("baseline check must pin the retired owner until its row is collected");
    assert!(planner.try_open_owner(refused).is_ok());
}
