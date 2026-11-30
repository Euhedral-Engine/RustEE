use super::Topology;
use crate::monitor::HardwareUtilization;
use crate::util::CpuSet;
use euhedral_data_structures::sync::{ClaimCell, LifecycleMutex};
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};

/// The effective CPUs, cores and core-to-CPU map of one socket.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectiveSocketTopology {
    /// Bumped each time this socket's membership changes; 1 on its first publication.
    pub version: u64,
    pub socket_id: usize,
    pub effective_cores: CpuSet,
    pub effective_cpus: CpuSet,
    /// Indexed by global core id (`max_core_id + 1` entries); `None` for a core with no effective
    /// CPU on this socket.
    pub effective_core_to_cpu: Vec<Option<CpuSet>>,
}

/// One published effective topology.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectiveSystemTopology {
    pub effective_sockets: CpuSet,
    pub effective_cores: CpuSet,
    pub effective_cpus: CpuSet,
    /// Indexed by socket id (`max_socket_id + 1` entries); `None` for an inactive socket.
    pub socket_topologies: Vec<Option<EffectiveSocketTopology>>,
    /// Bumped on every membership change; 0 until the first publication.
    pub global_version: u64,
}

impl EffectiveSystemTopology {
    /// The active sockets in ascending id order, without the `None` holes.
    pub fn active_sockets(&self) -> impl Iterator<Item = &EffectiveSocketTopology> {
        self.socket_topologies.iter().flatten()
    }
}

struct PendingUpdate {
    seq: u64,
    effective_cpus: CpuSet,
}

#[derive(Debug)]
struct DrainState {
    socket_versions: Vec<u64>,
    applied_seq: u64,
    current: Arc<EffectiveSystemTopology>,
}

/// Tracks which part of a topology is currently usable and publishes it as an immutable snapshot
/// (upstream `TopologyMapper`).
///
/// Effective membership is the intersection of what the resource monitor reports as effective, the
/// topology's CPU set and the CPUs allowed at construction. A snapshot is published, and versions
/// move, only when membership changes.
///
/// Updates are lock-free and safe inside a hot scope: each caller stamps a monotonic sequence,
/// installs the greatest-sequence pending update into a single atomic pointer slot, and tries to
/// claim the single-owner drainer. Contending callers leave their update in the pending slot and
/// return without blocking; the active drainer loops until no pending update remains, hands each
/// new snapshot off through a single-slot atomic pointer mailbox, and then publishes its version
/// into an atomic counter. [`global_version`](Self::global_version) reads that counter wait-free;
/// [`effective_topology`](Self::effective_topology) is a cold read that drains the mailbox under
/// a lifecycle lock.
#[derive(Debug)]
pub struct TopologyMapper {
    topology: Topology,
    allowed_cpus: CpuSet,
    next_seq: AtomicU64,
    pending: AtomicPtr<PendingUpdate>,
    drain: ClaimCell<DrainState>,
    global_version: AtomicU64,
    latest_pending: AtomicPtr<Arc<EffectiveSystemTopology>>,
    published: LifecycleMutex<Arc<EffectiveSystemTopology>>,
}

impl TopologyMapper {
    /// A mapper over the host topology that allows every CPU.
    pub fn new() -> Self {
        let topology = Topology::system().clone();
        let allowed = topology.cpu_set().clone();
        Self::with_topology(topology, &allowed)
    }

    /// A mapper over the host topology that allows only `allowed_cpus`.
    pub fn with_allowed(allowed_cpus: &CpuSet) -> Self {
        Self::with_topology(Topology::system().clone(), allowed_cpus)
    }

    pub fn with_topology(topology: Topology, allowed_cpus: &CpuSet) -> Self {
        let allowed_cpus = allowed_cpus.intersection(topology.cpu_set());
        let sockets = topology.socket_count();
        let initial = Arc::new(EffectiveSystemTopology {
            effective_sockets: CpuSet::new(),
            effective_cores: CpuSet::new(),
            effective_cpus: CpuSet::new(),
            socket_topologies: vec![None; sockets],
            global_version: 0,
        });
        Self {
            topology,
            allowed_cpus,
            next_seq: AtomicU64::new(1),
            pending: AtomicPtr::new(ptr::null_mut()),
            drain: ClaimCell::new(DrainState {
                socket_versions: vec![0; sockets],
                applied_seq: 0,
                current: Arc::clone(&initial),
            }),
            global_version: AtomicU64::new(0),
            latest_pending: AtomicPtr::new(ptr::null_mut()),
            published: LifecycleMutex::new(initial),
        }
    }

    pub fn topology(&self) -> &Topology {
        &self.topology
    }

    pub fn allowed_cpus(&self) -> &CpuSet {
        &self.allowed_cpus
    }

    /// The latest published effective topology snapshot.
    ///
    /// Cold read path: takes a lifecycle lock to drain any pending publication from the lock-free
    /// update mailbox and clone the published `Arc`. Tick updates never touch this lock. Hot paths
    /// that only need to detect membership changes should call
    /// [`global_version`](Self::global_version).
    pub fn effective_topology(&self) -> Arc<EffectiveSystemTopology> {
        let mut published = self.published.lock();
        let raw = self.latest_pending.swap(ptr::null_mut(), Ordering::AcqRel);
        if !raw.is_null() {
            // SAFETY: Every non-null pointer in `latest_pending` came from `Box::into_raw` in
            // `apply`, and `swap` transferred exclusive ownership of `raw` to this thread while
            // `self.published` serializes all readers.
            *published = *unsafe { Box::from_raw(raw) };
            // Advance `global_version` before releasing `published` so a caller that drains a
            // snapshot ahead of `apply`'s counter update never observes a lower `global_version()`.
            self.global_version
                .fetch_max(published.global_version, Ordering::Release);
        }
        Arc::clone(&published)
    }

    /// The CPUs that are effective now: the monitor's, within the topology and the allowed set.
    ///
    /// Cold read path; delegates to [`effective_topology`](Self::effective_topology).
    pub fn effective_cpus(&self) -> CpuSet {
        self.effective_topology().effective_cpus.clone()
    }

    /// The version of the latest published effective topology, read wait-free.
    ///
    /// Safe to call inside a hot scope. Any subsequent
    /// [`effective_topology`](Self::effective_topology) call observes a snapshot whose
    /// `global_version` is at least the returned value, and any call after
    /// [`effective_topology`](Self::effective_topology) observes a value at least that snapshot's
    /// `global_version`.
    pub fn global_version(&self) -> u64 {
        self.global_version.load(Ordering::Acquire)
    }

    /// The socket's current effective topology, or `None` when the socket is inactive or out of
    /// range.
    ///
    /// Cold read path; delegates to [`effective_topology`](Self::effective_topology).
    pub fn effective_socket_topology(&self, socket_id: usize) -> Option<EffectiveSocketTopology> {
        self.effective_topology()
            .socket_topologies
            .get(socket_id)
            .cloned()
            .flatten()
    }

    /// Feeds one monitor sample's effective CPUs. Lock-free and safe inside a hot scope.
    pub fn update_from(&self, utilization: &HardwareUtilization) {
        self.update(&utilization.global_effective_cpus);
    }

    /// Feeds a set of effective CPUs; publishes only if membership changed. Lock-free and safe
    /// inside a hot scope.
    pub fn update(&self, effective_cpus: &CpuSet) {
        let effective_cpus = effective_cpus
            .intersection(self.topology.cpu_set())
            .intersection(&self.allowed_cpus);
        let seq = self.next_seq.fetch_add(1, Ordering::SeqCst);
        self.enqueue_and_drain(seq, effective_cpus);
    }

    fn enqueue_and_drain(&self, seq: u64, effective_cpus: CpuSet) {
        self.enqueue_max(Box::new(PendingUpdate {
            seq,
            effective_cpus,
        }));
        self.drain_pending();
    }

    /// Installs the update with the greatest sequence in `pending` without dereferencing any
    /// shared raw pointer: every `swap` transfers exclusive ownership of one `Box` in and one out.
    fn enqueue_max(&self, mut candidate: Box<PendingUpdate>) {
        loop {
            let candidate_seq = candidate.seq;
            let raw = Box::into_raw(candidate);
            // SeqCst pairs with `drain_pending`'s post-release `pending.load(SeqCst)` so no
            // installed update can be stranded when a drain owner departs.
            let old = self.pending.swap(raw, Ordering::SeqCst);
            if old.is_null() {
                return;
            }
            // SAFETY: Every non-null pointer in `pending` came from `Box::into_raw` here, and
            // `swap` transferred exclusive ownership of `old` to this thread.
            let prev = unsafe { Box::from_raw(old) };
            if prev.seq > candidate_seq {
                // Displaced a newer update; restore it and loop with a strictly larger sequence.
                candidate = prev;
            } else {
                drop(prev);
                return;
            }
        }
    }

    fn take_pending(&self) -> Option<Box<PendingUpdate>> {
        let raw = self.pending.swap(ptr::null_mut(), Ordering::SeqCst);
        // SAFETY: Any non-null pointer in `pending` came from `Box::into_raw` in `enqueue_max`,
        // and `swap` transferred exclusive ownership of it to this thread.
        (!raw.is_null()).then(|| unsafe { Box::from_raw(raw) })
    }

    fn drain_pending(&self) {
        loop {
            let Some(mut state) = self.drain.try_claim() else {
                return;
            };
            while let Some(update) = self.take_pending() {
                if update.seq > state.applied_seq {
                    state.applied_seq = update.seq;
                    self.apply(&mut state, update.effective_cpus);
                }
            }
            state.release_seq_cst();
            if self.pending.load(Ordering::SeqCst).is_null() {
                return;
            }
        }
    }

    fn apply(&self, state: &mut DrainState, effective_cpus: CpuSet) {
        if effective_cpus == state.current.effective_cpus {
            return;
        }

        let mut cores = Vec::new();
        let mut sockets = Vec::new();
        for cpu in &effective_cpus {
            let info = self
                .topology
                .cpu_info(cpu)
                .expect("effective CPUs are topology CPUs");
            cores.push(info.core);
            sockets.push(info.socket);
        }
        let effective_cores: CpuSet = cores.into_iter().collect();
        let effective_sockets: CpuSet = sockets.into_iter().collect();

        let previous = &state.current;
        let mut socket_topologies = Vec::with_capacity(state.socket_versions.len());
        for (socket_id, version) in state.socket_versions.iter_mut().enumerate() {
            let candidate = effective_sockets
                .contains(socket_id)
                .then(|| self.socket_topology(socket_id, &effective_cpus, &effective_cores));
            let prior = previous.socket_topologies[socket_id].as_ref();
            let changed = match (prior, &candidate) {
                (Some(prior), Some((cores, cpus, _))) => {
                    prior.effective_cores != *cores || prior.effective_cpus != *cpus
                }
                (None, None) => false,
                _ => true,
            };
            if changed {
                *version += 1;
            }
            socket_topologies.push(candidate.map(
                |(effective_cores, effective_cpus, effective_core_to_cpu)| {
                    EffectiveSocketTopology {
                        version: *version,
                        socket_id,
                        effective_cores,
                        effective_cpus,
                        effective_core_to_cpu,
                    }
                },
            ));
        }

        let new_version = previous.global_version + 1;
        let next = Arc::new(EffectiveSystemTopology {
            effective_sockets,
            effective_cores,
            effective_cpus,
            socket_topologies,
            global_version: new_version,
        });
        state.current = Arc::clone(&next);
        let raw = Box::into_raw(Box::new(next));
        let old = self.latest_pending.swap(raw, Ordering::AcqRel);
        if !old.is_null() {
            // SAFETY: Every non-null pointer in `latest_pending` came from `Box::into_raw` here,
            // and `swap` transferred exclusive ownership of `old` to this thread.
            drop(unsafe { Box::from_raw(old) });
        }
        // Release after installing `latest_pending` so any caller observing `new_version` via
        // `global_version()` is guaranteed that `effective_topology()` returns version >=
        // new_version. `fetch_max` keeps `global_version` monotonically non-decreasing when a
        // concurrent `effective_topology()` drains and advances the counter first.
        self.global_version
            .fetch_max(new_version, Ordering::Release);
    }

    fn socket_topology(
        &self,
        socket_id: usize,
        global_cpus: &CpuSet,
        global_cores: &CpuSet,
    ) -> (CpuSet, CpuSet, Vec<Option<CpuSet>>) {
        let info = self
            .topology
            .socket_info(socket_id)
            .expect("effective sockets are topology sockets");
        let cpus = info.cpus.intersection(global_cpus);
        let cores = info.cores.intersection(global_cores);
        let mut core_to_cpu: Vec<Vec<usize>> = vec![Vec::new(); self.topology.core_count()];
        for cpu in &cpus {
            let core = self
                .topology
                .cpu_info(cpu)
                .expect("socket CPUs are topology CPUs")
                .core;
            core_to_cpu[core].push(cpu);
        }
        let core_to_cpu = core_to_cpu
            .into_iter()
            .map(|members| (!members.is_empty()).then(|| members.into_iter().collect()))
            .collect();
        (cores, cpus, core_to_cpu)
    }
}

impl Drop for TopologyMapper {
    fn drop(&mut self) {
        let pending = *self.pending.get_mut();
        if !pending.is_null() {
            // SAFETY: `&mut self` guarantees exclusive access, and any non-null pointer in
            // `pending` came from `Box::into_raw` in `enqueue_max`.
            drop(unsafe { Box::from_raw(pending) });
        }
        let latest = *self.latest_pending.get_mut();
        if !latest.is_null() {
            // SAFETY: `&mut self` guarantees exclusive access, and any non-null pointer in
            // `latest_pending` came from `Box::into_raw` in `apply`.
            drop(unsafe { Box::from_raw(latest) });
        }
    }
}

impl Default for TopologyMapper {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monitor::HardwareUtilizationParts;
    use crate::topology::source::{CoreKind, LogicalCpu, TopologyInput, normalize};
    use euhedral_data_structures::sync::HotScope;
    use std::sync::atomic::AtomicBool;
    use std::sync::{Condvar, Mutex};
    use std::thread;
    use std::time::{Duration, Instant};

    /// Deadline-bounded multi-party rendezvous gate for deterministic concurrent tests.
    struct Rendezvous {
        target: usize,
        arrived: Mutex<usize>,
        cv: Condvar,
    }

    impl Rendezvous {
        fn new(target: usize) -> Self {
            Self {
                target,
                arrived: Mutex::new(0),
                cv: Condvar::new(),
            }
        }

        fn arrive(&self, deadline: Instant, what: &str) {
            let mut count = self.arrived.lock().unwrap();
            *count += 1;
            if *count >= self.target {
                self.cv.notify_all();
                return;
            }
            while *count < self.target {
                let remaining = deadline.saturating_duration_since(Instant::now());
                assert!(!remaining.is_zero(), "timed out waiting for {what}");
                let (next, _) = self.cv.wait_timeout(count, remaining).unwrap();
                count = next;
            }
        }
    }

    struct StopOnDrop<'a>(&'a AtomicBool);

    impl Drop for StopOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    fn four_cpu_two_socket() -> Topology {
        normalize(TopologyInput {
            provider: "linux".to_string(),
            cpus: vec![
                linux_cpu(0, 0, 0),
                linux_cpu(1, 0, 1),
                linux_cpu(2, 1, 0),
                linux_cpu(3, 1, 1),
            ],
            caches: Vec::new(),
        })
        .unwrap()
    }

    fn linux_cpu(id: usize, socket: usize, core: usize) -> LogicalCpu {
        LogicalCpu {
            id,
            socket_key: format!("linux:package:{socket:010}"),
            die_key: "linux:die:0000000000".to_string(),
            core_key: format!("linux:core:{core:010}"),
            kind: CoreKind::Unknown,
        }
    }

    fn two_socket() -> Topology {
        normalize(TopologyInput {
            provider: "linux".to_string(),
            cpus: vec![linux_cpu(0, 0, 0), linux_cpu(3, 0, 1), linux_cpu(7, 1, 0)],
            caches: Vec::new(),
        })
        .unwrap()
    }

    fn bits(ids: &[usize]) -> CpuSet {
        ids.iter().copied().collect()
    }

    #[test]
    fn publishes_owned_coalesced_topology() {
        let mapper = Arc::new(TopologyMapper::with_topology(
            two_socket(),
            &bits(&[0, 3, 7, 100]),
        ));
        let first = {
            let mapper = mapper.clone();
            thread::spawn(move || mapper.update(&bits(&[0, 3])))
        };
        let second = {
            let mapper = mapper.clone();
            thread::spawn(move || mapper.update(&bits(&[0, 3, 7, 100])))
        };
        first.join().unwrap();
        second.join().unwrap();
        mapper.update(&bits(&[0, 3, 7, 100]));

        let topology = mapper.effective_topology();
        assert_eq!(topology.effective_cpus, bits(&[0, 3, 7]));
        assert_eq!(topology.socket_topologies.len(), 2);
        for socket in topology.active_sockets() {
            assert_eq!(socket.effective_core_to_cpu.len(), 3);
        }
        let socket0 = topology.socket_topologies[0].as_ref().unwrap();
        assert_eq!(socket0.effective_core_to_cpu[0], Some(bits(&[0])));
        assert_eq!(socket0.effective_core_to_cpu[2], None);
    }

    #[test]
    fn versions_only_published_membership_changes() {
        let mapper = TopologyMapper::with_topology(two_socket(), &bits(&[0, 3, 7]));
        assert_eq!(mapper.global_version(), 0);
        assert_eq!(mapper.effective_socket_topology(0), None);

        mapper.update(&bits(&[0, 3, 7]));
        let both = mapper.effective_topology();
        assert_eq!(both.global_version, 1);
        assert_eq!(both.socket_topologies[0].as_ref().unwrap().version, 1);
        assert_eq!(both.socket_topologies[1].as_ref().unwrap().version, 1);
        mapper.update(&bits(&[0, 3, 7]));
        assert!(Arc::ptr_eq(&both, &mapper.effective_topology()));

        mapper.update(&bits(&[0, 3]));
        let one = mapper.effective_topology();
        assert_eq!(one.global_version, 2);
        assert_eq!(one.socket_topologies[1], None);
        assert_eq!(one.socket_topologies[0].as_ref().unwrap().version, 1);

        mapper.update(&bits(&[0, 3, 7]));
        let reactivated = mapper.effective_topology();
        assert_eq!(reactivated.global_version, 3);
        assert_eq!(
            reactivated.socket_topologies[1].as_ref().unwrap().version,
            3
        );
        assert_eq!(
            reactivated.socket_topologies[0].as_ref().unwrap().version,
            1
        );
        assert_eq!(mapper.effective_socket_topology(5), None);
    }

    #[test]
    fn membership_outside_the_topology_or_allowed_set_is_ignored() {
        let topology = normalize(TopologyInput {
            provider: "fallback".to_string(),
            cpus: vec![LogicalCpu {
                id: 5,
                socket_key: "fallback:package:0".to_string(),
                die_key: "fallback:die:0".to_string(),
                core_key: "fallback:core:00000000".to_string(),
                kind: CoreKind::Unknown,
            }],
            caches: Vec::new(),
        })
        .unwrap();
        let mapper = TopologyMapper::with_topology(topology, &bits(&[5, 99]));
        assert_eq!(mapper.allowed_cpus(), &bits(&[5]));
        mapper.update(&bits(&[5, 99]));
        assert_eq!(mapper.effective_topology().effective_cpus, bits(&[5]));
        mapper.update(&bits(&[99]));
        assert!(mapper.effective_topology().effective_cpus.is_empty());
        assert_eq!(mapper.global_version(), 2);
    }

    #[test]
    fn publishes_the_system_topology_once() {
        let mapper = TopologyMapper::new();
        let all = Topology::system().cpu_set().clone();
        mapper.update(&all);
        let topology = mapper.effective_topology();
        assert_eq!(topology.effective_cpus, all);
        assert_eq!(topology.global_version, 1);
        for socket in topology.effective_sockets.iter() {
            assert!(
                mapper
                    .effective_socket_topology(socket)
                    .unwrap()
                    .effective_cpus
                    .intersects(&all)
            );
        }
        mapper.update(&all);
        assert_eq!(mapper.global_version(), 1);
    }

    #[test]
    fn updates_from_4_threads_publish_the_greatest_sequence_last() {
        let deadline = Instant::now() + Duration::from_secs(30);
        let mapper = TopologyMapper::with_topology(four_cpu_two_socket(), &bits(&[0, 1, 2, 3]));

        // First: while the drain claim is held, 4 contending threads enqueue scrambled sequences
        // without blocking and leave only the greatest sequence pending.
        let held = mapper.drain.try_claim().expect("drain claim starts free");
        let start = Rendezvous::new(4);
        let scrambled = [(3u64, 2usize), (1, 0), (4, 3), (2, 1)];
        thread::scope(|scope| {
            for (seq, cpu) in scrambled {
                let mapper = &mapper;
                let start = &start;
                scope.spawn(move || {
                    start.arrive(deadline, "concurrent enqueue while claim held");
                    mapper.enqueue_and_drain(seq, bits(&[cpu]));
                });
            }
        });
        assert_eq!(
            mapper.global_version(),
            0,
            "claim holder has not drained yet"
        );
        held.release_seq_cst();
        mapper.drain_pending();
        assert_eq!(mapper.effective_cpus(), bits(&[3]));
        assert_eq!(mapper.global_version(), 1);
        assert!(mapper.pending.load(Ordering::SeqCst).is_null());

        // Then: 4 threads concurrently enqueue and drain across repeated iterations; each
        // iteration must end on the greatest sequence's membership once all threads finish.
        let iterations = if cfg!(miri) { 4 } else { 64 };
        for iter in 0..iterations {
            let base = (iter as u64 + 1) * 10;
            let winner_cpu = iter % 4;
            let gate = Rendezvous::new(4);
            thread::scope(|scope| {
                for idx in 0..4usize {
                    let mapper = &mapper;
                    let gate = &gate;
                    let seq_offset = if idx == winner_cpu {
                        4
                    } else if idx < winner_cpu {
                        (idx + 1) as u64
                    } else {
                        idx as u64
                    };
                    scope.spawn(move || {
                        gate.arrive(deadline, "concurrent enqueue and drain start");
                        mapper.enqueue_and_drain(base + seq_offset, bits(&[idx]));
                    });
                }
            });
            assert_eq!(
                mapper.effective_cpus(),
                bits(&[winner_cpu]),
                "iteration {iter} must end on the greatest sequence"
            );
            assert!(mapper.pending.load(Ordering::SeqCst).is_null());
        }
    }

    #[test]
    fn stale_sequence_arriving_after_newer_publication_is_ignored() {
        let mapper = TopologyMapper::with_topology(two_socket(), &bits(&[0, 3, 7]));
        mapper.enqueue_and_drain(10, bits(&[0, 3]));
        assert_eq!(mapper.effective_cpus(), bits(&[0, 3]));
        assert_eq!(mapper.global_version(), 1);

        mapper.enqueue_and_drain(5, bits(&[7]));
        assert_eq!(mapper.effective_cpus(), bits(&[0, 3]));
        assert_eq!(mapper.global_version(), 1);
    }

    #[test]
    fn global_version_is_consistent_with_effective_topology_under_concurrent_updates() {
        let deadline = Instant::now() + Duration::from_secs(30);
        let mapper = TopologyMapper::with_topology(four_cpu_two_socket(), &bits(&[0, 1, 2, 3]));
        let updates = if cfg!(miri) { 8usize } else { 128usize };
        let start = Rendezvous::new(4);
        let stop = AtomicBool::new(false);

        thread::scope(|scope| {
            // Two writer threads publishing distinct memberships.
            for writer_id in 0..2usize {
                let mapper = &mapper;
                let start = &start;
                let stop = &stop;
                scope.spawn(move || {
                    let _stop_guard = StopOnDrop(stop);
                    start.arrive(deadline, "version consistency start");
                    for idx in 0..updates {
                        if stop.load(Ordering::Acquire) {
                            return;
                        }
                        let cpu = (idx + writer_id * 2) % 4;
                        mapper.update(&bits(&[cpu]));
                    }
                });
            }
            // Two reader threads verifying global_version() is monotone and never ahead of
            // effective_topology().
            for reader_id in 0..2usize {
                let mapper = &mapper;
                let start = &start;
                let stop = &stop;
                scope.spawn(move || {
                    let _stop_guard = StopOnDrop(stop);
                    start.arrive(deadline, "version consistency start");
                    let mut last_seen = 0u64;
                    let mut checks = 0usize;
                    while !stop.load(Ordering::Acquire) || checks < 4 {
                        assert!(
                            Instant::now() < deadline,
                            "reader {reader_id} timed out checking version consistency"
                        );
                        let observed = mapper.global_version();
                        assert!(
                            observed >= last_seen,
                            "reader {reader_id} observed version regression: {observed} < {last_seen}"
                        );
                        let snap = mapper.effective_topology();
                        assert!(
                            snap.global_version >= observed,
                            "reader {reader_id}: effective_topology version {} < observed global_version {observed}",
                            snap.global_version
                        );
                        last_seen = snap.global_version;
                        checks += 1;
                        thread::yield_now();
                    }
                });
            }
        });

        let final_version = mapper.global_version();
        assert_eq!(mapper.effective_topology().global_version, final_version);
        assert!(final_version > 0);
    }

    #[test]
    fn effective_topology_advances_global_version_when_draining_latest_pending() {
        let mapper = TopologyMapper::with_topology(two_socket(), &bits(&[0, 3, 7]));
        assert_eq!(mapper.global_version(), 0);

        // Reproduce the window in `apply()` after swapping a newer snapshot into `latest_pending`
        // and before `apply()` advances `global_version`.
        let pending_v1 = Arc::new(EffectiveSystemTopology {
            effective_sockets: bits(&[0]),
            effective_cores: bits(&[0]),
            effective_cpus: bits(&[0]),
            socket_topologies: vec![None; 2],
            global_version: 1,
        });
        let old = mapper
            .latest_pending
            .swap(Box::into_raw(Box::new(pending_v1)), Ordering::AcqRel);
        assert!(old.is_null());

        let snap = mapper.effective_topology();
        assert_eq!(snap.global_version, 1);
        assert_eq!(mapper.global_version(), snap.global_version);

        // A stale snapshot drained after `global_version` has already moved ahead must not regress
        // the counter.
        mapper.global_version.fetch_max(5, Ordering::Release);
        let stale_v2 = Arc::new(EffectiveSystemTopology {
            effective_sockets: bits(&[0]),
            effective_cores: bits(&[0]),
            effective_cpus: bits(&[0]),
            socket_topologies: vec![None; 2],
            global_version: 2,
        });
        let old = mapper
            .latest_pending
            .swap(Box::into_raw(Box::new(stale_v2)), Ordering::AcqRel);
        assert!(old.is_null());

        let drained = mapper.effective_topology();
        assert_eq!(drained.global_version, 2);
        assert_eq!(mapper.global_version(), 5);
    }

    #[test]
    fn drop_frees_undrained_pending_and_latest_pending_without_leaking() {
        let mapper = TopologyMapper::with_topology(two_socket(), &bits(&[0, 3, 7]));

        // Publish v1 without calling `effective_topology()`: `latest_pending` holds a clone.
        mapper.update(&bits(&[0, 3]));
        let weak_v1 = Arc::downgrade(&mapper.drain.try_claim().unwrap().current);
        assert_eq!(
            weak_v1.strong_count(),
            2,
            "DrainState::current + latest_pending"
        );

        // Publish v2 without draining v1: v1's superseded box in `latest_pending` must be dropped.
        mapper.update(&bits(&[0, 3, 7]));
        assert_eq!(
            weak_v1.strong_count(),
            0,
            "superseded latest_pending box must be freed"
        );
        let weak_v2 = Arc::downgrade(&mapper.drain.try_claim().unwrap().current);
        assert_eq!(
            weak_v2.strong_count(),
            2,
            "DrainState::current + latest_pending"
        );
        assert!(!mapper.latest_pending.load(Ordering::Acquire).is_null());

        // Also leave an undrained `pending` update in place before Drop.
        mapper.enqueue_max(Box::new(PendingUpdate {
            seq: 100,
            effective_cpus: bits(&[0]),
        }));
        mapper.enqueue_max(Box::new(PendingUpdate {
            seq: 99,
            effective_cpus: bits(&[3]),
        }));
        mapper.enqueue_max(Box::new(PendingUpdate {
            seq: 101,
            effective_cpus: bits(&[7]),
        }));
        assert!(!mapper.pending.load(Ordering::SeqCst).is_null());

        drop(mapper);
        assert_eq!(
            weak_v2.strong_count(),
            0,
            "Drop must free undrained latest_pending box"
        );
    }

    #[test]
    fn update_and_global_version_take_no_lock_inside_a_hot_scope() {
        let mapper = TopologyMapper::with_topology(two_socket(), &bits(&[0, 3, 7]));
        let util = HardwareUtilization::new(HardwareUtilizationParts {
            timestamp_ns: 1,
            global_effective_cpus: bits(&[0, 3, 7]),
            ..Default::default()
        });
        {
            let _hot = HotScope::enter();
            mapper.update(&bits(&[0, 3]));
            assert_eq!(mapper.global_version(), 1);
            mapper.update_from(&util);
            assert_eq!(mapper.global_version(), 2);
        }
        assert_eq!(mapper.effective_cpus(), bits(&[0, 3, 7]));
        assert_eq!(mapper.effective_topology().global_version, 2);
        assert!(mapper.effective_socket_topology(0).is_some());
    }

    #[test]
    fn mapper_is_send_and_sync() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<TopologyMapper>();
    }
}
