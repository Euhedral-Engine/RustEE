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
#[path = "../../tests/unit/topology/mapper.rs"]
mod tests;
