//! [`PlacementPicker`]: a placement policy that sends each frame to a core of one of two CPU sets.
//!
//! A [`ControlPlaneLattice`](super::ControlPlaneLattice) calls its placement policy first on every frame it routes
//! (see [`set_placement_policy`](super::ControlPlaneLattice::set_placement_policy)). The picker is a policy for the
//! common case: a predicate on the frame chooses set A or set B, the chosen set is intersected with the CPUs the
//! lattice routes with, the frame's routing hash picks the nth CPU of that intersection
//! (`unsigned_multiply_high(routing_hash, count)`, as the vertices pick a downstream), and the frame's origin becomes
//! that CPU with a cache-local routing policy, which the routing that follows honours.
//!
//! The picker runs on the frame path from many threads at once: the predicate is `Fn + Send + Sync`, and must be
//! re-entrant, take no lock, not allocate and not block. The picker itself reads only its own immutable sets. It
//! allocates nothing and locks nothing.
//!
//! A frame that cannot be placed (the chosen set has no CPU in common with the lattice's) keeps the origin it had (the
//! owner's, if it was placed before), and the picker returns `false` for it; it returns `true` for a frame whose
//! origin it set.
//!
//! The policy covers pushed and pulled frames alike (see
//! [`set_placement_policy`](super::ControlPlaneLattice::set_placement_policy)); producers need not call the picker.

use crate::flow_control::RoutingPolicy;
use crate::frames::{FrameBox, FrameHeader, PlacementMark};
use crate::utils::math::unsigned_multiply_high;
use euhedral_hardware_utils::topology::Topology;
use euhedral_hardware_utils::util::CpuSet;

/// Chooses a core of set A or set B for each frame.
pub struct PlacementPicker<P> {
    predicate: P,
    a: CpuSet,
    b: CpuSet,
    topology: Topology,
}

impl<P: Fn(&FrameBox) -> bool + Send + Sync + 'static> PlacementPicker<P> {
    /// A picker over `topology`'s CPUs: frames for which `predicate` holds go to a CPU of `a`, the others to one of
    /// `b`.
    ///
    /// The predicate sees the frame as its owner left it. On a first placement that is the frame as made; on a later
    /// one (a key frame pushed again, header kept) the picker has first put back the routing policy and origin the
    /// owner had set, so its own earlier mark (`CacheLocal` and the chosen CPU) is not seen. Each field is
    /// restored only if the owner has not written it since (any call of `set_routing_policy` or `set_origin`, with
    /// whatever value, makes it the owner's); the predicate then sees that write. A frame the picker cannot place
    /// keeps the owner's fields. An owner origin that is not one of `topology`'s CPUs cannot be given back, so a
    /// later placement sees the picker's origin in its place. The owner's origin is kept as a CPU index and rebuilt
    /// from the restoring picker's topology, so pickers that place the same frame must share one `Topology`. A
    /// custom placement policy that writes the policy or origin through the public setters writes them as the owner.
    pub fn new(topology: Topology, predicate: P, a: CpuSet, b: CpuSet) -> Self {
        Self {
            predicate,
            a,
            b,
            topology,
        }
    }

    /// Picks a CPU for `frame` among `lattice_cpus`, the CPUs the lattice routes with, and sets the frame's origin to
    /// it. Returns whether it did: `false` when the frame cannot be placed and keeps the origin it had (the owner's, if it was placed
    /// before).
    pub fn pick(&self, frame: &mut FrameBox, lattice_cpus: &CpuSet) -> bool {
        self.restore_owner_fields(frame.header_mut());
        let chosen = if (self.predicate)(frame) {
            &self.a
        } else {
            &self.b
        };
        let count = chosen.intersection_len(lattice_cpus);
        if count == 0 {
            return false;
        }
        let nth = unsigned_multiply_high(frame.header().routing_hash(), count as u64) as usize;
        let Some(cpu) = chosen.nth_of_intersection(lattice_cpus, nth) else {
            return false;
        };
        let Some(info) = self.topology.cpu_info(cpu) else {
            return false;
        };
        let header = frame.header_mut();
        // The owner's origin is kept as a CPU index the topology can give back; one it cannot is not restored.
        let owner_cpu = match header.origin() {
            None => Some(PlacementMark::NO_CPU),
            Some(origin) => u16::try_from(origin.cpu).ok().filter(|&cpu| {
                cpu != PlacementMark::NO_CPU
                    && self.topology.cpu_info(cpu as usize) == Some(&origin)
            }),
        };
        header.place(
            PlacementMark {
                owner_policy: header.routing_policy(),
                owner_cpu: owner_cpu.unwrap_or(PlacementMark::NO_CPU),
                policy_marked: true,
                origin_marked: owner_cpu.is_some(),
            },
            *info,
            RoutingPolicy::CacheLocal,
        );
        true
    }

    /// Gives a frame this picker placed before the policy and the origin its owner had, for each the owner has not set
    /// since: a frame pushed again is judged on what its owner left, not on the earlier mark.
    fn restore_owner_fields(&self, header: &mut FrameHeader) {
        header.unplace(|cpu| {
            (cpu != PlacementMark::NO_CPU)
                .then(|| self.topology.cpu_info(cpu as usize).copied())
                .flatten()
        });
    }

    /// The picker as a placement policy for
    /// [`set_placement_policy`](super::ControlPlaneLattice::set_placement_policy).
    pub fn into_policy(self) -> impl Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync + 'static {
        move |frame, cpus| self.pick(frame, cpus)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/control_plane/placement/tests.rs"]
mod tests;
