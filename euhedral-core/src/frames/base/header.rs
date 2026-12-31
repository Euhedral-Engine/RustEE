use super::{header_flags, header_values};
use crate::flow_control::RoutingPolicy;
use euhedral_hardware_utils::topology::CpuInfo;
use euhedral_hashing::hasher_api;
use header_flags::POLICY_MASK;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

#[inline]
const fn routing_policy_from_bits(bits: u8) -> RoutingPolicy {
    match bits & POLICY_MASK {
        1 => RoutingPolicy::SocketLocal,
        2 => RoutingPolicy::CacheLocal,
        _ => RoutingPolicy::Anywhere,
    }
}

/// Compact representation of `Option<CpuInfo>` for inline storage in [`FrameHeader`].
///
/// `cpu == PlacementMark::NO_CPU` (`u16::MAX`) represents `None`. Supports up to 65,535 CPUs,
/// 65,536 cores, and 256 sockets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CompactOrigin {
    cpu: u16,
    core: u16,
    socket: u8,
}

impl CompactOrigin {
    pub(crate) const NONE: Self = Self {
        cpu: PlacementMark::NO_CPU,
        core: 0,
        socket: 0,
    };

    #[inline]
    pub(crate) fn from_option(origin: Option<CpuInfo>) -> Self {
        match origin {
            None => Self::NONE,
            Some(info) => {
                debug_assert!(
                    info.cpu < PlacementMark::NO_CPU as usize,
                    "origin cpu {} exceeds CompactOrigin capacity",
                    info.cpu
                );
                debug_assert!(
                    info.core <= u16::MAX as usize,
                    "origin core {} exceeds CompactOrigin capacity",
                    info.core
                );
                debug_assert!(
                    info.socket <= u8::MAX as usize,
                    "origin socket {} exceeds CompactOrigin capacity",
                    info.socket
                );
                let (cpu, core, socket) =
                    header_values::encode_origin(info.cpu, info.core, info.socket);
                Self { cpu, core, socket }
            }
        }
    }

    #[inline]
    pub(crate) const fn to_option(self) -> Option<CpuInfo> {
        match header_values::decode_origin(self.cpu, self.core, self.socket) {
            None => None,
            Some((cpu, core, socket)) => Some(CpuInfo { cpu, core, socket }),
        }
    }
}

/// The state every frame carries: identity and routing hashes, origin, routing policy and kill
/// switch.
///
/// Packed to 32 bytes so `FrameHead` (header plus vtable pointer) is 40 bytes, leaving 24 bytes
/// of the first 64-byte cache line for the frame body.
#[derive(Debug)]
pub struct FrameHeader {
    id_hash: u64,
    routing_hash: u64,
    kill_switch: Option<Arc<AtomicBool>>,
    origin_cpu: u16,
    origin_core: u16,
    owner_cpu: u16,
    origin_socket: u8,
    /// Bits `0..2`: `routing_policy`, `2..4`: `owner_policy`, bit `4`: `policy_marked`,
    /// bit `5`: `origin_marked`, bit `6`: the kill switch was lent.
    flags: u8,
}

/// What a placement policy overwrote, and which fields it wrote last. The owner's public setters clear the flag of
/// the field they write, so a later placement restores only fields still carrying the policy's own mark.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PlacementMark {
    /// The routing policy the owner had, valid while `policy_marked`.
    pub(crate) owner_policy: RoutingPolicy,
    /// The CPU of the origin the owner had (`NO_CPU` for none), valid while `origin_marked`.
    pub(crate) owner_cpu: u16,
    pub(crate) policy_marked: bool,
    pub(crate) origin_marked: bool,
}

impl PlacementMark {
    /// The `owner_cpu` of a frame with no origin.
    pub(crate) const NO_CPU: u16 = header_values::NO_CPU;
}

impl FrameHeader {
    /// An ordered header without a kill switch: the frame is always alive.
    pub const fn new(id_hash: u64) -> Self {
        Self {
            id_hash,
            routing_hash: id_hash,
            kill_switch: None,
            origin_cpu: PlacementMark::NO_CPU,
            origin_core: 0,
            owner_cpu: PlacementMark::NO_CPU,
            origin_socket: 0,
            flags: 0,
        }
    }

    /// An ordered header whose frame dies once `kill_switch` is set.
    pub fn with_kill_switch(id_hash: u64, kill_switch: Option<Arc<AtomicBool>>) -> Self {
        Self {
            kill_switch,
            ..Self::new(id_hash)
        }
    }

    #[inline]
    pub fn id_hash(&self) -> u64 {
        self.id_hash
    }

    #[inline]
    pub fn routing_hash(&self) -> u64 {
        self.routing_hash
    }

    /// Whether the frame routes by its id hash, keeping order with frames of the same id.
    #[inline]
    pub fn is_ordered(&self) -> bool {
        self.id_hash == self.routing_hash
    }

    /// Sets the routing hash to the id hash mixed with `seed`, making the frame unordered for every
    /// seed.
    #[inline]
    pub fn randomize_hash(&mut self, seed: u64) {
        header_values::randomize_routing(
            &self.id_hash,
            &mut self.routing_hash,
            hasher_api::mix_with_zero_check(seed),
        );
    }

    /// Sets the routing hash directly. Setting it equal to [`id_hash`](Self::id_hash) makes the
    /// frame ordered; any other value makes it unordered.
    #[inline]
    pub fn set_routing_hash(&mut self, routing_hash: u64) {
        self.routing_hash = routing_hash;
    }

    /// Restores the routing hash to the id hash, making the frame ordered.
    #[inline]
    pub fn reset_hash(&mut self) {
        self.routing_hash = self.id_hash;
    }

    /// The CPU the frame was made on, if known.
    #[inline]
    pub fn origin(&self) -> Option<CpuInfo> {
        CompactOrigin {
            cpu: self.origin_cpu,
            core: self.origin_core,
            socket: self.origin_socket,
        }
        .to_option()
    }

    /// Sets the origin as the owner's: a placement policy no longer treats it as its own mark.
    #[inline]
    pub fn set_origin(&mut self, origin: Option<CpuInfo>) {
        let compact = CompactOrigin::from_option(origin);
        self.origin_cpu = compact.cpu;
        self.origin_core = compact.core;
        self.origin_socket = compact.socket;
        self.flags = header_flags::write_origin(self.flags);
    }

    #[inline]
    pub fn routing_policy(&self) -> RoutingPolicy {
        routing_policy_from_bits(self.flags)
    }

    /// Sets the routing policy as the owner's: a placement policy no longer treats it as its own mark.
    #[inline]
    pub fn set_routing_policy(&mut self, routing_policy: RoutingPolicy) {
        self.flags = header_flags::write_policy(self.flags, routing_policy.level());
    }

    /// Writes the fields a placement policy chose, keeping `mark` (what it overwrote) for the next placement.
    #[inline]
    pub(crate) fn place(&mut self, mark: PlacementMark, origin: CpuInfo, policy: RoutingPolicy) {
        let compact = CompactOrigin::from_option(Some(origin));
        self.origin_cpu = compact.cpu;
        self.origin_core = compact.core;
        self.origin_socket = compact.socket;
        self.owner_cpu = mark.owner_cpu;
        self.flags = header_flags::place(
            self.flags,
            policy.level(),
            mark.owner_policy.level(),
            mark.policy_marked,
            mark.origin_marked,
        );
    }

    /// Puts back the fields a placement policy marked, given the origin to restore.
    #[inline]
    pub(crate) fn unplace(&mut self, origin: impl FnOnce(u16) -> Option<CpuInfo>) {
        if let Some(owner_cpu) =
            header_flags::restore_placement(&mut self.flags, &mut self.owner_cpu)
        {
            let compact = CompactOrigin::from_option(origin(owner_cpu));
            self.origin_cpu = compact.cpu;
            self.origin_core = compact.core;
            self.origin_socket = compact.socket;
        }
    }

    #[inline]
    pub fn kill_switch(&self) -> Option<&Arc<AtomicBool>> {
        self.kill_switch.as_ref()
    }

    /// Lends `kill_switch` to a frame that has none or holds another lender's switch; a frame's own kill switch is
    /// kept. Returns whether it was lent. [`return_kill_switch`](Self::return_kill_switch) takes a lent switch back.
    #[inline]
    pub fn lend_kill_switch(&mut self, kill_switch: Arc<AtomicBool>) -> bool {
        header_flags::lend_switch(&mut self.flags, &mut self.kill_switch, kill_switch)
    }

    /// Drops the kill switch if it was lent, so a frame reused for new work does not carry the old lender's switch.
    #[inline]
    pub fn return_kill_switch(&mut self) {
        header_flags::return_switch(&mut self.flags, &mut self.kill_switch);
    }

    /// False once the kill switch is set. A frame without one is always alive.
    #[inline]
    pub fn is_alive(&self) -> bool {
        header_values::sample_liveness(self.kill_switch.as_deref())
    }

    /// Sets the kill switch, stopping this frame and every frame sharing the switch. Does nothing
    /// without one. A frame holding a lent switch is stopped alone: the lender's switch is left as it is.
    #[inline]
    pub fn kill(&mut self) {
        if header_flags::is_lent(self.flags) {
            header_flags::detach_switch(
                &mut self.flags,
                &mut self.kill_switch,
                Arc::new(header_values::new_stopped_switch()),
            );
        } else {
            header_values::stop_shared(self.kill_switch.as_deref());
        }
    }
}

/// The routing hash [`FrameHeader::randomize_hash`] gives a frame with `id_hash` and `seed`.
pub(super) fn randomized_hash(id_hash: u64, seed: u64) -> u64 {
    header_values::route_with_mix(id_hash, hasher_api::mix_with_zero_check(seed))
}
