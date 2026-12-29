//! Client coordinator (`ClientCoordinator<P>`), shutdown/cancel source (`ClientStopSource`), and
//! public [`EuhedralHttpClient<P>`] handle.
//!
//! `ClientCoordinator<P>` owns the connection pool, DNS dispatch, pending call retry/backoff
//! state, active call routing table, and post-close backpressured deliveries, while each live
//! TCP/TLS connection runs independently in its own [`ClientConnSource<P>`] and each UDP family
//! runs in its own [`ClientQuicSource<P>`] directly on `ControlPlaneLattice`.

use euhedral_data_structures::sync::Callback;
use std::collections::BTreeMap;
use std::fmt;
use std::io;
use std::mem::{replace, take};
use std::net::SocketAddr;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Single};
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::AsyncIo;

use crate::conn_info::ConnInfoLink;
use crate::dns::{AsyncDnsResolver, DnsCancelHandle, DnsError, DnsResolver, codec};
use crate::error::{RefuseReason, Refused};
use crate::frame::{
    CancelHandle, ClientStreamHandle, CommunicationMethod, OutboundCmd, PendingByteBudget,
    ShardWake, StreamToken,
};
use crate::message::{RequestHead, Scheme};
use crate::piece::PieceChain;
use crate::station::{Drive, Post, ReadyQueue, Station, WeakReadySink};
use crate::stream_state::StreamState;
use crate::timeouts::{Timeouts, Timer};

use super::conn::{ClientConnSource, ConnEvent};
use super::delivery::{
    CallRestartAction, CallState, H1ReleaseKind, ResponseDelivery, direct_delivery,
    normalize_call_request, raw_source_delivery, source_handler_delivery,
};
#[cfg(feature = "http3")]
use super::h3::{ClientQuicSource, QuicEvent, UdpFamily};
use super::pool::{
    AlpnPreference, ConnectPermit, ConnectionPool, DirtyH1Reason, H1AcquireOutcome, H1ActiveConn,
    PoolKey, WaiterId,
};
#[cfg(any(feature = "http2", feature = "http3"))]
use super::pool::{MuxAcquireOutcome, MuxConnId, MuxProtocol, MuxStreamLease};
use super::retry::{
    NoRetryPolicy, RetryAction, RetryCallStage, RetryContext, RetryPolicy, RetryTrigger,
    TransportFailure, evaluate_retry, is_idempotent_method,
};
use super::{
    CallOptions, CallStage, ClientConfig, ClientConfigError, ClientCounters, ClientResponseEvent,
    ClientResponseHandler, ClientResponseSource, NetError,
};

// ============================================================================
// ClientStopSource (Cancel Waiters + Stop Barrier)
// ============================================================================

/// Lattice source serving [`CancelHandle::on_cancel`] waiters (always open while the client runs)
/// and [`EuhedralHttpClient::stop`] waiters (released once every client component has reaped all
/// `AsyncIo` ops and drained its ready queue).
///
/// External cancel handles hold a [`WeakReadySink`] into `cancel_waiters` to prevent reference
/// cycles on immediate completion.
pub(crate) struct ClientStopSource {
    pending_components: AtomicUsize,
    stop_started: AtomicBool,
    done: AtomicBool,
    handle_dropped: AtomicBool,
    closing: AtomicBool,
    downstream: DownstreamSlot,
    cancel_waiters: Arc<ReadyQueue>,
    stop_waiters: ReadyQueue,
}

impl ClientStopSource {
    pub(crate) fn new() -> Arc<Self> {
        Arc::new(Self {
            // 1 for `ClientCoordinator` + 1 stop-initiation sentinel released when stop starts.
            pending_components: AtomicUsize::new(2),
            stop_started: AtomicBool::new(false),
            done: AtomicBool::new(false),
            handle_dropped: AtomicBool::new(false),
            closing: AtomicBool::new(false),
            downstream: DownstreamSlot::new(),
            cancel_waiters: Arc::new(ReadyQueue::with_pool(16, 2)),
            stop_waiters: ReadyQueue::with_pool(8, 2),
        })
    }

    pub(crate) fn cancel_sink(&self) -> Arc<dyn FrameSink> {
        Arc::new(WeakReadySink::new(&self.cancel_waiters))
    }

    #[inline]
    pub(crate) fn add_component(&self) {
        self.pending_components.fetch_add(1, Ordering::AcqRel);
    }

    #[inline]
    pub(crate) fn is_stopped(&self) -> bool {
        self.stop_started.load(Ordering::Acquire)
    }

    #[inline]
    pub(crate) fn begin_stop(&self) -> bool {
        !self.stop_started.swap(true, Ordering::AcqRel)
    }

    pub(crate) fn register_stop_waiter(&self, stopped: FrameBox) {
        let _ = self.stop_waiters.offer(stopped);
    }

    pub(crate) fn component_done(&self) {
        let prev = self.pending_components.fetch_sub(1, Ordering::AcqRel);
        if prev == 1 {
            // Dekker pair with `mark_handle_dropped`.
            self.done.store(true, Ordering::SeqCst);
            if self.handle_dropped.load(Ordering::SeqCst) {
                self.begin_closing();
            }
        }
    }

    pub(crate) fn mark_handle_dropped(&self) {
        self.handle_dropped.store(true, Ordering::SeqCst);
        if self.done.load(Ordering::SeqCst) {
            self.begin_closing();
        }
    }

    fn begin_closing(&self) {
        if !self.closing.swap(true, Ordering::SeqCst) {
            self.cancel_waiters.mark_finishing();
            self.stop_waiters.mark_finishing();
        }
        let _ = self.try_complete();
    }

    fn try_complete(&self) -> bool {
        if self.downstream.is_complete() {
            return false;
        }
        if self.cancel_waiters.try_close_if_empty() && self.stop_waiters.try_close_if_empty() {
            self.downstream.complete_and_fire()
        } else {
            false
        }
    }
}

impl LatticeSource for ClientStopSource {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.downstream.is_complete() {
            return 0;
        }
        let mut pulled = self.cancel_waiters.pull_items(consumer, stop, demand);
        let rem = demand.saturating_sub(pulled);
        if rem > 0 && self.done.load(Ordering::Acquire) {
            pulled += self.stop_waiters.pull_items(consumer, stop, rem);
        }
        if self.closing.load(Ordering::SeqCst) {
            let _ = self.try_complete();
        }
        pulled
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let Some(receiver) = self.downstream.fast_receiver() else {
            return;
        };
        let pushed = self
            .cancel_waiters
            .drain_items(&self.downstream, &receiver, demand);
        let rem = demand.saturating_sub(pushed);
        if rem > 0 && self.done.load(Ordering::Acquire) && !self.downstream.is_complete() {
            let _ = self
                .stop_waiters
                .drain_items(&self.downstream, &receiver, rem);
        }
        if self.closing.load(Ordering::SeqCst) {
            let _ = self.try_complete();
        }
    }

    fn complete(&self) {
        self.cancel_waiters.close_now();
        self.stop_waiters.close_now();
        self.downstream.complete_and_fire();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

// ============================================================================
// Coordinator Events & Routing State
// ============================================================================

/// Identifies a pooled transport connection managed by [`ClientCoordinator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PoolConnRef {
    Tcp(u64),
    #[cfg(feature = "http3")]
    Quic {
        family: UdpFamily,
        quic_conn_id: u64,
    },
}

pub(super) fn activation_refused_error() -> NetError {
    NetError::Connect(io::Error::other("connection pool refused activation"))
}

pub(crate) struct NewCallRequest {
    call_id: u64,
    method: CommunicationMethod,
    request: RequestHead,
    body: PieceChain,
    options: CallOptions,
    cancel_handle: CancelHandle,
    outbound_rx: Option<Consumer<OutboundCmd, Single>>,
    byte_budget: Option<Arc<PendingByteBudget>>,
    conn_info: Option<Arc<ConnInfoLink>>,
    delivery: Box<dyn ResponseDelivery>,
}

pub(crate) enum CoordEvent {
    StartCall(Box<NewCallRequest>),
    CallWake(u64),
    DnsDone {
        call_id: u64,
        attempt: u32,
        result: Result<Vec<SocketAddr>, DnsError>,
    },
    CallDeadlineFired(u64),
    RetryBackoffFired {
        call_id: u64,
        attempt: u32,
    },
    TcpConnActivated {
        conn_id: u64,
        #[cfg(feature = "http2")]
        is_h2: bool,
        call_id: u64,
        #[cfg(feature = "http2")]
        stream_opened: bool,
    },
    TcpConnectFailed {
        conn_id: u64,
        call: Option<Box<CallState>>,
        stage: CallStage,
        failure: Option<TransportFailure>,
        net_err: NetError,
    },
    H1IdleStale {
        conn_id: u64,
    },
    H1StaleBounce {
        conn_id: u64,
        call: Box<CallState>,
    },
    H1CallDone {
        conn_id: u64,
        call_id: u64,
        release: H1ReleaseKind,
        draining_delivery: Option<Box<dyn ResponseDelivery>>,
    },
    H1CallRestart {
        conn_id: u64,
        call: Box<CallState>,
        release: H1ReleaseKind,
        action: CallRestartAction,
    },
    #[cfg(feature = "http2")]
    H2PreWireBounce {
        conn_id: u64,
        call: Box<CallState>,
        retire: bool,
    },
    #[cfg(feature = "http2")]
    H2PeerMaxStreams {
        conn_id: u64,
        peer_max: u32,
    },
    #[cfg(feature = "http2")]
    H2ConnRetire {
        conn_id: u64,
    },
    #[cfg(feature = "http2")]
    H2CallDone {
        conn_id: u64,
        call_id: u64,
        draining_delivery: Option<Box<dyn ResponseDelivery>>,
    },
    #[cfg(feature = "http2")]
    H2CallRestart {
        conn_id: u64,
        call: Box<CallState>,
        action: CallRestartAction,
    },
    TcpConnExited {
        conn_id: u64,
    },
    #[cfg(feature = "http3")]
    QuicConnectPrepared {
        family: UdpFamily,
        call_id: u64,
        result: Result<(), NetError>,
    },
    #[cfg(feature = "http3")]
    QuicConnActivated {
        family: UdpFamily,
        quic_conn_id: u64,
        call_id: u64,
        stream_opened: bool,
    },
    #[cfg(feature = "http3")]
    QuicConnectFailed {
        family: UdpFamily,
        call_id: u64,
        call: Option<Box<CallState>>,
        failure: Option<TransportFailure>,
        net_err: NetError,
    },
    #[cfg(feature = "http3")]
    QuicPreWireBounce {
        family: UdpFamily,
        quic_conn_id: u64,
        call: Box<CallState>,
        retire: bool,
    },
    #[cfg(feature = "http3")]
    QuicPeerMaxStreams {
        family: UdpFamily,
        quic_conn_id: u64,
        peer_max: u32,
    },
    #[cfg(feature = "http3")]
    QuicConnRetire {
        family: UdpFamily,
        quic_conn_id: u64,
    },
    #[cfg(feature = "http3")]
    QuicCallDone {
        family: UdpFamily,
        quic_conn_id: u64,
        call_id: u64,
        draining_delivery: Option<Box<dyn ResponseDelivery>>,
    },
    #[cfg(feature = "http3")]
    QuicCallRestart {
        family: UdpFamily,
        quic_conn_id: u64,
        call: Box<CallState>,
        action: CallRestartAction,
    },
    #[cfg(feature = "http3")]
    QuicEndpointExited {
        family: UdpFamily,
    },
    #[cfg(feature = "http3")]
    QuicFinishAck(Vec<u64>),
    SourceFinishAck,
    IntakeDrained,
    AttachDrainingDelivery {
        call_id: u64,
        delivery: Box<dyn ResponseDelivery>,
    },
    Stop,
    OwnedDnsStopped,
}

struct CallWake<P: RetryPolicy> {
    coordinator: Weak<ClientCoordinator<P>>,
    call_id: u64,
}

impl<P: RetryPolicy> fmt::Debug for CallWake<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CallWake")
            .field("call_id", &self.call_id)
            .finish()
    }
}

impl<P: RetryPolicy> ShardWake for CallWake<P> {
    #[inline]
    fn wake(&self) {
        if let Some(coord) = self.coordinator.upgrade() {
            coord.post(CoordEvent::CallWake(self.call_id));
        }
    }
}

struct DnsStoppedFrame<P: RetryPolicy> {
    coordinator: Weak<ClientCoordinator<P>>,
}

impl<P: RetryPolicy> DnsStoppedFrame<P> {
    fn into_box(coordinator: &Arc<ClientCoordinator<P>>) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(0x434C_4944_4E53_5354),
            Self {
                coordinator: Arc::downgrade(coordinator),
            },
        )
    }
}

impl<P: RetryPolicy> Frame for DnsStoppedFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(coord) = self.coordinator.upgrade() {
            coord.post(CoordEvent::OwnedDnsStopped);
        }
        Ok(())
    }
}

struct LiveTcpConn<P: RetryPolicy> {
    source: Arc<ClientConnSource<P>>,
    pool_key: PoolKey,
    idle_stale: Arc<AtomicBool>,
    connect_permit: Option<ConnectPermit>,
    h1_active: Option<H1ActiveConn<PoolConnRef>>,
    #[cfg(feature = "http2")]
    mux_id: Option<MuxConnId>,
    #[cfg(feature = "http2")]
    h2_leases: BTreeMap<u64, MuxStreamLease>,
}

#[cfg(feature = "http3")]
struct LiveQuicConn {
    pool_key: PoolKey,
    mux_id: Option<MuxConnId>,
    leases: BTreeMap<u64, MuxStreamLease>,
}

enum ActiveRoute {
    Tcp {
        conn_id: u64,
        addrs: Vec<SocketAddr>,
    },
    #[cfg(feature = "http3")]
    Quic {
        family: UdpFamily,
        addrs: Vec<SocketAddr>,
    },
    ActivationRefused(PoolConnRef),
}

impl ActiveRoute {
    fn tracks(&self, conn: PoolConnRef) -> bool {
        match (self, conn) {
            (Self::Tcp { conn_id, .. }, PoolConnRef::Tcp(id)) => *conn_id == id,
            #[cfg(feature = "http3")]
            (Self::Quic { family, .. }, PoolConnRef::Quic { family: actual, .. }) => {
                *family == actual
            }
            _ => false,
        }
    }
}

enum PendingPhase {
    Init,
    ResolvingDns {
        attempt: u32,
        dns_cancel: DnsCancelHandle,
    },
    WaitingForPool {
        pool_key: PoolKey,
        waiter_id: WaiterId,
        addrs: Vec<SocketAddr>,
    },
    #[cfg(feature = "http3")]
    PreparingQuic {
        family: UdpFamily,
        pool_key: PoolKey,
        addrs: Vec<SocketAddr>,
    },
    WaitingRetry {
        attempt: u32,
        timer: Timer,
    },
}

enum PoolWakeOutcome {
    Consumed,
    Released,
    #[cfg(feature = "http3")]
    Deferred,
}

struct PendingCall {
    call: CallState,
    phase: PendingPhase,
}

struct CallTimers {
    deadline: Option<Timer>,
    delayed_retry: bool,
    slots: usize,
}

struct CoordinatorState<P: RetryPolicy> {
    config: Arc<ClientConfig<P>>,
    counters: Arc<ClientCounters>,
    lattice: Weak<ControlPlaneLattice>,
    io: Weak<AsyncIo>,
    clock: Clock,
    dns: Option<Arc<dyn DnsResolver>>,
    owned_dns: Option<AsyncDnsResolver>,
    owned_dns_stopping: bool,
    pool: ConnectionPool<PoolConnRef, u64>,
    next_conn_id: u64,
    live_tcp_conns: BTreeMap<u64, LiveTcpConn<P>>,
    #[cfg(feature = "http3")]
    h3_v4: Option<Arc<ClientQuicSource<P>>>,
    #[cfg(feature = "http3")]
    h3_v6: Option<Arc<ClientQuicSource<P>>>,
    #[cfg(feature = "http3")]
    quic_pending_permits: BTreeMap<u64, (UdpFamily, PoolKey, ConnectPermit)>,
    #[cfg(feature = "http3")]
    quic_conns: BTreeMap<(UdpFamily, u64), LiveQuicConn>,
    pending_calls: BTreeMap<u64, PendingCall>,
    call_timers: BTreeMap<u64, CallTimers>,
    reserved_timer_slots: usize,
    active_routes: BTreeMap<u64, ActiveRoute>,
    draining_deliveries: BTreeMap<u64, Box<dyn ResponseDelivery>>,
    pending_finish_acks: usize,
    waking_pool_waiters: bool,
    stopping: bool,
    exited: bool,
}

/// RAII guard tracking an in-flight call submission against `ClientCoordinator::intake`.
struct IntakeGuard<'a, P: RetryPolicy> {
    coordinator: &'a ClientCoordinator<P>,
}

impl<P: RetryPolicy> Drop for IntakeGuard<'_, P> {
    fn drop(&mut self) {
        self.coordinator.intake.leave(1);
        if self.coordinator.intake.is_closed() && self.coordinator.intake.count() == 0 {
            self.coordinator.post(CoordEvent::IntakeDrained);
        }
    }
}

/// Lean client control-plane coordinator (`Station` on `ControlPlaneLattice`).
pub(crate) struct ClientCoordinator<P: RetryPolicy> {
    stop_source: Arc<ClientStopSource>,
    stop_notified: AtomicBool,
    intake: ClosableCount,
    next_call_id: AtomicU64,
    counters: Arc<ClientCounters>,
    max_pending_send_bytes: usize,
    default_alpn: AlpnPreference,
    source_queue_capacity: NonZeroUsize,
    state: SourceCell<CoordinatorState<P>>,
    station: Station<Self>,
}

impl<P: RetryPolicy> ClientCoordinator<P> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        config: Arc<ClientConfig<P>>,
        counters: Arc<ClientCounters>,
        lattice: Weak<ControlPlaneLattice>,
        io: Weak<AsyncIo>,
        clock: Clock,
        dns: Option<Arc<dyn DnsResolver>>,
        owned_dns: Option<AsyncDnsResolver>,
        pool: ConnectionPool<PoolConnRef, u64>,
        stop_source: Arc<ClientStopSource>,
        timeouts: Timeouts<CoordEvent>,
    ) -> Arc<Self> {
        let max_pending_send_bytes = config.max_pending_send_bytes;
        let default_alpn = config.default_alpn;
        let source_queue_capacity =
            NonZeroUsize::new(config.source_queue_capacity).expect("validated > 0");
        Arc::new_cyclic(|me: &Weak<Self>| Self {
            stop_source,
            stop_notified: AtomicBool::new(false),
            intake: ClosableCount::new(),
            next_call_id: AtomicU64::new(1),
            counters: Arc::clone(&counters),
            max_pending_send_bytes,
            default_alpn,
            source_queue_capacity,
            state: SourceCell::new(CoordinatorState {
                config,
                counters,
                lattice,
                io,
                clock: clock.clone(),
                dns,
                owned_dns,
                owned_dns_stopping: false,
                pool,
                next_conn_id: 1,
                live_tcp_conns: BTreeMap::new(),
                #[cfg(feature = "http3")]
                h3_v4: None,
                #[cfg(feature = "http3")]
                h3_v6: None,
                #[cfg(feature = "http3")]
                quic_pending_permits: BTreeMap::new(),
                #[cfg(feature = "http3")]
                quic_conns: BTreeMap::new(),
                pending_calls: BTreeMap::new(),
                call_timers: BTreeMap::new(),
                reserved_timer_slots: 0,
                active_routes: BTreeMap::new(),
                draining_deliveries: BTreeMap::new(),
                pending_finish_acks: 0,
                waking_pool_waiters: false,
                stopping: false,
                exited: false,
            }),
            station: Station::with_timeouts(me.clone(), clock, timeouts),
        })
    }

    fn try_enter_intake(&self) -> Option<IntakeGuard<'_, P>> {
        if self.intake.is_closed() {
            return None;
        }
        let open = self.intake.enter();
        let guard = IntakeGuard { coordinator: self };
        if !open {
            drop(guard);
            return None;
        }
        Some(guard)
    }

    #[inline]
    fn close_intake(&self) {
        self.intake.close();
    }

    #[inline]
    pub(crate) fn post(&self, event: CoordEvent) {
        self.station.post(event);
    }

    #[inline]
    fn notify_stop_done(&self) {
        if !self.stop_notified.swap(true, Ordering::AcqRel) {
            self.stop_source.component_done();
        }
    }

    #[inline]
    fn attach_draining_delivery(
        state: &mut CoordinatorState<P>,
        call_id: u64,
        mut delivery: Box<dyn ResponseDelivery>,
    ) {
        let _ = delivery.flush_pending();
        if delivery.has_pending() {
            state.draining_deliveries.insert(call_id, delivery);
        }
    }

    #[inline]
    fn deliver_terminal(
        &self,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        mut delivery: Box<dyn ResponseDelivery>,
        event: ClientResponseEvent,
    ) {
        delivery.deliver(event, self.station.ready());
        if delivery.has_pending() {
            Self::attach_draining_delivery(state, call_id, delivery);
        }
    }

    #[inline]
    fn release_call_timers(&self, state: &mut CoordinatorState<P>, call_id: u64) {
        if let Some(timers) = state.call_timers.remove(&call_id) {
            if let Some(timer) = timers.deadline {
                self.station.cancel(timer);
            }
            state.reserved_timer_slots -= timers.slots;
        }
    }
}

impl<P: RetryPolicy> Drive for ClientCoordinator<P> {
    type Event = CoordEvent;

    #[inline]
    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: Self::Event) {
        let mut state = self.state.enter();
        match event {
            CoordEvent::StartCall(req) => self.on_start_call(&mut state, *req),
            CoordEvent::CallWake(call_id) => self.on_call_wake(&mut state, call_id),
            CoordEvent::DnsDone {
                call_id,
                attempt,
                result,
            } => self.on_dns_done(&mut state, call_id, attempt, result),
            CoordEvent::CallDeadlineFired(call_id) => self.on_call_deadline(&mut state, call_id),
            CoordEvent::RetryBackoffFired { call_id, attempt } => {
                self.on_retry_backoff_fired(&mut state, call_id, attempt);
            }
            CoordEvent::TcpConnActivated {
                conn_id,
                #[cfg(feature = "http2")]
                is_h2,
                call_id,
                #[cfg(feature = "http2")]
                stream_opened,
            } => self.on_tcp_conn_activated(
                &mut state,
                conn_id,
                #[cfg(feature = "http2")]
                is_h2,
                call_id,
                #[cfg(feature = "http2")]
                stream_opened,
            ),
            CoordEvent::TcpConnectFailed {
                conn_id,
                call,
                stage,
                failure,
                net_err,
            } => self.on_tcp_connect_failed(&mut state, conn_id, call, stage, failure, net_err),
            CoordEvent::H1IdleStale { conn_id } => self.on_h1_idle_stale(&mut state, conn_id),
            CoordEvent::H1StaleBounce { conn_id, call } => {
                self.on_h1_stale_bounce(&mut state, conn_id, *call);
            }
            CoordEvent::H1CallDone {
                conn_id,
                call_id,
                release,
                draining_delivery,
            } => self.on_h1_call_done(&mut state, conn_id, call_id, release, draining_delivery),
            CoordEvent::H1CallRestart {
                conn_id,
                call,
                release,
                action,
            } => self.on_h1_call_restart(&mut state, conn_id, *call, release, action),
            #[cfg(feature = "http2")]
            CoordEvent::H2PreWireBounce {
                conn_id,
                call,
                retire,
            } => {
                self.on_h2_pre_wire_bounce(&mut state, conn_id, *call, retire);
            }
            #[cfg(feature = "http2")]
            CoordEvent::H2PeerMaxStreams { conn_id, peer_max } => {
                self.on_h2_peer_max_streams(&mut state, conn_id, peer_max);
            }
            #[cfg(feature = "http2")]
            CoordEvent::H2ConnRetire { conn_id } => self.on_h2_conn_retire(&mut state, conn_id),
            #[cfg(feature = "http2")]
            CoordEvent::H2CallDone {
                conn_id,
                call_id,
                draining_delivery,
            } => self.on_h2_call_done(&mut state, conn_id, call_id, draining_delivery),
            #[cfg(feature = "http2")]
            CoordEvent::H2CallRestart {
                conn_id,
                call,
                action,
            } => self.on_h2_call_restart(&mut state, conn_id, *call, action),
            CoordEvent::TcpConnExited { conn_id } => self.on_tcp_conn_exited(&mut state, conn_id),
            #[cfg(feature = "http3")]
            CoordEvent::QuicConnectPrepared {
                family,
                call_id,
                result,
            } => {
                self.on_quic_connect_prepared(&mut state, family, call_id, result);
            }
            #[cfg(feature = "http3")]
            CoordEvent::QuicConnActivated {
                family,
                quic_conn_id,
                call_id,
                stream_opened,
            } => self.on_quic_conn_activated(
                &mut state,
                family,
                quic_conn_id,
                call_id,
                stream_opened,
            ),
            #[cfg(feature = "http3")]
            CoordEvent::QuicConnectFailed {
                family,
                call_id,
                call,
                failure,
                net_err,
            } => self.on_quic_connect_failed(&mut state, family, call_id, call, failure, net_err),
            #[cfg(feature = "http3")]
            CoordEvent::QuicPreWireBounce {
                family,
                quic_conn_id,
                call,
                retire,
            } => self.on_quic_pre_wire_bounce(&mut state, family, quic_conn_id, *call, retire),
            #[cfg(feature = "http3")]
            CoordEvent::QuicPeerMaxStreams {
                family,
                quic_conn_id,
                peer_max,
            } => self.on_quic_peer_max_streams(&mut state, family, quic_conn_id, peer_max),
            #[cfg(feature = "http3")]
            CoordEvent::QuicConnRetire {
                family,
                quic_conn_id,
            } => {
                self.on_quic_conn_retire(&mut state, family, quic_conn_id);
            }
            #[cfg(feature = "http3")]
            CoordEvent::QuicCallDone {
                family,
                quic_conn_id,
                call_id,
                draining_delivery,
            } => {
                self.on_quic_call_done(
                    &mut state,
                    family,
                    quic_conn_id,
                    call_id,
                    draining_delivery,
                );
            }
            #[cfg(feature = "http3")]
            CoordEvent::QuicCallRestart {
                family,
                quic_conn_id,
                call,
                action,
            } => self.on_quic_call_restart(&mut state, family, quic_conn_id, *call, action),
            #[cfg(feature = "http3")]
            CoordEvent::QuicEndpointExited { family } => {
                self.on_quic_endpoint_exited(&mut state, family);
            }
            #[cfg(feature = "http3")]
            CoordEvent::QuicFinishAck(orphaned_calls) => {
                for call_id in orphaned_calls {
                    state.active_routes.remove(&call_id);
                    self.release_call_timers(&mut state, call_id);
                }
                state.pending_finish_acks = state.pending_finish_acks.saturating_sub(1);
            }
            CoordEvent::SourceFinishAck => {
                state.pending_finish_acks = state.pending_finish_acks.saturating_sub(1);
            }
            CoordEvent::IntakeDrained => {}
            CoordEvent::AttachDrainingDelivery { call_id, delivery } => {
                Self::attach_draining_delivery(&mut state, call_id, delivery);
            }
            CoordEvent::Stop => self.on_stop(&mut state),
            CoordEvent::OwnedDnsStopped => {
                state.owned_dns_stopping = false;
                state.owned_dns = None;
            }
        }
        self.check_stop_complete(&mut state);
    }
}

impl<P: RetryPolicy> LatticeSource for ClientCoordinator<P> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let pulled = self.station.pull(consumer, stop, demand);
        if self.station.is_complete() {
            self.notify_stop_done();
        }
        pulled
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
        if self.station.is_complete() {
            self.notify_stop_done();
        }
    }

    fn complete(&self) {
        self.station.complete();
        self.notify_stop_done();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.station.on_complete(callback)
    }
}

// ============================================================================
// Coordinator Event Handlers
// ============================================================================

impl<P: RetryPolicy> ClientCoordinator<P> {
    fn on_start_call(self: &Arc<Self>, state: &mut CoordinatorState<P>, mut req: NewCallRequest) {
        if state.stopping {
            state.counters.inc_calls_failed();
            self.deliver_terminal(
                state,
                req.call_id,
                req.delivery,
                ClientResponseEvent::Error(NetError::ClientStopped),
            );
            return;
        }

        let now = self.station.now();
        let deadline_at = req
            .options
            .deadline
            .map(|d| now.checked_add(d).ok_or(NetError::TimerCapacity))
            .transpose();

        if let Err(err) = normalize_call_request(&mut req.request, &req.options, &state.config) {
            state.counters.inc_calls_failed();
            self.deliver_terminal(
                state,
                req.call_id,
                req.delivery,
                ClientResponseEvent::Error(err),
            );
            return;
        }

        let body_replayable = !req.method.is_client_streaming();
        let call_id = req.call_id;
        let redirects = req
            .options
            .redirect
            .as_ref()
            .unwrap_or(&state.config.redirect);
        // A redirect can drop a streaming body and make the call replayable.
        let delayed_retry = (body_replayable || redirects.max_redirects != 0)
            && state.config.retry_policy.may_delay_retry();
        let timers = deadline_at.and_then(|deadline_at| {
            self.reserve_call_timers(state, call_id, deadline_at, delayed_retry)
                .ok_or(NetError::TimerCapacity)
                .map(|()| deadline_at)
        });
        let Ok(deadline_at) = timers else {
            state.counters.inc_calls_failed();
            self.deliver_terminal(
                state,
                call_id,
                req.delivery,
                ClientResponseEvent::Error(NetError::TimerCapacity),
            );
            return;
        };
        state.counters.inc_calls_started();
        state.pending_calls.insert(
            call_id,
            PendingCall {
                call: CallState {
                    call_id,
                    method: req.method,
                    request: req.request,
                    body: req.body,
                    options: req.options,
                    cancel_handle: req.cancel_handle,
                    outbound_rx: req.outbound_rx,
                    byte_budget: req.byte_budget,
                    conn_info: req.conn_info,
                    delivery: req.delivery,
                    started_at: now,
                    deadline_at,
                    attempt: 1,
                    redirect_hops: 0,
                    interim_seen: 0,
                    body_replayable,
                    bytes_committed_to_wire: false,
                    head_delivered: false,
                    #[cfg(any(feature = "http2", feature = "http3"))]
                    deferred_recv_credit_bytes: 0,
                },
                phase: PendingPhase::Init,
            },
        );

        self.begin_call_attempt(state, call_id);
    }

    fn reserve_call_timers(
        &self,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        deadline: Option<Instant>,
        delayed_retry: bool,
    ) -> Option<()> {
        let slots = usize::from(deadline.is_some()) + usize::from(delayed_retry);
        if slots == 0 {
            return Some(());
        }
        let total = state.reserved_timer_slots.checked_add(slots)?;
        if !self.station.reserve_timer_slots(total) {
            return None;
        }
        let deadline = match deadline {
            Some(at) => Some(
                self.station
                    .arm_reserved(at, |_| CoordEvent::CallDeadlineFired(call_id))
                    .ok()?,
            ),
            None => None,
        };
        state.call_timers.insert(
            call_id,
            CallTimers {
                deadline,
                delayed_retry,
                slots,
            },
        );
        state.reserved_timer_slots = total;
        Some(())
    }

    fn on_call_wake(self: &Arc<Self>, state: &mut CoordinatorState<P>, call_id: u64) {
        if let Some(mut draining) = state.draining_deliveries.remove(&call_id) {
            let _ = draining.flush_pending();
            if draining.has_pending() {
                state.draining_deliveries.insert(call_id, draining);
            }
            return;
        }
        if let Some(route) = state.active_routes.get(&call_id) {
            match route {
                ActiveRoute::Tcp { conn_id, .. } => {
                    if let Some(live) = state.live_tcp_conns.get(conn_id) {
                        live.source.post(ConnEvent::CallWake(call_id));
                    }
                }
                #[cfg(feature = "http3")]
                ActiveRoute::Quic { family, .. } => {
                    if let Some(ep) = quic_source_ref(state, *family) {
                        ep.post(QuicEvent::CallWake(call_id));
                    }
                }
                ActiveRoute::ActivationRefused(_) => {}
            }
            return;
        }
        if state
            .pending_calls
            .get(&call_id)
            .is_some_and(|p| p.call.cancel_handle.is_canceled())
        {
            self.cancel_pending_call(state, call_id, NetError::Canceled);
        }
    }

    fn on_call_deadline(self: &Arc<Self>, state: &mut CoordinatorState<P>, call_id: u64) {
        if let Some(timers) = state.call_timers.get_mut(&call_id) {
            timers.deadline = None;
        }
        if let Some(route) = state.active_routes.get(&call_id) {
            match route {
                ActiveRoute::Tcp { conn_id, .. } => {
                    if let Some(live) = state.live_tcp_conns.get(conn_id) {
                        live.source.post(ConnEvent::CancelCall {
                            call_id,
                            deadline: true,
                        });
                    }
                }
                #[cfg(feature = "http3")]
                ActiveRoute::Quic { family, .. } => {
                    if let Some(ep) = quic_source_ref(state, *family) {
                        ep.post(QuicEvent::CancelCall {
                            call_id,
                            deadline: true,
                        });
                    }
                }
                ActiveRoute::ActivationRefused(_) => {}
            }
            return;
        }
        let Some(stage) = state.pending_calls.get(&call_id).map(pending_stage_of) else {
            return;
        };
        self.cancel_pending_call(state, call_id, NetError::DeadlineExceeded(stage));
    }

    fn on_retry_backoff_fired(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        attempt: u32,
    ) {
        let matches = state.pending_calls.get(&call_id).is_some_and(
            |p| matches!(p.phase, PendingPhase::WaitingRetry { attempt: a, .. } if a == attempt),
        );
        if !matches {
            return;
        }
        if let Some(pending) = state.pending_calls.get_mut(&call_id) {
            pending.phase = PendingPhase::Init;
            pending.call.interim_seen = 0;
            pending.call.bytes_committed_to_wire = false;
        }
        self.begin_call_attempt(state, call_id);
    }

    fn begin_call_attempt(self: &Arc<Self>, state: &mut CoordinatorState<P>, call_id: u64) {
        if state.stopping {
            self.finish_pending_call_error(state, call_id, NetError::ClientStopped);
            return;
        }
        let now = self.station.now();
        let (host, port, explicit_addr, attempt, cancel_flag, deadline_at, canceled) = {
            let Some(pending) = state.pending_calls.get(&call_id) else {
                return;
            };
            if pending.call.cancel_handle.is_canceled() {
                (
                    String::new(),
                    0,
                    None,
                    pending.call.attempt,
                    Arc::clone(pending.call.cancel_handle.kill_switch()),
                    pending.call.deadline_at,
                    true,
                )
            } else if pending.call.deadline_at.is_some_and(|d| now >= d) {
                self.finish_pending_call_error(
                    state,
                    call_id,
                    NetError::DeadlineExceeded(CallStage::ResolveDns),
                );
                return;
            } else {
                let scheme = pending.call.request.scheme.unwrap_or(Scheme::Http);
                let Some(auth) = pending.call.request.authority.as_ref() else {
                    self.finish_pending_call_error(
                        state,
                        call_id,
                        NetError::InvalidRequest("missing request authority".into()),
                    );
                    return;
                };
                (
                    auth.host_unbracketed().to_owned(),
                    auth.effective_port(scheme),
                    pending.call.options.explicit_addr,
                    pending.call.attempt,
                    Arc::clone(pending.call.cancel_handle.kill_switch()),
                    pending.call.deadline_at,
                    false,
                )
            }
        };

        if canceled {
            self.finish_pending_call_error(state, call_id, NetError::Canceled);
            return;
        }

        if let Some(addr) = explicit_addr {
            self.acquire_connection_for_call(state, call_id, vec![addr]);
            return;
        }

        if let Some(ip) = codec::parse_ip_literal(&host) {
            self.acquire_connection_for_call(state, call_id, vec![SocketAddr::new(ip, port)]);
            return;
        }

        let Some(dns) = state.dns.clone() else {
            self.finish_pending_call_error(state, call_id, NetError::Dns(DnsError::NoServers));
            return;
        };

        let coordinator = Arc::clone(self);
        let then = Box::new(move |result: Result<Vec<SocketAddr>, DnsError>| {
            Post::new(
                coordinator,
                CoordEvent::DnsDone {
                    call_id,
                    attempt,
                    result,
                },
            )
        });

        match dns.resolve(&host, port, &cancel_flag, deadline_at, then) {
            Ok(dns_cancel) => {
                if let Some(pending) = state.pending_calls.get_mut(&call_id) {
                    pending.phase = PendingPhase::ResolvingDns {
                        attempt,
                        dns_cancel,
                    };
                }
            }
            Err(_) => {
                self.finish_pending_call_error(state, call_id, NetError::Dns(DnsError::Refused));
            }
        }
    }

    fn on_dns_done(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        attempt: u32,
        result: Result<Vec<SocketAddr>, DnsError>,
    ) {
        let valid = state.pending_calls.get(&call_id).is_some_and(
            |p| matches!(p.phase, PendingPhase::ResolvingDns { attempt: a, .. } if a == attempt),
        );
        if !valid {
            return;
        }
        if state
            .pending_calls
            .get(&call_id)
            .is_some_and(|p| p.call.cancel_handle.is_canceled())
        {
            self.finish_pending_call_error(state, call_id, NetError::Canceled);
            return;
        }

        match result {
            Ok(addrs) if !addrs.is_empty() => {
                self.acquire_connection_for_call(state, call_id, addrs);
            }
            Ok(_) => {
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::ResolveDns,
                    true,
                    TransportFailure::Dns,
                    NetError::Dns(DnsError::NoRecords),
                );
            }
            Err(DnsError::Canceled) => {
                self.finish_pending_call_error(state, call_id, NetError::Canceled);
            }
            Err(err) => {
                let failure = match &err {
                    DnsError::Timeout => TransportFailure::TimedOut,
                    _ => TransportFailure::Dns,
                };
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::ResolveDns,
                    true,
                    failure,
                    NetError::Dns(err),
                );
            }
        }
    }

    fn effective_alpn(&self, state: &CoordinatorState<P>, call: &CallState) -> AlpnPreference {
        if let Some(pref) = call.options.alpn_preference {
            return pref;
        }
        let scheme = call.request.scheme.unwrap_or(Scheme::Http);
        match state.config.default_alpn {
            AlpnPreference::Http2OrHttp1 if scheme == Scheme::Http => AlpnPreference::Http1Only,
            other => other,
        }
    }

    fn acquire_connection_for_call(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        addrs: Vec<SocketAddr>,
    ) {
        if state.stopping {
            self.finish_pending_call_error(state, call_id, NetError::ClientStopped);
            return;
        }
        let now = self.station.now();
        let (scheme, authority, tls_profile, alpn_pref) = {
            let Some(pending) = state.pending_calls.get(&call_id) else {
                return;
            };
            if pending.call.cancel_handle.is_canceled() {
                self.finish_pending_call_error(state, call_id, NetError::Canceled);
                return;
            }
            if pending.call.deadline_at.is_some_and(|d| now >= d) {
                self.finish_pending_call_error(
                    state,
                    call_id,
                    NetError::DeadlineExceeded(CallStage::Connect),
                );
                return;
            }
            let scheme = pending.call.request.scheme.unwrap_or(Scheme::Http);
            let Some(auth) = pending.call.request.authority.clone() else {
                self.finish_pending_call_error(
                    state,
                    call_id,
                    NetError::InvalidRequest("missing request authority".into()),
                );
                return;
            };
            let alpn_pref = self.effective_alpn(state, &pending.call);
            (scheme, auth, pending.call.options.tls_profile, alpn_pref)
        };

        let want_h3 = match alpn_pref {
            AlpnPreference::Http3Only => {
                #[cfg(not(feature = "http3"))]
                {
                    self.finish_pending_call_error(
                        state,
                        call_id,
                        NetError::TlsUnavailable("HTTP/3 requires the `http3` crate feature"),
                    );
                    return;
                }
                #[cfg(feature = "http3")]
                {
                    if state.config.quic_tls.is_none() {
                        self.finish_pending_call_error(
                            state,
                            call_id,
                            NetError::TlsUnavailable(
                                "HTTP/3 requires ClientConfig::quic_tls to be configured",
                            ),
                        );
                        return;
                    }
                    true
                }
            }
            AlpnPreference::Http3OrLower => {
                #[cfg(feature = "http3")]
                {
                    scheme == Scheme::Https && state.config.quic_tls.is_some()
                }
                #[cfg(not(feature = "http3"))]
                {
                    false
                }
            }
            _ => false,
        };

        if !want_h3 && scheme == Scheme::Https {
            #[cfg(not(feature = "tls"))]
            {
                self.finish_pending_call_error(
                    state,
                    call_id,
                    NetError::TlsUnavailable("HTTPS requires the `tls` crate feature"),
                );
                return;
            }
            #[cfg(feature = "tls")]
            if state.config.tls.is_none() {
                self.finish_pending_call_error(
                    state,
                    call_id,
                    NetError::TlsUnavailable("HTTPS requires ClientConfig::tls to be configured"),
                );
                return;
            }
        }

        if alpn_pref == AlpnPreference::Http2Only {
            #[cfg(not(feature = "http2"))]
            {
                self.finish_pending_call_error(
                    state,
                    call_id,
                    NetError::InvalidRequest("HTTP/2 requires the `http2` crate feature".into()),
                );
                return;
            }
        }

        let pool_key = PoolKey::from_authority(scheme, &authority, tls_profile, alpn_pref);
        let remote = addrs[0];

        // ---- HTTP/3 over QUIC ----
        #[cfg(feature = "http3")]
        if want_h3 {
            self.acquire_h3_for_call(state, call_id, pool_key, addrs, false);
            return;
        }

        let mut tcp_timeouts = None;
        let tcp_timer_limit = usize::from(state.config.read_timeout.is_some());
        let prepare_tcp = |_| {
            tcp_timeouts = Some(Timeouts::with_capacity(tcp_timer_limit));
            tcp_timeouts.as_ref().is_some_and(Result::is_ok)
        };

        // ---- HTTP/2 (only, or existing mux connection under Http2OrHttp1) ----
        #[cfg(feature = "http2")]
        {
            let try_mux_first = alpn_pref == AlpnPreference::Http2Only
                || (alpn_pref == AlpnPreference::Http2OrHttp1
                    && scheme == Scheme::Https
                    && state.pool.origin_mux_connections(&pool_key) > 0);
            if try_mux_first {
                let mut evicted = Vec::new();
                let outcome = state.pool.acquire_mux_stream_prepared(
                    &pool_key,
                    now,
                    |c| evicted.push(c),
                    prepare_tcp,
                );
                self.close_evicted_conns(state, evicted);
                match outcome {
                    MuxAcquireOutcome::Stream(lease) => {
                        state.counters.inc_connections_reused();
                        self.dispatch_h2_on_lease(state, call_id, lease, addrs);
                    }
                    MuxAcquireOutcome::ConnectNew(permit) => {
                        self.spawn_tcp_conn_and_connect(
                            state,
                            call_id,
                            permit,
                            pool_key,
                            addrs,
                            remote,
                            scheme == Scheme::Https,
                            alpn_pref,
                            authority.host_unbracketed().to_owned(),
                            tcp_timeouts.and_then(Result::ok),
                        );
                    }
                    MuxAcquireOutcome::AtCapacity => {
                        if tcp_timeouts.is_some_and(|prepared| prepared.is_err()) {
                            self.finish_pending_call_error(state, call_id, NetError::TimerCapacity);
                            self.wake_next_waiter(state, &pool_key);
                        } else {
                            self.enqueue_pool_waiter(state, call_id, pool_key, addrs);
                        }
                    }
                    MuxAcquireOutcome::Refused => {
                        self.finish_pending_call_error(state, call_id, NetError::PoolExhausted);
                    }
                }
                return;
            }
        }

        // ---- HTTP/1.1 (or fresh TLS Http2OrHttp1 negotiation) ----
        let mut evicted = Vec::new();
        let outcome = {
            let live_tcp = &state.live_tcp_conns;
            state.pool.acquire_h1_prepared(
                &pool_key,
                now,
                |conn_ref| match *conn_ref {
                    PoolConnRef::Tcp(id) => live_tcp
                        .get(&id)
                        .is_none_or(|c| c.idle_stale.load(Ordering::Acquire)),
                    #[cfg(feature = "http3")]
                    PoolConnRef::Quic { .. } => true,
                },
                |c| evicted.push(c),
                prepare_tcp,
            )
        };
        self.close_evicted_conns(state, evicted);

        match outcome {
            H1AcquireOutcome::Reused(active) => {
                state.counters.inc_connections_reused();
                #[allow(irrefutable_let_patterns)]
                let PoolConnRef::Tcp(conn_id) = *active.conn() else {
                    unreachable!("H1 pool only stores Tcp conn_ids");
                };
                self.dispatch_h1_on_reused(state, call_id, active, conn_id, addrs);
            }
            H1AcquireOutcome::ConnectNew(permit) => {
                self.spawn_tcp_conn_and_connect(
                    state,
                    call_id,
                    permit,
                    pool_key,
                    addrs,
                    remote,
                    scheme == Scheme::Https,
                    alpn_pref,
                    authority.host_unbracketed().to_owned(),
                    tcp_timeouts.and_then(Result::ok),
                );
            }
            H1AcquireOutcome::AtCapacity => {
                if tcp_timeouts.is_some_and(|prepared| prepared.is_err()) {
                    self.finish_pending_call_error(state, call_id, NetError::TimerCapacity);
                    self.wake_next_waiter(state, &pool_key);
                } else {
                    self.enqueue_pool_waiter(state, call_id, pool_key, addrs);
                }
            }
            H1AcquireOutcome::Refused => {
                self.finish_pending_call_error(state, call_id, NetError::PoolExhausted);
            }
        }
    }

    fn enqueue_pool_waiter(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        pool_key: PoolKey,
        addrs: Vec<SocketAddr>,
    ) {
        match state.pool.enqueue_waiter(&pool_key, call_id) {
            Ok(waiter_id) => {
                if let Some(pending) = state.pending_calls.get_mut(&call_id) {
                    pending.phase = PendingPhase::WaitingForPool {
                        pool_key,
                        waiter_id,
                        addrs,
                    };
                }
            }
            Err(_) => {
                self.finish_pending_call_error(state, call_id, NetError::PoolExhausted);
            }
        }
    }

    fn wake_next_waiter(self: &Arc<Self>, state: &mut CoordinatorState<P>, key: &PoolKey) {
        self.wake_waiters_before(state, key, state.pool.waiter_wake_boundary());
    }

    fn wake_waiters_before(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        key: &PoolKey,
        boundary: u64,
    ) {
        if state.stopping || state.waking_pool_waiters {
            return;
        }
        state.waking_pool_waiters = true;
        // A requeued call belongs to a later wake pass.
        while let Some(call_id) = state.pool.pop_oldest_eligible_waiter(key, boundary) {
            if !matches!(
                self.wake_pool_waiter(state, call_id),
                PoolWakeOutcome::Released
            ) {
                break;
            }
        }
        state.waking_pool_waiters = false;
    }

    fn wake_pool_waiter(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
    ) -> PoolWakeOutcome {
        let Some(pending) = state.pending_calls.get_mut(&call_id) else {
            return PoolWakeOutcome::Released;
        };
        let PendingPhase::WaitingForPool { .. } = pending.phase else {
            return PoolWakeOutcome::Released;
        };
        if pending.call.cancel_handle.is_canceled() {
            self.finish_pending_call_error(state, call_id, NetError::Canceled);
            return PoolWakeOutcome::Released;
        }
        let PendingPhase::WaitingForPool { addrs, .. } =
            replace(&mut pending.phase, PendingPhase::Init)
        else {
            return PoolWakeOutcome::Released;
        };
        self.acquire_connection_for_call(state, call_id, addrs);
        Self::pool_wake_outcome(state, call_id)
    }

    fn pool_wake_outcome(state: &CoordinatorState<P>, call_id: u64) -> PoolWakeOutcome {
        if state.active_routes.contains_key(&call_id) {
            return PoolWakeOutcome::Consumed;
        }
        #[cfg(feature = "http3")]
        if state
            .pending_calls
            .get(&call_id)
            .is_some_and(|pending| matches!(pending.phase, PendingPhase::PreparingQuic { .. }))
        {
            return PoolWakeOutcome::Deferred;
        }
        PoolWakeOutcome::Released
    }

    // ========================================================================
    // TCP Per-Connection Source Spawning & Dispatch
    // ========================================================================

    #[allow(clippy::too_many_arguments)]
    fn spawn_tcp_conn_and_connect(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        permit: ConnectPermit,
        pool_key: PoolKey,
        addrs: Vec<SocketAddr>,
        remote: SocketAddr,
        use_tls: bool,
        alpn_pref: AlpnPreference,
        #[allow(unused_variables)] sni_host: String,
        timeouts: Option<Timeouts<ConnEvent>>,
    ) {
        let Some(lattice) = state.lattice.upgrade() else {
            let _ = state.pool.abort_connect(permit);
            self.finish_pending_call_error(state, call_id, NetError::ClientStopped);
            self.wake_next_waiter(state, &pool_key);
            return;
        };
        let Some(pending) = state.pending_calls.remove(&call_id) else {
            let _ = state.pool.abort_connect(permit);
            self.wake_next_waiter(state, &pool_key);
            return;
        };

        let conn_id = state.next_conn_id;
        let idle_stale = Arc::new(AtomicBool::new(false));
        let Some(timeouts) = timeouts else {
            let _ = state.pool.abort_connect(permit);
            self.finish_owned_call_error(state, pending.call, NetError::TimerCapacity);
            self.wake_next_waiter(state, &pool_key);
            return;
        };
        let source = ClientConnSource::new(
            conn_id,
            Arc::clone(&state.config),
            Arc::clone(&state.counters),
            state.io.clone(),
            state.clock.clone(),
            Arc::downgrade(self),
            Arc::clone(&self.stop_source),
            Arc::clone(&idle_stale),
            timeouts,
        );
        state.next_conn_id = state.next_conn_id.wrapping_add(1).max(1);

        self.stop_source.add_component();
        if lattice.add_upstream(source.clone()).is_err() {
            self.stop_source.component_done();
            let _ = state.pool.abort_connect(permit);
            self.finish_owned_call_error(state, pending.call, NetError::ClientStopped);
            self.wake_next_waiter(state, &pool_key);
            return;
        }

        state.live_tcp_conns.insert(
            conn_id,
            LiveTcpConn {
                source: Arc::clone(&source),
                pool_key,
                idle_stale,
                connect_permit: Some(permit),
                h1_active: None,
                #[cfg(feature = "http2")]
                mux_id: None,
                #[cfg(feature = "http2")]
                h2_leases: BTreeMap::new(),
            },
        );
        state
            .active_routes
            .insert(call_id, ActiveRoute::Tcp { conn_id, addrs });
        source.post(ConnEvent::ConnectAndStart {
            remote,
            use_tls,
            alpn_pref,
            #[cfg(feature = "tls")]
            sni_host,
            call: Box::new(pending.call),
        });
    }

    fn dispatch_h1_on_reused(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        active: H1ActiveConn<PoolConnRef>,
        conn_id: u64,
        addrs: Vec<SocketAddr>,
    ) {
        let Some(pending) = state.pending_calls.remove(&call_id) else {
            let dirty = active.into_dirty_close(DirtyH1Reason::Canceled);
            let _ = state.pool.close_dirty_h1(dirty);
            if let Some(live) = state.live_tcp_conns.get(&conn_id) {
                live.source.post(ConnEvent::Close);
            }
            return;
        };
        let Some(live) = state.live_tcp_conns.get_mut(&conn_id) else {
            let dirty = active.into_dirty_close(DirtyH1Reason::IoOrProtocolError);
            let _ = state.pool.close_dirty_h1(dirty);
            // Connection vanished before dispatch; transparently retry on a fresh connection.
            state.pending_calls.insert(
                call_id,
                PendingCall {
                    call: pending.call,
                    phase: PendingPhase::Init,
                },
            );
            self.acquire_connection_for_call(state, call_id, addrs);
            return;
        };
        live.h1_active = Some(active);
        let source = Arc::clone(&live.source);
        state
            .active_routes
            .insert(call_id, ActiveRoute::Tcp { conn_id, addrs });
        source.post(ConnEvent::DispatchH1(Box::new(pending.call)));
    }

    #[cfg(feature = "http2")]
    fn dispatch_h2_on_lease(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        lease: MuxStreamLease,
        addrs: Vec<SocketAddr>,
    ) {
        let now = self.station.now();
        let Some(PoolConnRef::Tcp(conn_id)) = state.pool.mux_conn(lease.conn_id()).copied() else {
            let _ = state.pool.release_mux_stream(lease, now);
            self.finish_pending_call_error(
                state,
                call_id,
                NetError::PeerClosed(CallStage::SendHead),
            );
            return;
        };
        let Some(pending) = state.pending_calls.remove(&call_id) else {
            if let Ok(Some(evicted)) = state.pool.release_mux_stream(lease, now) {
                self.close_evicted_conns(state, vec![evicted]);
            }
            return;
        };
        let Some(live) = state.live_tcp_conns.get_mut(&conn_id) else {
            if let Ok(Some(evicted)) = state.pool.release_mux_stream(lease, now) {
                self.close_evicted_conns(state, vec![evicted]);
            }
            state.pending_calls.insert(
                call_id,
                PendingCall {
                    call: pending.call,
                    phase: PendingPhase::Init,
                },
            );
            self.acquire_connection_for_call(state, call_id, addrs);
            return;
        };
        live.h2_leases.insert(call_id, lease);
        let source = Arc::clone(&live.source);
        state
            .active_routes
            .insert(call_id, ActiveRoute::Tcp { conn_id, addrs });
        source.post(ConnEvent::DispatchH2(Box::new(pending.call)));
    }

    // ========================================================================
    // TCP Connection Callbacks
    // ========================================================================

    fn on_tcp_conn_activated(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        #[cfg(feature = "http2")] is_h2: bool,
        call_id: u64,
        #[cfg(feature = "http2")] stream_opened: bool,
    ) {
        let now = self.station.now();
        let Some(live) = state.live_tcp_conns.get_mut(&conn_id) else {
            return;
        };
        let Some(permit) = live.connect_permit.take() else {
            return;
        };
        #[cfg(feature = "http2")]
        let pool_key = live.pool_key.clone();

        #[cfg(feature = "http2")]
        if is_h2 {
            let peer_max = state.config.pool.max_h2_streams_per_conn;
            let Ok(mux_id) = state.pool.activate_mux(
                permit,
                MuxProtocol::Http2,
                PoolConnRef::Tcp(conn_id),
                peer_max,
                now,
            ) else {
                Self::mark_activation_refused(
                    &mut state.active_routes,
                    call_id,
                    PoolConnRef::Tcp(conn_id),
                );
                live.source.post(ConnEvent::ActivationRefused { call_id });
                return;
            };
            live.mux_id = Some(mux_id);
            if stream_opened && let Some(lease) = state.pool.acquire_lease_on_mux(mux_id, now) {
                live.h2_leases.insert(call_id, lease);
            }
            self.wake_next_waiter(state, &pool_key);
            return;
        }
        let Ok(active) = state
            .pool
            .activate_h1(permit, PoolConnRef::Tcp(conn_id), now)
        else {
            Self::mark_activation_refused(
                &mut state.active_routes,
                call_id,
                PoolConnRef::Tcp(conn_id),
            );
            live.source.post(ConnEvent::ActivationRefused { call_id });
            return;
        };
        live.h1_active = Some(active);
    }

    fn mark_activation_refused(
        routes: &mut BTreeMap<u64, ActiveRoute>,
        call_id: u64,
        conn: PoolConnRef,
    ) {
        if let Some(route) = routes.get_mut(&call_id)
            && route.tracks(conn)
        {
            *route = ActiveRoute::ActivationRefused(conn);
        }
    }

    /// A call can bounce back while the transport is processing the refusal.
    fn resume_returned_call(
        &self,
        state: &mut CoordinatorState<P>,
        conn: PoolConnRef,
        call: CallState,
    ) -> Option<CallState> {
        if matches!(
            state.active_routes.get(&call.call_id),
            Some(ActiveRoute::ActivationRefused(refused)) if *refused == conn
        ) {
            state.active_routes.remove(&call.call_id);
            self.finish_owned_call_error(state, call, activation_refused_error());
            return None;
        }
        Some(call)
    }

    fn on_tcp_connect_failed(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call: Option<Box<CallState>>,
        stage: CallStage,
        failure: Option<TransportFailure>,
        net_err: NetError,
    ) {
        let pool_key = state.live_tcp_conns.get_mut(&conn_id).map(|live| {
            if let Some(permit) = live.connect_permit.take() {
                let _ = state.pool.abort_connect(permit);
            }
            live.pool_key.clone()
        });

        if let Some(call_box) = call {
            let call_id = call_box.call_id;
            state.active_routes.remove(&call_id);
            if let Some(tf) = failure {
                state.pending_calls.insert(
                    call_id,
                    PendingCall {
                        call: *call_box,
                        phase: PendingPhase::Init,
                    },
                );
                self.handle_transport_failure(state, call_id, stage, true, tf, net_err);
            } else {
                self.finish_owned_call_error(state, *call_box, net_err);
            }
        } else {
            // Terminal error was already emitted directly by `ClientConnSource`; clean up any
            // route/deadline entry associated with this conn.
            let stale_cids: Vec<u64> = state
                .active_routes
                .iter()
                .filter_map(|(&cid, route)| match route {
                    ActiveRoute::Tcp { conn_id: c, .. }
                    | ActiveRoute::ActivationRefused(PoolConnRef::Tcp(c))
                        if *c == conn_id =>
                    {
                        Some(cid)
                    }
                    _ => None,
                })
                .collect();
            for cid in stale_cids {
                state.active_routes.remove(&cid);
                self.release_call_timers(state, cid);
            }
        }

        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn on_h1_idle_stale(self: &Arc<Self>, state: &mut CoordinatorState<P>, conn_id: u64) {
        let Some(pool_key) = state
            .live_tcp_conns
            .get(&conn_id)
            .map(|live| live.pool_key.clone())
        else {
            return;
        };
        let mut evicted = Vec::new();
        let count = state.pool.evict_stale_h1(
            &pool_key,
            |conn_ref| *conn_ref == PoolConnRef::Tcp(conn_id),
            |c| evicted.push(c),
        );
        self.close_evicted_conns(state, evicted);
        if count != 0 {
            self.wake_next_waiter(state, &pool_key);
        }
    }

    fn on_h1_stale_bounce(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call: CallState,
    ) {
        let Some(call) = self.resume_returned_call(state, PoolConnRef::Tcp(conn_id), call) else {
            return;
        };
        let call_id = call.call_id;
        let addrs = match state.active_routes.remove(&call_id) {
            Some(ActiveRoute::Tcp { addrs, .. }) => addrs,
            _ => Vec::new(),
        };
        let pool_key = self.release_h1_pool_handle(
            state,
            conn_id,
            H1ReleaseKind::Dirty(DirtyH1Reason::IoOrProtocolError),
        );
        if state.stopping {
            self.finish_owned_call_error(state, call, NetError::ClientStopped);
        } else if call.cancel_handle.is_canceled() {
            self.finish_owned_call_error(state, call, NetError::Canceled);
        } else if call.deadline_at.is_some_and(|d| self.station.now() >= d) {
            self.finish_owned_call_error(
                state,
                call,
                NetError::DeadlineExceeded(CallStage::Connect),
            );
        } else {
            state.pending_calls.insert(
                call_id,
                PendingCall {
                    call,
                    phase: PendingPhase::Init,
                },
            );
            if addrs.is_empty() {
                self.begin_call_attempt(state, call_id);
            } else {
                self.acquire_connection_for_call(state, call_id, addrs);
            }
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn on_h1_call_done(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call_id: u64,
        release: H1ReleaseKind,
        draining_delivery: Option<Box<dyn ResponseDelivery>>,
    ) {
        state.active_routes.remove(&call_id);
        self.release_call_timers(state, call_id);
        if let Some(d) = draining_delivery {
            Self::attach_draining_delivery(state, call_id, d);
        }
        let pool_key = self.release_h1_pool_handle(state, conn_id, release);
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn on_h1_call_restart(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call: CallState,
        release: H1ReleaseKind,
        action: CallRestartAction,
    ) {
        let Some(call) = self.resume_returned_call(state, PoolConnRef::Tcp(conn_id), call) else {
            return;
        };
        let call_id = call.call_id;
        state.active_routes.remove(&call_id);
        let pool_key = self.release_h1_pool_handle(state, conn_id, release);
        self.apply_call_restart(state, call, action);
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn release_h1_pool_handle(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        release: H1ReleaseKind,
    ) -> Option<PoolKey> {
        let now = self.station.now();
        let (pool_key, active) = {
            let live = state.live_tcp_conns.get_mut(&conn_id)?;
            (live.pool_key.clone(), live.h1_active.take())
        };
        let Some(active) = active else {
            return Some(pool_key);
        };
        if state.stopping {
            let dirty = active.into_dirty_close(DirtyH1Reason::Canceled);
            let _ = state.pool.close_dirty_h1(dirty);
            return Some(pool_key);
        }
        match release {
            H1ReleaseKind::CleanIdle {
                request_body_done,
                response_keep_alive,
                unread_empty,
            } => {
                match active.into_clean_idle(
                    request_body_done,
                    true,
                    response_keep_alive,
                    unread_empty,
                ) {
                    Ok(clean) => match state.pool.release_h1(clean, now) {
                        Ok(Some(evicted)) => self.close_evicted_conns(state, [evicted]),
                        Ok(None) => {}
                        Err(_) => self.close_evicted_conns(state, [PoolConnRef::Tcp(conn_id)]),
                    },
                    Err(dirty) => {
                        let _ = state.pool.close_dirty_h1(dirty);
                        if let Some(live) = state.live_tcp_conns.get(&conn_id) {
                            live.source.post(ConnEvent::Close);
                        }
                    }
                }
            }
            H1ReleaseKind::Dirty(reason) => {
                let dirty = active.into_dirty_close(reason);
                let _ = state.pool.close_dirty_h1(dirty);
            }
        }
        Some(pool_key)
    }

    #[cfg(feature = "http2")]
    fn on_h2_pre_wire_bounce(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call: CallState,
        retire: bool,
    ) {
        let Some(call) = self.resume_returned_call(state, PoolConnRef::Tcp(conn_id), call) else {
            return;
        };
        let call_id = call.call_id;
        let addrs = match state.active_routes.remove(&call_id) {
            Some(ActiveRoute::Tcp { addrs, .. }) => addrs,
            _ => Vec::new(),
        };
        let pool_key = self.release_h2_stream_lease(state, conn_id, call_id);
        if retire {
            self.on_h2_conn_retire(state, conn_id);
        }

        if state.stopping {
            self.finish_owned_call_error(state, call, NetError::ClientStopped);
        } else if call.cancel_handle.is_canceled() {
            self.finish_owned_call_error(state, call, NetError::Canceled);
        } else if call.deadline_at.is_some_and(|d| self.station.now() >= d) {
            self.finish_owned_call_error(
                state,
                call,
                NetError::DeadlineExceeded(CallStage::SendHead),
            );
        } else {
            state.pending_calls.insert(
                call_id,
                PendingCall {
                    call,
                    phase: PendingPhase::Init,
                },
            );
            if addrs.is_empty() {
                self.begin_call_attempt(state, call_id);
            } else {
                self.acquire_connection_for_call(state, call_id, addrs);
            }
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http2")]
    fn on_h2_peer_max_streams(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        peer_max: u32,
    ) {
        let info = state
            .live_tcp_conns
            .get(&conn_id)
            .and_then(|live| Some((live.mux_id?, live.pool_key.clone(), live.h2_leases.len())));
        if let Some((mux_id, pool_key, active_leases)) = info {
            let local_cap = state.config.pool.max_h2_streams_per_conn;
            let effective = peer_max.min(local_cap);
            state.pool.update_mux_peer_max_streams(mux_id, effective);
            if (effective as usize) > active_leases {
                self.wake_next_waiter(state, &pool_key);
            }
        }
    }

    #[cfg(feature = "http2")]
    fn on_h2_conn_retire(self: &Arc<Self>, state: &mut CoordinatorState<P>, conn_id: u64) {
        let retiring = state
            .live_tcp_conns
            .get_mut(&conn_id)
            .and_then(|live| Some((live.mux_id.take()?, live.pool_key.clone())));
        if let Some((mid, key)) = retiring
            && let Some(evicted) = state.pool.retire_mux(mid)
        {
            self.close_evicted_conns(state, vec![evicted]);
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http2")]
    fn on_h2_call_done(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call_id: u64,
        draining_delivery: Option<Box<dyn ResponseDelivery>>,
    ) {
        state.active_routes.remove(&call_id);
        self.release_call_timers(state, call_id);
        if let Some(d) = draining_delivery {
            Self::attach_draining_delivery(state, call_id, d);
        }
        let pool_key = self.release_h2_stream_lease(state, conn_id, call_id);
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http2")]
    fn on_h2_call_restart(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call: CallState,
        action: CallRestartAction,
    ) {
        let Some(call) = self.resume_returned_call(state, PoolConnRef::Tcp(conn_id), call) else {
            return;
        };
        let call_id = call.call_id;
        state.active_routes.remove(&call_id);
        let pool_key = self.release_h2_stream_lease(state, conn_id, call_id);
        self.apply_call_restart(state, call, action);
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http2")]
    fn release_h2_stream_lease(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        conn_id: u64,
        call_id: u64,
    ) -> Option<PoolKey> {
        let now = self.station.now();
        let (pool_key, lease) = {
            let live = state.live_tcp_conns.get_mut(&conn_id)?;
            (live.pool_key.clone(), live.h2_leases.remove(&call_id))
        };
        if let Some(lease) = lease
            && let Ok(Some(evicted)) = state.pool.release_mux_stream(lease, now)
        {
            self.close_evicted_conns(state, vec![evicted]);
        }
        Some(pool_key)
    }

    fn on_tcp_conn_exited(self: &Arc<Self>, state: &mut CoordinatorState<P>, conn_id: u64) {
        let Some(mut live) = state.live_tcp_conns.remove(&conn_id) else {
            return;
        };
        let pool_key = live.pool_key.clone();
        // Evict any idle H1 pool entry referencing this exited connection.
        let _ = state
            .pool
            .evict_stale_h1(&pool_key, |r| *r == PoolConnRef::Tcp(conn_id), |_| {});
        if let Some(permit) = live.connect_permit.take() {
            let _ = state.pool.abort_connect(permit);
        }
        if let Some(active) = live.h1_active.take() {
            let dirty = active.into_dirty_close(DirtyH1Reason::IoOrProtocolError);
            let _ = state.pool.close_dirty_h1(dirty);
        }
        #[cfg(feature = "http2")]
        {
            let now = self.station.now();
            for (_, lease) in live.h2_leases {
                let _ = state.pool.release_mux_stream(lease, now);
            }
            if let Some(mid) = live.mux_id.take() {
                let _ = state.pool.retire_mux(mid);
            }
        }
        // Phase 2 of detach handshake: now that `conn_id` is absent from `live_tcp_conns`, tell
        // the source to finish once all earlier queued dispatches have bounced cleanly.
        state.pending_finish_acks += 1;
        live.source.post(ConnEvent::Finish);
        if !state.stopping {
            self.wake_next_waiter(state, &pool_key);
        }
    }

    // ========================================================================
    // HTTP/3 / QUIC Source Management & Callbacks
    // ========================================================================

    #[cfg(feature = "http3")]
    fn ensure_quic_source(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
    ) -> Result<Arc<ClientQuicSource<P>>, io::Error> {
        if let Some(existing) = quic_source_ref(state, family) {
            return Ok(Arc::clone(existing));
        }
        let Some(io) = state.io.upgrade() else {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "AsyncIo unavailable",
            ));
        };
        let Some(lattice) = state.lattice.upgrade() else {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "ControlPlaneLattice unavailable",
            ));
        };
        let src = ClientQuicSource::bind_and_new(
            family,
            Arc::clone(&state.config),
            Arc::clone(&state.counters),
            &io,
            state.clock.clone(),
            Arc::downgrade(self),
            Arc::clone(&self.stop_source),
        )?;
        self.stop_source.add_component();
        if let Err(err) = lattice.add_upstream(src.clone()) {
            self.stop_source.component_done();
            return Err(io::Error::other(format!(
                "attach client QUIC source: {err}"
            )));
        }
        src.kick_start();
        match family {
            UdpFamily::V4 => state.h3_v4 = Some(Arc::clone(&src)),
            UdpFamily::V6 => state.h3_v6 = Some(Arc::clone(&src)),
        }
        Ok(src)
    }

    #[cfg(feature = "http3")]
    fn acquire_h3_for_call(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        pool_key: PoolKey,
        addrs: Vec<SocketAddr>,
        prepared: bool,
    ) {
        let family = UdpFamily::from_addr(addrs[0]);
        let now = self.station.now();
        let mut evicted = Vec::new();
        let mut needs_preparation = false;
        let outcome = state.pool.acquire_mux_stream_prepared(
            &pool_key,
            now,
            |conn| evicted.push(conn),
            |will_evict| {
                needs_preparation = will_evict && !prepared;
                !needs_preparation
            },
        );
        self.close_evicted_conns(state, evicted);
        if prepared
            && !matches!(outcome, MuxAcquireOutcome::ConnectNew(_))
            && let Some(ep) = quic_source_ref(state, family)
        {
            ep.post(QuicEvent::DiscardPreparation(call_id));
        }
        match outcome {
            MuxAcquireOutcome::Stream(lease) => {
                state.counters.inc_connections_reused();
                let boundary = prepared.then(|| state.pool.waiter_wake_boundary());
                self.dispatch_h3_on_lease(state, call_id, lease, addrs);
                if let Some(boundary) = boundary
                    && matches!(
                        Self::pool_wake_outcome(state, call_id),
                        PoolWakeOutcome::Released
                    )
                {
                    self.wake_waiters_before(state, &pool_key, boundary);
                }
            }
            MuxAcquireOutcome::ConnectNew(permit) => {
                self.start_quic_connect(state, call_id, permit, pool_key, addrs, prepared);
            }
            MuxAcquireOutcome::AtCapacity if needs_preparation => {
                let ep = match self.ensure_quic_source(state, family) {
                    Ok(ep) => ep,
                    Err(err) => {
                        self.handle_transport_failure(
                            state,
                            call_id,
                            RetryCallStage::Connect,
                            true,
                            TransportFailure::Connect,
                            NetError::Connect(err),
                        );
                        self.wake_next_waiter(state, &pool_key);
                        return;
                    }
                };
                let Some(pending) = state.pending_calls.get_mut(&call_id) else {
                    return;
                };
                pending.phase = PendingPhase::PreparingQuic {
                    family,
                    pool_key,
                    addrs,
                };
                ep.post(QuicEvent::PrepareConnect(call_id));
            }
            MuxAcquireOutcome::AtCapacity if prepared => {
                let boundary = state.pool.waiter_wake_boundary();
                self.enqueue_pool_waiter(state, call_id, pool_key.clone(), addrs);
                self.wake_waiters_before(state, &pool_key, boundary);
            }
            MuxAcquireOutcome::AtCapacity => {
                self.enqueue_pool_waiter(state, call_id, pool_key, addrs)
            }
            MuxAcquireOutcome::Refused => {
                self.finish_pending_call_error(state, call_id, NetError::PoolExhausted);
                if prepared {
                    self.wake_next_waiter(state, &pool_key);
                }
            }
        }
    }

    #[cfg(feature = "http3")]
    fn on_quic_connect_prepared(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        call_id: u64,
        result: Result<(), NetError>,
    ) {
        let Some(pending) = state.pending_calls.get_mut(&call_id) else {
            return;
        };
        if !matches!(pending.phase, PendingPhase::PreparingQuic { family: expected, .. } if expected == family)
        {
            return;
        }
        if pending.call.cancel_handle.is_canceled() {
            self.cancel_pending_call(state, call_id, NetError::Canceled);
            return;
        }
        if pending
            .call
            .deadline_at
            .is_some_and(|at| self.station.now() >= at)
        {
            self.cancel_pending_call(
                state,
                call_id,
                NetError::DeadlineExceeded(CallStage::Connect),
            );
            return;
        }
        let PendingPhase::PreparingQuic {
            pool_key, addrs, ..
        } = replace(&mut pending.phase, PendingPhase::Init)
        else {
            return;
        };
        let result = result.and_then(|()| {
            if quic_source_ref(state, family).is_some_and(|ep| !ep.is_closing()) {
                Ok(())
            } else {
                Err(NetError::Connect(io::Error::new(
                    io::ErrorKind::BrokenPipe,
                    "QUIC endpoint closed",
                )))
            }
        });
        if let Err(err) = result {
            self.handle_transport_failure(
                state,
                call_id,
                RetryCallStage::Connect,
                true,
                TransportFailure::Connect,
                err,
            );
            self.wake_next_waiter(state, &pool_key);
            return;
        }
        self.acquire_h3_for_call(state, call_id, pool_key, addrs, true);
    }

    #[cfg(feature = "http3")]
    fn start_quic_connect(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        permit: ConnectPermit,
        pool_key: PoolKey,
        addrs: Vec<SocketAddr>,
        prepared: bool,
    ) {
        let remote = addrs[0];
        let family = UdpFamily::from_addr(remote);
        let ep = match self.ensure_quic_source(state, family) {
            Ok(ep) => ep,
            Err(err) => {
                let _ = state.pool.abort_connect(permit);
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::Connect,
                    true,
                    TransportFailure::Connect,
                    NetError::Connect(err),
                );
                self.wake_next_waiter(state, &pool_key);
                return;
            }
        };
        let Some(pending) = state.pending_calls.remove(&call_id) else {
            if prepared {
                ep.post(QuicEvent::DiscardPreparation(call_id));
            }
            let _ = state.pool.abort_connect(permit);
            self.wake_next_waiter(state, &pool_key);
            return;
        };
        let sni_host = pending
            .call
            .request
            .authority
            .as_ref()
            .map(|authority| authority.host_unbracketed().to_owned())
            .unwrap_or_default();
        state
            .quic_pending_permits
            .insert(call_id, (family, pool_key, permit));
        state
            .active_routes
            .insert(call_id, ActiveRoute::Quic { family, addrs });
        ep.post(QuicEvent::ConnectAndStart {
            remote,
            sni_host,
            call: Box::new(pending.call),
            prepared,
        });
    }

    #[cfg(feature = "http3")]
    fn dispatch_h3_on_lease(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        lease: MuxStreamLease,
        addrs: Vec<SocketAddr>,
    ) {
        let now = self.station.now();
        let Some(PoolConnRef::Quic {
            family,
            quic_conn_id,
        }) = state.pool.mux_conn(lease.conn_id()).copied()
        else {
            let _ = state.pool.release_mux_stream(lease, now);
            self.finish_pending_call_error(
                state,
                call_id,
                NetError::PeerClosed(CallStage::SendHead),
            );
            return;
        };
        let Some(pending) = state.pending_calls.remove(&call_id) else {
            if let Ok(Some(evicted)) = state.pool.release_mux_stream(lease, now) {
                self.close_evicted_conns(state, vec![evicted]);
            }
            return;
        };
        let Some(ep) = quic_source_ref(state, family).cloned() else {
            if let Ok(Some(evicted)) = state.pool.release_mux_stream(lease, now) {
                self.close_evicted_conns(state, vec![evicted]);
            }
            self.finish_owned_call_error(state, pending.call, NetError::ClientStopped);
            return;
        };
        if let Some(live) = state.quic_conns.get_mut(&(family, quic_conn_id)) {
            live.leases.insert(call_id, lease);
        } else {
            let _ = state.pool.release_mux_stream(lease, now);
            state.pending_calls.insert(
                call_id,
                PendingCall {
                    call: pending.call,
                    phase: PendingPhase::Init,
                },
            );
            self.acquire_connection_for_call(state, call_id, addrs);
            return;
        }
        state
            .active_routes
            .insert(call_id, ActiveRoute::Quic { family, addrs });
        ep.post(QuicEvent::DispatchStream {
            quic_conn_id,
            call: Box::new(pending.call),
        });
    }

    #[cfg(feature = "http3")]
    fn on_quic_conn_activated(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        quic_conn_id: u64,
        call_id: u64,
        stream_opened: bool,
    ) {
        let now = self.station.now();
        let std::collections::btree_map::Entry::Occupied(pending) =
            state.quic_pending_permits.entry(call_id)
        else {
            return;
        };
        if pending.get().0 != family {
            return;
        }
        let (_, pool_key, permit) = pending.remove();
        let peer_max = state.config.pool.max_h3_streams_per_conn;
        let Ok(mux_id) = state.pool.activate_mux(
            permit,
            MuxProtocol::Http3,
            PoolConnRef::Quic {
                family,
                quic_conn_id,
            },
            peer_max,
            now,
        ) else {
            Self::mark_activation_refused(
                &mut state.active_routes,
                call_id,
                PoolConnRef::Quic {
                    family,
                    quic_conn_id,
                },
            );
            if let Some(ep) = quic_source_ref(state, family) {
                ep.post(QuicEvent::ActivationRefused {
                    quic_conn_id,
                    call_id,
                });
            }
            self.wake_next_waiter(state, &pool_key);
            return;
        };
        let mut leases = BTreeMap::new();
        if stream_opened && let Some(lease) = state.pool.acquire_lease_on_mux(mux_id, now) {
            leases.insert(call_id, lease);
        }
        state.quic_conns.insert(
            (family, quic_conn_id),
            LiveQuicConn {
                pool_key: pool_key.clone(),
                mux_id: Some(mux_id),
                leases,
            },
        );
        self.wake_next_waiter(state, &pool_key);
    }

    #[cfg(feature = "http3")]
    fn on_quic_connect_failed(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        _family: UdpFamily,
        call_id: u64,
        call: Option<Box<CallState>>,
        failure: Option<TransportFailure>,
        net_err: NetError,
    ) {
        state.active_routes.remove(&call_id);
        let pool_key = state
            .quic_pending_permits
            .remove(&call_id)
            .map(|(_, key, permit)| {
                let _ = state.pool.abort_connect(permit);
                key
            });
        if let Some(call_box) = call {
            if failure.is_some()
                && !state.stopping
                && !call_box.cancel_handle.is_canceled()
                && call_box
                    .deadline_at
                    .is_some_and(|at| self.station.now() >= at)
            {
                self.finish_owned_call_error(
                    state,
                    *call_box,
                    NetError::DeadlineExceeded(CallStage::Connect),
                );
            } else if let Some(tf) = failure {
                state.pending_calls.insert(
                    call_id,
                    PendingCall {
                        call: *call_box,
                        phase: PendingPhase::Init,
                    },
                );
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::Connect,
                    true,
                    tf,
                    net_err,
                );
            } else {
                self.finish_owned_call_error(state, *call_box, net_err);
            }
        } else {
            self.release_call_timers(state, call_id);
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http3")]
    fn on_quic_pre_wire_bounce(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        quic_conn_id: u64,
        call: CallState,
        retire: bool,
    ) {
        let Some(call) = self.resume_returned_call(
            state,
            PoolConnRef::Quic {
                family,
                quic_conn_id,
            },
            call,
        ) else {
            return;
        };
        let call_id = call.call_id;
        let (addrs, pool_key) = match state.active_routes.remove(&call_id) {
            Some(ActiveRoute::Quic {
                family: routed_family,
                addrs,
            }) if routed_family == family => {
                let key = self.release_quic_stream_lease(state, family, quic_conn_id, call_id);
                if retire {
                    self.on_quic_conn_retire(state, family, quic_conn_id);
                }
                (addrs, key)
            }
            _ => (Vec::new(), None),
        };

        if state.stopping {
            self.finish_owned_call_error(state, call, NetError::ClientStopped);
        } else if call.cancel_handle.is_canceled() {
            self.finish_owned_call_error(state, call, NetError::Canceled);
        } else if call.deadline_at.is_some_and(|d| self.station.now() >= d) {
            self.finish_owned_call_error(
                state,
                call,
                NetError::DeadlineExceeded(CallStage::SendHead),
            );
        } else {
            state.pending_calls.insert(
                call_id,
                PendingCall {
                    call,
                    phase: PendingPhase::Init,
                },
            );
            if addrs.is_empty() {
                self.begin_call_attempt(state, call_id);
            } else {
                self.acquire_connection_for_call(state, call_id, addrs);
            }
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http3")]
    fn on_quic_peer_max_streams(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        quic_conn_id: u64,
        peer_max: u32,
    ) {
        let info = state
            .quic_conns
            .get(&(family, quic_conn_id))
            .and_then(|live| Some((live.mux_id?, live.pool_key.clone(), live.leases.len())));
        if let Some((mux_id, pool_key, active_leases)) = info {
            let local_cap = state.config.pool.max_h3_streams_per_conn;
            let effective = peer_max.min(local_cap);
            state.pool.update_mux_peer_max_streams(mux_id, effective);
            if (effective as usize) > active_leases {
                self.wake_next_waiter(state, &pool_key);
            }
        }
    }

    #[cfg(feature = "http3")]
    fn on_quic_conn_retire(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        quic_conn_id: u64,
    ) {
        let retiring = state
            .quic_conns
            .get_mut(&(family, quic_conn_id))
            .and_then(|live| Some((live.mux_id.take()?, live.pool_key.clone())));
        if let Some((mid, key)) = retiring
            && let Some(evicted) = state.pool.retire_mux(mid)
        {
            self.close_evicted_conns(state, vec![evicted]);
            self.wake_next_waiter(state, &key);
        }
        if state
            .quic_conns
            .get(&(family, quic_conn_id))
            .is_some_and(|live| live.mux_id.is_none() && live.leases.is_empty())
        {
            state.quic_conns.remove(&(family, quic_conn_id));
        }
    }

    #[cfg(feature = "http3")]
    fn on_quic_call_done(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        quic_conn_id: u64,
        call_id: u64,
        draining_delivery: Option<Box<dyn ResponseDelivery>>,
    ) {
        state.active_routes.remove(&call_id);
        self.release_call_timers(state, call_id);
        if let Some(d) = draining_delivery {
            Self::attach_draining_delivery(state, call_id, d);
        }
        let pool_key = self.release_quic_stream_lease(state, family, quic_conn_id, call_id);
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http3")]
    fn on_quic_call_restart(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        quic_conn_id: u64,
        call: CallState,
        action: CallRestartAction,
    ) {
        let Some(call) = self.resume_returned_call(
            state,
            PoolConnRef::Quic {
                family,
                quic_conn_id,
            },
            call,
        ) else {
            return;
        };
        let call_id = call.call_id;
        state.active_routes.remove(&call_id);
        let pool_key = self.release_quic_stream_lease(state, family, quic_conn_id, call_id);
        self.apply_call_restart(state, call, action);
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http3")]
    fn on_quic_endpoint_exited(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
    ) {
        let ep = match family {
            UdpFamily::V4 => state.h3_v4.take(),
            UdpFamily::V6 => state.h3_v6.take(),
        };
        let preparing_calls: Vec<_> = state
            .pending_calls
            .iter()
            .filter_map(|(&id, pending)| match &pending.phase {
                PendingPhase::PreparingQuic {
                    family: preparing,
                    pool_key,
                    ..
                } if *preparing == family => Some((id, pool_key.clone())),
                _ => None,
            })
            .collect();
        let mut wake_keys = Vec::new();
        for (call_id, key) in preparing_calls {
            self.finish_pending_call_error(
                state,
                call_id,
                NetError::Connect(io::Error::new(
                    io::ErrorKind::BrokenPipe,
                    "QUIC endpoint closed",
                )),
            );
            wake_keys.push(key);
        }
        let now = self.station.now();

        let mut detached_calls: Vec<u64> = state
            .quic_pending_permits
            .iter()
            .filter_map(|(&cid, (f, _, _))| (*f == family).then_some(cid))
            .collect();
        for &cid in &detached_calls {
            if let Some((_, key, permit)) = state.quic_pending_permits.remove(&cid) {
                let _ = state.pool.abort_connect(permit);
                wake_keys.push(key);
            }
        }

        let conn_keys: Vec<(UdpFamily, u64)> = state
            .quic_conns
            .keys()
            .copied()
            .filter(|(f, _)| *f == family)
            .collect();
        for ck in conn_keys {
            if let Some(mut live) = state.quic_conns.remove(&ck) {
                for (_, lease) in live.leases {
                    let _ = state.pool.release_mux_stream(lease, now);
                }
                if let Some(mid) = live.mux_id.take() {
                    let _ = state.pool.retire_mux(mid);
                }
                wake_keys.push(live.pool_key);
            }
        }

        let route_ids: Vec<u64> = state
            .active_routes
            .iter()
            .filter_map(|(&cid, route)| match route {
                ActiveRoute::Quic { family: f, .. } if *f == family => Some(cid),
                ActiveRoute::ActivationRefused(PoolConnRef::Quic { family: f, .. })
                    if *f == family =>
                {
                    Some(cid)
                }
                _ => None,
            })
            .collect();
        for cid in route_ids {
            if ep.is_none()
                || !matches!(
                    state.active_routes.get(&cid),
                    Some(ActiveRoute::ActivationRefused(_))
                )
            {
                state.active_routes.remove(&cid);
            }
            detached_calls.push(cid);
        }

        detached_calls.sort_unstable();
        detached_calls.dedup();
        if let Some(ep) = ep {
            state.pending_finish_acks += 1;
            ep.post(QuicEvent::Finish(detached_calls));
        } else {
            for call_id in detached_calls {
                self.release_call_timers(state, call_id);
            }
        }
        if !state.stopping {
            for key in wake_keys {
                self.wake_next_waiter(state, &key);
            }
        }
    }

    #[cfg(feature = "http3")]
    fn release_quic_stream_lease(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        family: UdpFamily,
        quic_conn_id: u64,
        call_id: u64,
    ) -> Option<PoolKey> {
        let now = self.station.now();
        let (pool_key, lease, empty_retired) = {
            let live = state.quic_conns.get_mut(&(family, quic_conn_id))?;
            let lease = live.leases.remove(&call_id);
            let empty_retired = live.mux_id.is_none() && live.leases.is_empty();
            (live.pool_key.clone(), lease, empty_retired)
        };
        if empty_retired {
            state.quic_conns.remove(&(family, quic_conn_id));
        }
        if let Some(lease) = lease
            && let Ok(Some(evicted)) = state.pool.release_mux_stream(lease, now)
        {
            self.close_evicted_conns(state, vec![evicted]);
        }
        Some(pool_key)
    }

    // ========================================================================
    // Redirect, Retry, Cancel, Eviction, and Shutdown Helpers
    // ========================================================================

    fn apply_call_restart(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call: CallState,
        action: CallRestartAction,
    ) {
        if state.stopping {
            self.finish_owned_call_error(state, call, NetError::ClientStopped);
            return;
        }
        if call.cancel_handle.is_canceled() {
            self.finish_owned_call_error(state, call, NetError::Canceled);
            return;
        }
        if call.deadline_at.is_some_and(|d| self.station.now() >= d) {
            self.finish_owned_call_error(
                state,
                call,
                NetError::DeadlineExceeded(CallStage::ReceiveHead),
            );
            return;
        }
        let call_id = call.call_id;
        state.pending_calls.insert(
            call_id,
            PendingCall {
                call,
                phase: PendingPhase::Init,
            },
        );
        match action {
            CallRestartAction::Redirect {
                next_request,
                keep_body,
            } => self.apply_redirect_and_restart(state, call_id, next_request, keep_body),
            CallRestartAction::RetryAfterDelay(delay) => {
                self.schedule_call_retry(state, call_id, delay);
            }
            CallRestartAction::TransportFailure {
                stage,
                guaranteed_unprocessed,
                failure,
                net_err,
            } => {
                self.handle_transport_failure(
                    state,
                    call_id,
                    stage,
                    guaranteed_unprocessed,
                    failure,
                    net_err,
                );
            }
        }
    }

    fn apply_redirect_and_restart(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        next_request: RequestHead,
        keep_body: bool,
    ) {
        state.counters.inc_redirects_followed();
        if let Some(pending) = state.pending_calls.get_mut(&call_id) {
            let call = &mut pending.call;
            let same_origin = call.request.scheme == next_request.scheme
                && call.request.authority == next_request.authority;
            if !same_origin {
                call.options.explicit_addr = None;
            }
            call.request = next_request;
            if !keep_body {
                call.body = PieceChain::empty();
                call.body_replayable = true;
                call.outbound_rx = None;
                call.byte_budget = None;
                call.method = match call.method {
                    CommunicationMethod::ClientStream => CommunicationMethod::SingleResponse,
                    CommunicationMethod::Bidi => CommunicationMethod::ServerStream,
                    other => other,
                };
            }
            call.redirect_hops += 1;
            call.attempt = 1;
            call.interim_seen = 0;
            call.bytes_committed_to_wire = false;
            #[cfg(any(feature = "http2", feature = "http3"))]
            {
                call.deferred_recv_credit_bytes = 0;
            }
            pending.phase = PendingPhase::Init;
        }
        self.begin_call_attempt(state, call_id);
    }

    fn handle_transport_failure(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        stage: RetryCallStage,
        guaranteed_unprocessed: bool,
        failure: TransportFailure,
        net_err: NetError,
    ) {
        if state.stopping {
            self.finish_pending_call_error(state, call_id, NetError::ClientStopped);
            return;
        }
        let now = self.station.now();
        let action = {
            let Some(pending) = state.pending_calls.get_mut(&call_id) else {
                return;
            };
            let call = &mut pending.call;
            if call.cancel_handle.is_canceled() {
                self.finish_pending_call_error(state, call_id, NetError::Canceled);
                return;
            }
            if call.head_delivered {
                self.finish_pending_call_error(state, call_id, net_err);
                return;
            }
            let method = call.request.method.clone();
            let ctx = RetryContext {
                attempt: call.attempt,
                elapsed: now.saturating_duration_since(call.started_at),
                remaining_deadline: call.remaining_deadline(now),
                method: &method,
                is_idempotent_method: is_idempotent_method(&method),
                body_replayable: call.body_replayable,
                bytes_committed_to_wire: call.bytes_committed_to_wire,
                trigger: RetryTrigger::Transport {
                    stage,
                    guaranteed_unprocessed,
                    error: &failure,
                },
            };
            evaluate_retry(&state.config.retry_policy, &ctx, &mut call.request)
        };

        match action {
            RetryAction::DoNotRetry => self.finish_pending_call_error(state, call_id, net_err),
            RetryAction::RefusedNotReplayable => {
                self.finish_pending_call_error(state, call_id, NetError::RetryNotReplayable);
            }
            RetryAction::DeadlineExceeded => {
                self.finish_pending_call_error(state, call_id, NetError::DeadlineExceeded(stage));
            }
            RetryAction::Retry { delay } => self.schedule_call_retry(state, call_id, delay),
        }
    }

    fn schedule_call_retry(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        delay: Duration,
    ) {
        if !delay.is_zero()
            && !state
                .call_timers
                .get(&call_id)
                .is_some_and(|timers| timers.delayed_retry)
        {
            self.finish_pending_call_error(state, call_id, NetError::TimerCapacity);
            return;
        }
        let now = self.station.now();
        state.counters.inc_retries_attempted();
        let next_attempt = {
            let Some(pending) = state.pending_calls.get_mut(&call_id) else {
                return;
            };
            pending.call.attempt = pending.call.attempt.saturating_add(1);
            pending.call.interim_seen = 0;
            pending.call.bytes_committed_to_wire = false;
            pending.call.attempt
        };

        if delay.is_zero() {
            if let Some(pending) = state.pending_calls.get_mut(&call_id) {
                pending.phase = PendingPhase::Init;
            }
            self.begin_call_attempt(state, call_id);
            return;
        }

        let Some(fire_at) = now.checked_add(delay) else {
            self.finish_pending_call_error(
                state,
                call_id,
                NetError::DeadlineExceeded(CallStage::ReceiveHead),
            );
            return;
        };
        let Ok(timer) = self
            .station
            .arm_reserved(fire_at, |_| CoordEvent::RetryBackoffFired {
                call_id,
                attempt: next_attempt,
            })
        else {
            self.finish_pending_call_error(state, call_id, NetError::TimerCapacity);
            return;
        };
        if let Some(pending) = state.pending_calls.get_mut(&call_id) {
            pending.phase = PendingPhase::WaitingRetry {
                attempt: next_attempt,
                timer,
            };
        } else {
            self.station.cancel(timer);
        }
    }

    fn cancel_pending_call(
        self: &Arc<Self>,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        err: NetError,
    ) {
        let Some(pending) = state.pending_calls.remove(&call_id) else {
            return;
        };
        self.release_call_timers(state, call_id);
        pending.call.cancel_handle.cancel();
        let mut wake_key = None;

        match pending.phase {
            PendingPhase::Init => {}
            PendingPhase::ResolvingDns { dns_cancel, .. } => {
                dns_cancel.cancel();
            }
            PendingPhase::WaitingForPool {
                pool_key,
                waiter_id,
                ..
            } => {
                let _ = state.pool.cancel_waiter(waiter_id);
                wake_key = Some(pool_key);
            }
            #[cfg(feature = "http3")]
            PendingPhase::PreparingQuic {
                family, pool_key, ..
            } => {
                if let Some(ep) = quic_source_ref(state, family) {
                    ep.post(QuicEvent::DiscardPreparation(call_id));
                }
                wake_key = Some(pool_key);
            }
            PendingPhase::WaitingRetry { timer, .. } => {
                self.station.cancel(timer);
            }
        }

        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        self.deliver_terminal(
            state,
            call_id,
            pending.call.delivery,
            ClientResponseEvent::Error(err),
        );

        if let Some(key) = wake_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn finish_pending_call_error(
        &self,
        state: &mut CoordinatorState<P>,
        call_id: u64,
        err: NetError,
    ) {
        let Some(pending) = state.pending_calls.remove(&call_id) else {
            return;
        };
        if let PendingPhase::WaitingRetry { timer, .. } = pending.phase {
            self.station.cancel(timer);
        }
        self.finish_owned_call_error(state, pending.call, err);
    }

    fn finish_owned_call_error(
        &self,
        state: &mut CoordinatorState<P>,
        call: CallState,
        err: NetError,
    ) {
        let call_id = call.call_id;
        self.release_call_timers(state, call_id);
        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        self.deliver_terminal(
            state,
            call_id,
            call.delivery,
            ClientResponseEvent::Error(err),
        );
    }

    fn close_evicted_conns(
        &self,
        state: &mut CoordinatorState<P>,
        evicted: impl IntoIterator<Item = PoolConnRef>,
    ) {
        for conn_ref in evicted {
            match conn_ref {
                PoolConnRef::Tcp(conn_id) => {
                    if let Some(live) = state.live_tcp_conns.get(&conn_id) {
                        live.source.post(ConnEvent::Close);
                    }
                }
                #[cfg(feature = "http3")]
                PoolConnRef::Quic {
                    family,
                    quic_conn_id,
                } => {
                    state.quic_conns.remove(&(family, quic_conn_id));
                    if let Some(ep) = quic_source_ref(state, family) {
                        ep.post(QuicEvent::CloseConnection(quic_conn_id));
                    }
                }
            }
        }
    }

    fn on_stop(self: &Arc<Self>, state: &mut CoordinatorState<P>) {
        if state.stopping {
            return;
        }
        state.stopping = true;
        self.close_intake();

        // 1. Cancel all pending calls owned by the coordinator.
        let pending_ids: Vec<u64> = state.pending_calls.keys().copied().collect();
        for cid in pending_ids {
            self.cancel_pending_call(state, cid, NetError::ClientStopped);
        }

        // 2. Stop every live per-connection TCP source.
        for live in state.live_tcp_conns.values() {
            live.source.post(ConnEvent::Stop);
        }

        // 3. Stop every live QUIC UDP family source.
        #[cfg(feature = "http3")]
        {
            if let Some(ep) = state.h3_v4.as_ref() {
                ep.post(QuicEvent::Stop);
            }
            if let Some(ep) = state.h3_v6.as_ref() {
                ep.post(QuicEvent::Stop);
            }
        }

        // 4. Stop client-owned AsyncDnsResolver, if we created one.
        if let Some(owned_dns) = state.owned_dns.as_ref() {
            state.owned_dns_stopping = true;
            owned_dns.stop(DnsStoppedFrame::into_box(self));
        }
    }

    fn check_stop_complete(&self, state: &mut CoordinatorState<P>) {
        if !state.stopping || state.exited {
            return;
        }
        let quic_done = {
            #[cfg(feature = "http3")]
            {
                state.h3_v4.is_none() && state.h3_v6.is_none()
            }
            #[cfg(not(feature = "http3"))]
            {
                true
            }
        };
        if !state.pending_calls.is_empty()
            || !state.live_tcp_conns.is_empty()
            || !quic_done
            || state.pending_finish_acks > 0
            || state.owned_dns_stopping
            || self.intake.count() > 0
        {
            return;
        }
        for (_, mut d) in take(&mut state.draining_deliveries) {
            d.abort_on_stop();
        }
        for (_, timers) in take(&mut state.call_timers) {
            if let Some(timer) = timers.deadline {
                self.station.cancel(timer);
            }
        }
        state.reserved_timer_slots = 0;
        state.active_routes.clear();
        state.dns = None;
        state.owned_dns = None;
        state.exited = true;
        self.station.finish();
        if self.station.is_complete() {
            self.notify_stop_done();
        }
    }
}

#[cfg(feature = "http3")]
#[inline]
fn quic_source_ref<P: RetryPolicy>(
    state: &CoordinatorState<P>,
    family: UdpFamily,
) -> Option<&Arc<ClientQuicSource<P>>> {
    match family {
        UdpFamily::V4 => state.h3_v4.as_ref(),
        UdpFamily::V6 => state.h3_v6.as_ref(),
    }
}

fn pending_stage_of(pending: &PendingCall) -> CallStage {
    match pending.phase {
        PendingPhase::Init | PendingPhase::ResolvingDns { .. } => CallStage::ResolveDns,
        PendingPhase::WaitingForPool { .. } => CallStage::Connect,
        #[cfg(feature = "http3")]
        PendingPhase::PreparingQuic { .. } => CallStage::Connect,
        PendingPhase::WaitingRetry { .. } => CallStage::ReceiveHead,
    }
}

// ============================================================================
// Public `EuhedralHttpClient<P>` Handle
// ============================================================================

struct ClientInner<P: RetryPolicy> {
    coordinator: Arc<ClientCoordinator<P>>,
    stop_source: Arc<ClientStopSource>,
    cancel_sink: Arc<dyn FrameSink>,
}

impl<P: RetryPolicy> Drop for ClientInner<P> {
    fn drop(&mut self) {
        self.coordinator.close_intake();
        if self.stop_source.begin_stop() {
            self.coordinator.post(CoordEvent::Stop);
            self.stop_source.component_done();
        }
        self.stop_source.mark_handle_dropped();
    }
}

/// Multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 lattice client parameterized over a caller-supplied
/// [`RetryPolicy`] (defaulting to [`NoRetryPolicy`]).
///
/// Supports all four [`CommunicationMethod`] shapes (`unary`, `client_stream`, `server_stream`,
/// `bidi_stream`) plus direct [`LatticeSource`] response integration (`server_stream_source`,
/// `bidi_stream_source`), with caller-configured connection pooling (`CleanH1Conn` typestate),
/// non-blocking DNS (`AsyncDnsResolver`), redirect sanitization, range validation, incremental
/// piece delivery, and instant cancellation. Thread safe (`Send + Sync`, cheap to clone).
#[derive(Clone)]
pub struct EuhedralHttpClient<P: RetryPolicy = NoRetryPolicy> {
    inner: Arc<ClientInner<P>>,
}

impl<P: RetryPolicy> EuhedralHttpClient<P> {
    /// The link for a streaming call's connection readout, or `None` when the call can only run
    /// on HTTP/3.
    fn conn_info_link_for(&self, options: &CallOptions) -> Option<Arc<ConnInfoLink>> {
        let alpn = options
            .alpn_preference
            .unwrap_or(self.inner.coordinator.default_alpn);
        (alpn != AlpnPreference::Http3Only).then(ConnInfoLink::for_call)
    }

    /// Validates `config`, creates the client coordinator, stop source, and optional owned
    /// [`AsyncDnsResolver`], and attaches them to `lattice`.
    ///
    /// `io` must already be attached to `lattice` by the caller. Call deadlines, retry back-off,
    /// and QUIC timers read `clock`: pass [`Clock::wall`] unless a test steps time.
    pub fn start(
        config: ClientConfig<P>,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
    ) -> Result<Self, io::Error> {
        config
            .validate()
            .map_err(|err: ClientConfigError| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        if config
            .read_timeout
            .is_some_and(|duration| clock.now().checked_add(duration).is_none())
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                ClientConfigError::ReadTimeoutOutOfRange,
            ));
        }

        let pool = ConnectionPool::new(config.pool)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        let timeouts = match config.max_call_timers {
            Some(limit) => Timeouts::with_capacity(limit).map_err(io::Error::other)?,
            None => Timeouts::new(),
        };
        let stop_source = ClientStopSource::new();
        let cancel_sink = stop_source.cancel_sink();

        let (dns, owned_dns): (Option<Arc<dyn DnsResolver>>, Option<AsyncDnsResolver>) =
            if let Some(ext) = config.dns_resolver.clone() {
                (Some(ext), None)
            } else if let Some(dns_cfg) = config.dns_config.clone() {
                let resolver = AsyncDnsResolver::start(lattice, io, clock.clone(), dns_cfg)
                    .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;
                let dyn_res: Arc<dyn DnsResolver> = Arc::new(resolver.clone());
                (Some(dyn_res), Some(resolver))
            } else {
                (None, None)
            };

        if lattice.add_upstream(stop_source.clone()).is_err() {
            if let Some(resolver) = owned_dns {
                drop(resolver);
            }
            return Err(io::Error::other(
                "failed to attach HTTP client stop source to lattice",
            ));
        }

        let counters = Arc::new(ClientCounters::new());
        let shared_config = Arc::new(config);
        let coordinator = ClientCoordinator::new(
            shared_config,
            counters,
            Arc::downgrade(lattice),
            Arc::downgrade(io),
            clock,
            dns,
            owned_dns,
            pool,
            Arc::clone(&stop_source),
            timeouts,
        );

        if lattice.add_upstream(coordinator.clone()).is_err() {
            stop_source.complete();
            return Err(io::Error::other(
                "failed to attach HTTP client coordinator to lattice",
            ));
        }

        Ok(Self {
            inner: Arc::new(ClientInner {
                coordinator,
                stop_source,
                cancel_sink,
            }),
        })
    }

    /// Returns the client's shared lock-free telemetry counters.
    #[inline]
    pub fn counters(&self) -> &Arc<ClientCounters> {
        &self.inner.coordinator.counters
    }

    /// Returns `true` once [`stop`](Self::stop) has been called.
    #[inline]
    pub fn is_stopped(&self) -> bool {
        self.inner.stop_source.is_stopped()
    }

    /// Stops intake, cancels all active calls and connections, stops any client-owned
    /// `AsyncDnsResolver`, and delivers `stopped` once every `AsyncIo` operation has reaped and
    /// every client source has drained (`ES-6`).
    ///
    /// Idempotent: calling `stop` multiple times (including after stop has already completed)
    /// delivers each `stopped` frame cleanly without hanging.
    pub fn stop(&self, stopped: FrameBox) {
        self.inner.coordinator.close_intake();
        self.inner.stop_source.register_stop_waiter(stopped);
        if self.inner.stop_source.begin_stop() {
            self.inner.coordinator.post(CoordEvent::Stop);
            self.inner.stop_source.component_done();
        }
    }

    /// Executes a unary request-response call (`CommunicationMethod::SingleResponse`), delivering
    /// response headers, incremental body [`PieceChain`] chunks, and optional trailers (or a
    /// terminal [`NetError`]) to `handler` on lattice worker frames.
    ///
    /// Returns a [`CancelHandle`] that aborts in-flight DNS lookup, connection acquisition,
    /// backoff timers, or stream execution immediately when canceled. If [`stop`](Self::stop) has
    /// already been called, returns `Err(Refused)` carrying `(request, body, options, handler)`
    /// untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, body, options, and handler by value"
    )]
    pub fn unary<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>> {
        self.start_non_client_stream(
            CommunicationMethod::SingleResponse,
            request,
            body,
            options,
            handler,
        )
    }

    /// Executes a server-streaming call (`CommunicationMethod::ServerStream`), sending `request`
    /// and `body` once and streaming incremental response [`PieceChain`] chunks and optional
    /// trailers to `handler`.
    ///
    /// Returns a [`CancelHandle`] for mid-stream cancellation, or `Err(Refused)` carrying
    /// `(request, body, options, handler)` untouched if [`stop`](Self::stop) has been called.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, body, options, and handler by value"
    )]
    pub fn server_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>> {
        self.start_non_client_stream(
            CommunicationMethod::ServerStream,
            request,
            body,
            options,
            handler,
        )
    }

    /// Executes a client-streaming call (`CommunicationMethod::ClientStream`), returning a
    /// non-blocking [`ClientStreamHandle`] for streaming request [`PieceChain`] chunks and
    /// optional trailers while delivering the server's response to `handler`.
    ///
    /// Streaming request bodies are non-replayable across transport retries. If
    /// [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, options, handler)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, options, and handler by value"
    )]
    pub fn client_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>> {
        self.start_client_stream(CommunicationMethod::ClientStream, request, options, handler)
    }

    /// Executes a full-duplex bidirectional streaming call (`CommunicationMethod::Bidi`),
    /// returning a [`ClientStreamHandle`] for outbound request [`PieceChain`] chunks and trailers
    /// while concurrently delivering inbound response chunks and trailers to `handler`.
    ///
    /// Streaming request bodies are non-replayable across transport retries. If
    /// [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, options, handler)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, options, and handler by value"
    )]
    pub fn bidi_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>> {
        self.start_client_stream(CommunicationMethod::Bidi, request, options, handler)
    }

    /// Executes a demand-driven server-streaming call, returning both a [`CancelHandle`] and an
    /// `Arc<ClientResponseSource>` (`LatticeSource`) whose downstream `request(demand)` governs
    /// delivery of response events through `handler` and replenishes HTTP/2 and HTTP/3 receive
    /// flow-control credit as emitted frames finish.
    ///
    /// If [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, body, options, handler)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        clippy::type_complexity,
        reason = "refusal contract returns untouched caller request, body, options, and handler by value"
    )]
    pub fn server_stream_source<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<
        (CancelHandle, Arc<ClientResponseSource>),
        Refused<(RequestHead, PieceChain, CallOptions, R)>,
    > {
        let Some(_intake_guard) = self.inner.coordinator.try_enter_intake() else {
            return Err(Refused::new(
                RefuseReason::Closed,
                (request, body, options, handler),
            ));
        };
        let call_id = self
            .inner
            .coordinator
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4753_5243_0001);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            coordinator: Arc::downgrade(&self.inner.coordinator),
            call_id,
        });
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            None,
            Some(Arc::clone(&wake)),
            Some(Arc::clone(&self.inner.cancel_sink)),
        );
        let source = ClientResponseSource::with_wake(
            token,
            self.inner.coordinator.source_queue_capacity,
            Some(wake),
        );
        let delivery = source_handler_delivery(
            handler,
            call_hash,
            kill_switch,
            cancel_handle.clone(),
            Arc::clone(&source),
        );
        self.inner
            .coordinator
            .post(CoordEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method: CommunicationMethod::ServerStream,
                request,
                body,
                options,
                cancel_handle: cancel_handle.clone(),
                outbound_rx: None,
                byte_budget: None,
                conn_info: None,
                delivery,
            })));
        Ok((cancel_handle, source))
    }

    /// Executes a demand-driven full-duplex bidirectional streaming call, returning both a
    /// [`ClientStreamHandle`] for outbound request chunks/trailers and an
    /// `Arc<ClientResponseSource>` (`LatticeSource`) emitting [`super::ClientResponseFrame`]s whose
    /// completion replenishes HTTP/2 and HTTP/3 receive flow-control credit.
    ///
    /// If [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, options)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        clippy::type_complexity,
        reason = "refusal contract returns untouched caller request and options by value"
    )]
    pub fn bidi_stream_source(
        &self,
        request: RequestHead,
        options: CallOptions,
    ) -> Result<(ClientStreamHandle, Arc<ClientResponseSource>), Refused<(RequestHead, CallOptions)>>
    {
        self.start_bidi_source(request, options, None)
            .map_err(|refused| {
                let (request, options, _) = refused.payload;
                Refused::new(refused.reason, (request, options))
            })
    }

    /// Like [`bidi_stream_source`](Self::bidi_stream_source), attaching `state` to the call.
    ///
    /// Every [`super::ClientResponseFrame`] of the call reaches the value through
    /// [`with_state`](super::ClientResponseFrame::with_state). It is dropped after the call's last
    /// frame, however the call ends. Retries and redirects keep the same value. A refusal returns
    /// `state` untouched.
    #[allow(
        clippy::result_large_err,
        clippy::type_complexity,
        reason = "refusal contract returns untouched caller inputs by value"
    )]
    pub fn bidi_stream_source_with_state(
        &self,
        request: RequestHead,
        options: CallOptions,
        state: StreamState,
    ) -> Result<
        (ClientStreamHandle, Arc<ClientResponseSource>),
        Refused<(RequestHead, CallOptions, StreamState)>,
    > {
        self.start_bidi_source(request, options, Some(state))
            .map_err(|refused| {
                let (request, options, state) = refused.payload;
                Refused::new(
                    refused.reason,
                    (request, options, state.expect("state was supplied")),
                )
            })
    }

    #[allow(
        clippy::result_large_err,
        clippy::type_complexity,
        reason = "refusal contract returns untouched caller inputs by value"
    )]
    fn start_bidi_source(
        &self,
        request: RequestHead,
        options: CallOptions,
        state: Option<StreamState>,
    ) -> Result<
        (ClientStreamHandle, Arc<ClientResponseSource>),
        Refused<(RequestHead, CallOptions, Option<StreamState>)>,
    > {
        let Some(_intake_guard) = self.inner.coordinator.try_enter_intake() else {
            return Err(Refused::new(
                RefuseReason::Closed,
                (request, options, state),
            ));
        };
        let call_id = self
            .inner
            .coordinator
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4742_4944_0002);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            coordinator: Arc::downgrade(&self.inner.coordinator),
            call_id,
        });
        let cancel_handle = CancelHandle::with_control(
            token,
            kill_switch,
            None,
            Some(Arc::clone(&wake)),
            Some(Arc::clone(&self.inner.cancel_sink)),
        );
        let byte_cap = options
            .stream_max_pending_send_bytes
            .unwrap_or(self.inner.coordinator.max_pending_send_bytes)
            .max(1);
        let (_, outbound_q_producer, outbound_q_consumer) =
            MpscQueue::<OutboundCmd>::with_pool_and_handles(64, 4);
        let budget = Arc::new(PendingByteBudget::new(
            byte_cap,
            Some(Arc::clone(&self.inner.cancel_sink)),
        ));
        let conn_info = self.conn_info_link_for(&options);
        let stream_handle = ClientStreamHandle::with_byte_budget(
            token,
            outbound_q_producer,
            cancel_handle.clone(),
            Some(Arc::clone(&wake)),
            Arc::clone(&budget),
        )
        .with_conn_info_link(conn_info.clone());
        let source = ClientResponseSource::with_wake(
            token,
            self.inner.coordinator.source_queue_capacity,
            Some(wake),
        );
        let delivery = raw_source_delivery(
            call_hash,
            Arc::clone(&source),
            state.map(StreamState::into_slot),
        );
        self.inner
            .coordinator
            .post(CoordEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method: CommunicationMethod::Bidi,
                request,
                body: PieceChain::empty(),
                options,
                cancel_handle,
                outbound_rx: Some(outbound_q_consumer),
                byte_budget: Some(budget),
                conn_info,
                delivery,
            })));
        Ok((stream_handle, source))
    }

    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller inputs by value"
    )]
    fn start_non_client_stream<R: ClientResponseHandler>(
        &self,
        method: CommunicationMethod,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>> {
        let Some(_intake_guard) = self.inner.coordinator.try_enter_intake() else {
            return Err(Refused::new(
                RefuseReason::Closed,
                (request, body, options, handler),
            ));
        };
        let call_id = self
            .inner
            .coordinator
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4755_4E41_5259);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            coordinator: Arc::downgrade(&self.inner.coordinator),
            call_id,
        });
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            None,
            Some(wake),
            Some(Arc::clone(&self.inner.cancel_sink)),
        );
        let delivery = direct_delivery(handler, call_hash, kill_switch, cancel_handle.clone());
        self.inner
            .coordinator
            .post(CoordEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method,
                request,
                body,
                options,
                cancel_handle: cancel_handle.clone(),
                outbound_rx: None,
                byte_budget: None,
                conn_info: None,
                delivery,
            })));
        Ok(cancel_handle)
    }

    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller inputs by value"
    )]
    fn start_client_stream<R: ClientResponseHandler>(
        &self,
        method: CommunicationMethod,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>> {
        let Some(_intake_guard) = self.inner.coordinator.try_enter_intake() else {
            return Err(Refused::new(
                RefuseReason::Closed,
                (request, options, handler),
            ));
        };
        let call_id = self
            .inner
            .coordinator
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4753_5452_4541);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            coordinator: Arc::downgrade(&self.inner.coordinator),
            call_id,
        });
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            None,
            Some(Arc::clone(&wake)),
            Some(Arc::clone(&self.inner.cancel_sink)),
        );
        let byte_cap = options
            .stream_max_pending_send_bytes
            .unwrap_or(self.inner.coordinator.max_pending_send_bytes)
            .max(1);
        let (_, outbound_q_producer, outbound_q_consumer) =
            MpscQueue::<OutboundCmd>::with_pool_and_handles(64, 4);
        let budget = Arc::new(PendingByteBudget::new(
            byte_cap,
            Some(Arc::clone(&self.inner.cancel_sink)),
        ));
        let conn_info = self.conn_info_link_for(&options);
        let stream_handle = ClientStreamHandle::with_byte_budget(
            token,
            outbound_q_producer,
            cancel_handle.clone(),
            Some(wake),
            Arc::clone(&budget),
        )
        .with_conn_info_link(conn_info.clone());
        let delivery = direct_delivery(handler, call_hash, kill_switch, cancel_handle.clone());
        self.inner
            .coordinator
            .post(CoordEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method,
                request,
                body: PieceChain::empty(),
                options,
                cancel_handle,
                outbound_rx: Some(outbound_q_consumer),
                byte_budget: Some(budget),
                conn_info,
                delivery,
            })));
        Ok(stream_handle)
    }
}

impl<P: RetryPolicy> fmt::Debug for EuhedralHttpClient<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EuhedralHttpClient")
            .field("stopped", &self.is_stopped())
            .field("counters", &self.inner.coordinator.counters)
            .finish()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/client/coordinator.rs"]
mod tests;
