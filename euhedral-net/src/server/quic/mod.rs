//! QUIC / HTTP/3 endpoint `LatticeSource` (`QuicEndpointSource<H>`) wrapping
//! [`H3EndpointCore`] over `AsyncIo` UDP sockets with GRO receive splitting, GSO batch send with
//! automatic `UdpGsoRejected` fallback, demand-driven `RecvStream` credit, and a single shared
//! endpoint timer multiplexed via `IndexedHeap<Instant>`.

mod endpoint;
mod events;
mod response;
mod scheduler;
mod shutdown;
mod timers;
mod udp;
mod udp_frames;

use super::{HttpServerConfig, HttpServerCounters, StopBarrier, StopPolicy};
use crate::frame::{
    CancelHandle, CommunicationMethod, ControlEvent, DrainHandle, HttpFrame, HttpService,
    OutboundCmd, PeerEofHandle, ShardWake, StreamCredit, StreamSourceHandle, StreamToken,
    StreamTxBudget,
};
use crate::message::RequestHead;
use crate::piece::PieceChain;
use crate::proto::h3::{H3EndpointCore, H3EndpointEvent, H3Transmit};
use crate::station::ReadyQueue;
use crate::stream_state::StateSlot;
use crate::timeouts::{Timeouts, Timer};
use crate::tls::TlsServerConfig;
use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{DownstreamSlot, FrameSink, KeySlot, SourceCell};
use euhedral_core::impls::FrameManager;
use euhedral_data_structures::queues::{Consumer, Multi, Producer, Single};
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{AsyncIo, OpId, OwnedSock, UdpCapabilities, UdpRecvDone, UdpSendDone};
use quinn_proto::ConnectionHandle;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::Instant;

const UDP_RECV_BUF_BYTES: usize = 64 * 1024;

#[derive(Debug)]
struct QuicWakeImpl {
    events_pending: Arc<AtomicU64>,
}

impl ShardWake for QuicWakeImpl {
    #[inline]
    fn wake(&self) {
        self.events_pending.fetch_add(1, Ordering::Release);
    }
}

pub(crate) enum QuicControl {
    Start,
    ReloadTls(Arc<TlsServerConfig>),
    DrainOrStop(StopPolicy),
    EscalateNow,
    UdpRecvDone(UdpRecvDone),
    UdpSendDone { send_id: u64, done: UdpSendDone },
}

/// A timeout of the endpoint; the number is the generation the endpoint armed it with.
#[derive(Clone, Copy)]
enum QuicTimer {
    Endpoint(u64),
    GoAwayGrace(u64),
    DrainLimit(u64),
}

// ============================================================================
// Per-Stream & Endpoint State
// ============================================================================

struct H3ActiveStream {
    token: StreamToken,
    handle: ConnectionHandle,
    stream_id: u64,
    method: CommunicationMethod,
    ordered: bool,
    stream_id_hash: u64,
    max_body_bytes: Option<usize>,
    body_bytes_seen: usize,
    request_head: Option<RequestHead>,
    buffered_body: PieceChain,
    buffered_trailers: Option<crate::message::HeaderList>,
    request_ended: bool,
    response_head_sent: bool,
    response_done: bool,
    close_after_response: bool,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    drain_handle: DrainHandle,
    peer_eof_handle: PeerEofHandle,
    tx_budget: Option<Arc<StreamTxBudget>>,
    pending_h3_credits: VecDeque<(u64, usize)>,
    responder_state: Arc<AtomicU8>,
    credit: Option<Arc<StreamCredit>>,
    subgraph_source: Option<Arc<StreamSourceHandle>>,
    stream_state: Option<Arc<StateSlot>>,
}

impl H3ActiveStream {
    #[inline]
    fn close_tx_budget(&mut self) {
        self.pending_h3_credits.clear();
        if let Some(budget) = &self.tx_budget {
            budget.close();
        }
    }
}

struct H3StreamDispatch {
    token: StreamToken,
    method: CommunicationMethod,
    ordered: bool,
    stream_id_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    drain_handle: DrainHandle,
    peer_eof_handle: PeerEofHandle,
    tx_budget: Option<Arc<StreamTxBudget>>,
    responder_state: Arc<AtomicU8>,
    credit: Option<Arc<StreamCredit>>,
    subgraph_source: Option<Arc<StreamSourceHandle>>,
    stream_state: Option<Arc<StateSlot>>,
}

fn clone_h3_dispatch(s: &H3ActiveStream) -> H3StreamDispatch {
    H3StreamDispatch {
        token: s.token,
        method: s.method,
        ordered: s.ordered,
        stream_id_hash: s.stream_id_hash,
        kill_switch: Arc::clone(&s.kill_switch),
        cancel_handle: s.cancel_handle.clone(),
        drain_handle: s.drain_handle.clone(),
        peer_eof_handle: s.peer_eof_handle.clone(),
        tx_budget: s.tx_budget.clone(),
        responder_state: Arc::clone(&s.responder_state),
        credit: s.credit.clone(),
        subgraph_source: s.subgraph_source.clone(),
        stream_state: s.stream_state.clone(),
    }
}

struct PendingUdpSend {
    op_id: OpId,
    transmit: H3Transmit,
}

struct LiveConn {
    first_gen: u32,
    closed: bool,
}

struct QuicState<H: HttpService> {
    config: Arc<HttpServerConfig>,
    service: Option<H>,
    io: Weak<AsyncIo>,
    clock: Clock,
    timeouts: Timeouts<QuicTimer>,
    counters: Arc<HttpServerCounters>,
    control_rx: Consumer<QuicControl, Single>,
    frame_control_rx: Consumer<ControlEvent, Single>,
    outbound_rx: Consumer<OutboundCmd, Single>,
    core: H3EndpointCore,
    udp_sock: Option<OwnedSock>,
    udp_caps: UdpCapabilities,
    gso_disabled: bool,
    recv_op: Option<OpId>,
    pending_sends: BTreeMap<u64, PendingUdpSend>,
    next_send_id: u64,
    /// The deadline and generation of the armed endpoint timeout.
    quic_timer: Option<(Instant, Timer)>,
    goaway_grace: Option<u64>,
    drain_limit: Option<u64>,
    streams: BTreeMap<(usize, u64), H3ActiveStream>,
    token_to_stream: HashMap<StreamToken, (usize, u64)>,
    /// Live connections by handle: the first stream generation of the connection and whether a
    /// service already closed it. Handles are reused, so a token older than the generation is stale.
    live_conns: HashMap<usize, LiveConn>,
    has_pending_tx_credits: bool,
    next_stream_gen: u32,
    frame_manager: FrameManager<(), HttpFrame<H>>,
    events_scratch: Vec<H3EndpointEvent>,
    transmits_scratch: Vec<H3Transmit>,
    rng_seed: u64,
    stop_policy: Option<StopPolicy>,
    goaway_phase2_sent: bool,
    escalated: bool,
    closing_udp: bool,
    completed: bool,
}

impl<H: HttpService> QuicState<H> {
    fn now(&self) -> Instant {
        self.clock.now()
    }

    fn next_rng(&mut self) -> u64 {
        self.rng_seed = mix_with_zero_check(self.rng_seed.wrapping_add(0x9E37_79B9_7F4A_7C15));
        self.rng_seed
    }

    fn in_flight_ops(&self) -> usize {
        usize::from(self.recv_op.is_some()) + self.pending_sends.len()
    }
}

struct QuicKeyFrame<H: HttpService> {
    owner: Weak<QuicEndpointSource<H>>,
}

impl<H: HttpService> QuicKeyFrame<H> {
    fn new(owner: Weak<QuicEndpointSource<H>>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(owner.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { owner })
    }
}

impl<H: HttpService> Frame for QuicKeyFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(owner) = self.owner.upgrade() {
            owner.pump();
        }
        Ok(())
    }

    fn recycle(frame: TypedFrame<Self>) {
        if let Some(owner) = frame.owner.upgrade() {
            owner.key.home(frame);
        }
    }
}

impl<H: HttpService> Drop for QuicKeyFrame<H> {
    fn drop(&mut self) {
        if let Some(owner) = self.owner.upgrade() {
            owner
                .key
                .home_replacement(QuicKeyFrame::new(self.owner.clone()), |k| {
                    k.owner = Weak::new()
                });
        }
    }
}

pub(crate) struct QuicEndpointSource<H: HttpService> {
    downstream: DownstreamSlot,
    ready: Arc<ReadyQueue>,
    ready_sink: Arc<dyn FrameSink>,
    events_pending: Arc<AtomicU64>,
    frame_seed: AtomicU64,
    key: KeySlot<QuicKeyFrame<H>>,
    control_tx: Producer<QuicControl, Multi>,
    frame_control_tx: Producer<ControlEvent, Multi>,
    outbound_tx: Producer<OutboundCmd, Multi>,
    wake: Arc<dyn ShardWake>,
    /// Whether a timeout is armed in `state`; a visit to an idle endpoint with none reads only.
    timer_armed: AtomicBool,
    barrier: Arc<StopBarrier>,
    intake_notified: AtomicBool,
    barrier_notified: AtomicBool,
    state: SourceCell<QuicState<H>>,
}

#[cfg(test)]
#[path = "../../../tests/unit/server/quic.rs"]
mod tests;
