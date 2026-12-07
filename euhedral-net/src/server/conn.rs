//! TCP connection shard (`ConnGroupSource<H>`) driving HTTP/1.1, HTTP/2 (`h2` and `h2c`),
//! userspace TLS 1.2/1.3, and race-free Linux kTLS (`SOL_TLS`) cutover on a single-writer
//! `SourceCell` with zero hot-path locks.

use std::collections::{BTreeMap, VecDeque};
use std::io;
use std::mem::take;
#[cfg(feature = "http2")]
use std::num::NonZeroU32;
use std::num::NonZeroUsize;
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::FrameManager;
use euhedral_data_structures::collections::Slab;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, QueuedBatch, Single};
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{
    AsyncIo, Cancelled, IoBuf, IoDone, IoDoneVectored, IoFrame, LimitPassed, OpId, OpOptions,
    OwnedSock, RawSock, VectoredBuf,
};
#[cfg(feature = "tls")]
use euhedral_io::{KtlsSock, TlsRecordType, TlsRecvDone};

use crate::error::{
    ErrorReply, ErrorReplyContext, ServerErrorOrigin, StreamAbortReason, invoke_error_formatter,
};
use crate::frame::{
    CancelHandle, CommunicationMethod, ControlEvent, DrainHandle, HttpFrame, HttpFrameDispatch,
    HttpService, OutboundCmd, PeerEofHandle, RouteDecision, ServerInbound, ServerResponder,
    ShardWake, StreamCredit, StreamSourceHandle, StreamToken, StreamTxBudget, checkout_http_frame,
};
use crate::message::{KnownHeader, RequestHead, ResponseHead, Version};
use crate::piece::{Piece, PieceChain};
use crate::proto::h1::{H1ParseError, H1RequestEvent, H1ServerConn, RequestBodyFraming};
#[cfg(feature = "http2")]
use crate::proto::h2::frame::{CLIENT_PREFACE, H2ErrorCode};
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Conn, H2Event, H2Role};
use crate::timeouts::Timeouts;
#[cfg(feature = "tls")]
use crate::tls::{
    AlpnProtocol, CLOSE_NOTIFY_ALERT, CutoverOutcome, KtlsRecordAction, TlsDriver, TlsPhase,
    TlsServerConfig, UNEXPECTED_MESSAGE_ALERT,
};

use super::{HttpServerConfig, HttpServerCounters, StopBarrier, StopPolicy};

#[cfg(unix)]
#[inline]
fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_fd()
}

#[cfg(windows)]
#[inline]
fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_socket()
}

/// Lock-free wake hook notifying a [`ConnGroupSource`] that control or outbound work arrived.
#[derive(Debug)]
struct ShardWakeImpl {
    events_pending: Arc<AtomicU64>,
}

impl ShardWake for ShardWakeImpl {
    #[inline]
    fn wake(&self) {
        self.events_pending.fetch_add(1, Ordering::Release);
    }
}

/// Non-refusable internal control events pushed to a TCP shard's `ControlInbox`.
pub(crate) enum ShardControl {
    AcceptSocket(OwnedSock),
    #[cfg(feature = "tls")]
    ReloadTls(Arc<TlsServerConfig>),
    DrainOrStop(StopPolicy),
    EscalateNow,
    RecvDone {
        conn_slot: usize,
        conn_gen: u32,
        done: IoDone,
    },
    SendDone {
        conn_slot: usize,
        conn_gen: u32,
        done: Box<IoDoneVectored>,
    },
    #[cfg(feature = "tls")]
    RecvTlsDone {
        conn_slot: usize,
        conn_gen: u32,
        done: TlsRecvDone,
    },
    #[cfg(feature = "tls")]
    SendControlDone {
        conn_slot: usize,
        conn_gen: u32,
        done: IoDone,
    },
}

// ============================================================================
// Zero-closure IoFrame adapters & timer frames
// ============================================================================

struct ConnRecvIoFrame<H: HttpService> {
    owner: Arc<ConnGroupSource<H>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<IoDone>,
    delivered: bool,
}

impl<H: HttpService> ConnRecvIoFrame<H> {
    fn new(owner: &Arc<ConnGroupSource<H>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_5245_4356);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(io::ErrorKind::BrokenPipe, "recv abandoned")),
        });
        self.owner.post_control(ShardControl::RecvDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done,
        });
    }
}

impl<H: HttpService> IoFrame<IoDone> for ConnRecvIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for ConnRecvIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for ConnRecvIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

struct ConnSendVecIoFrame<H: HttpService> {
    owner: Arc<ConnGroupSource<H>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<IoDoneVectored>,
    delivered: bool,
}

impl<H: HttpService> ConnSendVecIoFrame<H> {
    fn new(owner: &Arc<ConnGroupSource<H>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_5345_4E44);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDoneVectored {
            buf: VectoredBuf::new(),
            result: Err(io::Error::new(io::ErrorKind::BrokenPipe, "send abandoned")),
        });
        self.owner.post_control(ShardControl::SendDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done: Box::new(done),
        });
    }
}

impl<H: HttpService> IoFrame<IoDoneVectored> for ConnSendVecIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDoneVectored) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for ConnSendVecIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for ConnSendVecIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
struct ConnRecvTlsIoFrame<H: HttpService> {
    owner: Arc<ConnGroupSource<H>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<TlsRecvDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<H: HttpService> ConnRecvTlsIoFrame<H> {
    fn new(owner: &Arc<ConnGroupSource<H>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_4B52_5801);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| TlsRecvDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "kTLS recv abandoned",
            )),
        });
        self.owner.post_control(ShardControl::RecvTlsDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done,
        });
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> IoFrame<TlsRecvDone> for ConnRecvTlsIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: TlsRecvDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Frame for ConnRecvTlsIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Drop for ConnRecvTlsIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
struct ConnSendControlIoFrame<H: HttpService> {
    owner: Arc<ConnGroupSource<H>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<IoDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<H: HttpService> ConnSendControlIoFrame<H> {
    fn new(owner: &Arc<ConnGroupSource<H>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_4B54_5802);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "kTLS control send abandoned",
            )),
        });
        self.owner.post_control(ShardControl::SendControlDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done,
        });
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> IoFrame<IoDone> for ConnSendControlIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Frame for ConnSendControlIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Drop for ConnSendControlIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

/// A timeout of the shard; the number is the generation the shard armed it with.
#[derive(Clone, Copy)]
enum ShardTimer {
    GoAwayGrace(u64),
    DrainLimit(u64),
}

// ============================================================================
// Per-Connection & Per-Stream State
// ============================================================================

enum TcpTransport {
    Plain(Option<OwnedSock>),
    #[cfg(feature = "tls")]
    Tls {
        sock: Option<OwnedSock>,
        driver: TlsDriver<KtlsSock>,
        pending_control_alert: Option<[u8; 2]>,
        close_notify_sent: bool,
    },
}

impl TcpTransport {
    fn writes_plain_directly(&self) -> bool {
        match self {
            Self::Plain(_) => true,
            #[cfg(feature = "tls")]
            Self::Tls { driver, .. } => driver.phase() == TlsPhase::KernelOffload,
        }
    }

    fn close_socket(&mut self, io: Option<&AsyncIo>) {
        match self {
            Self::Plain(sock) => {
                if let Some(s) = sock.take() {
                    if let Some(io) = io {
                        io.forget_socket(raw_sock(&s));
                    }
                    drop(s);
                }
            }
            #[cfg(feature = "tls")]
            Self::Tls { sock, .. } => {
                if let Some(s) = sock.take() {
                    if let Some(io) = io {
                        io.forget_socket(raw_sock(&s));
                    }
                    drop(s);
                }
            }
        }
    }
}

enum ConnProto {
    #[cfg(feature = "tls")]
    AwaitingAlpn,
    #[cfg(feature = "http2")]
    DetectingH2c {
        buf: Vec<u8>,
    },
    Http1(Box<H1ServerConn>),
    #[cfg(feature = "http2")]
    Http2(Box<H2Conn>),
}

impl ConnProto {
    #[inline]
    fn h1_mut(&mut self) -> Option<&mut H1ServerConn> {
        match self {
            Self::Http1(h1) => Some(h1),
            #[cfg(any(feature = "tls", feature = "http2"))]
            _ => None,
        }
    }

    #[inline]
    fn is_h1_idle(&self) -> bool {
        match self {
            Self::Http1(h1) => h1.is_idle(),
            #[cfg(any(feature = "tls", feature = "http2"))]
            _ => false,
        }
    }
}

struct ActiveStream {
    token: StreamToken,
    #[cfg(feature = "http2")]
    h2_stream_id: Option<u32>,
    #[cfg(feature = "http2")]
    h2_tracked_queued_bytes: usize,
    method: CommunicationMethod,
    ordered: bool,
    stream_id_hash: u64,
    max_body_bytes: Option<usize>,
    body_bytes_seen: usize,
    request_head: Option<RequestHead>,
    buffered_body: PieceChain,
    request_ended: bool,
    response_head_sent: bool,
    response_done: bool,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    drain_handle: DrainHandle,
    peer_eof_handle: PeerEofHandle,
    tx_budget: Option<Arc<StreamTxBudget>>,
    responder_state: Arc<AtomicU8>,
    credit: Option<Arc<StreamCredit>>,
    subgraph_source: Option<Arc<StreamSourceHandle>>,
}

impl ActiveStream {
    #[inline]
    fn close_tx_budget(&self) {
        if let Some(budget) = &self.tx_budget {
            budget.close();
        }
    }
}

struct TcpConnState {
    conn_slot: usize,
    conn_gen: u32,
    transport: TcpTransport,
    proto: ConnProto,
    tx_plain: PieceChain,
    tx_plain_consumed: u64,
    tx_wire: PieceChain,
    tx_wire_submitted: u64,
    tx_wire_sent: u64,
    pending_plain_credits: VecDeque<(u64, Arc<StreamTxBudget>, usize)>,
    pending_wire_credits: VecDeque<(u64, Arc<StreamTxBudget>, usize)>,
    rx_leftover: VecDeque<Piece>,
    in_flight_rx: Option<OpId>,
    in_flight_rx_limit: Option<Duration>,
    in_flight_rx_canceling: bool,
    in_flight_tx: Option<OpId>,
    closing_after_tx: bool,
    peer_eof: bool,
    abort_now: bool,
    h1_active_gen: Option<u32>,
    h1_chunked_response: bool,
    streams: BTreeMap<u32, ActiveStream>,
    #[cfg(feature = "http2")]
    h2_id_to_gen: BTreeMap<u32, u32>,
    #[cfg(feature = "http2")]
    h2_events_scratch: Vec<H2Event>,
}

impl TcpConnState {
    #[inline]
    fn tx_plain_end(&self) -> u64 {
        self.tx_plain_consumed
            .saturating_add(self.tx_plain.len_bytes() as u64)
    }

    #[inline]
    fn tx_wire_end(&self) -> u64 {
        self.tx_wire_submitted
            .saturating_add(self.tx_wire.len_bytes() as u64)
    }

    fn promote_plain_credits_to_wire(&mut self) {
        let wire_end = self.tx_wire_end();
        while let Some(&(plain_wm, _, _)) = self.pending_plain_credits.front() {
            if plain_wm <= self.tx_plain_consumed {
                let (_, budget, bytes) = self.pending_plain_credits.pop_front().expect("checked");
                if wire_end <= self.tx_wire_sent {
                    budget.release(bytes);
                } else {
                    self.pending_wire_credits
                        .push_back((wire_end, budget, bytes));
                }
            } else {
                break;
            }
        }
    }

    fn release_sent_wire_credits(&mut self) {
        while let Some(&(wire_wm, _, _)) = self.pending_wire_credits.front() {
            if wire_wm <= self.tx_wire_sent {
                let (_, budget, bytes) = self.pending_wire_credits.pop_front().expect("checked");
                budget.release(bytes);
            } else {
                break;
            }
        }
    }

    fn clear_pending_tx_credits(&mut self) {
        self.pending_plain_credits.clear();
        self.pending_wire_credits.clear();
    }
    fn clear_in_flight_rx(&mut self) {
        self.in_flight_rx = None;
        self.in_flight_rx_limit = None;
        self.in_flight_rx_canceling = false;
    }

    #[cfg(feature = "http2")]
    fn has_active_streams(&self) -> bool {
        !self.streams.is_empty()
    }

    fn rx_read_limit(
        &self,
        idle_limit: Option<Duration>,
        header_limit: Option<Duration>,
        body_limit: Option<Duration>,
        #[cfg(feature = "tls")] tls_handshake_limit: Option<Duration>,
    ) -> Option<Duration> {
        match &self.proto {
            #[cfg(feature = "tls")]
            ConnProto::AwaitingAlpn => tls_handshake_limit,
            ConnProto::Http1(h1) => {
                if h1.is_idle() {
                    idle_limit
                } else if let Some(gen_id) = self.h1_active_gen {
                    if self.streams.get(&gen_id).is_some_and(|s| !s.request_ended) {
                        body_limit
                    } else {
                        None
                    }
                } else {
                    header_limit
                }
            }
            #[cfg(feature = "http2")]
            ConnProto::DetectingH2c { .. } => header_limit,
            #[cfg(feature = "http2")]
            ConnProto::Http2(_) => {
                if !self.has_active_streams() {
                    idle_limit
                } else if self.streams.values().any(|s| !s.request_ended) {
                    body_limit
                } else {
                    None
                }
            }
        }
    }

    #[cfg_attr(not(feature = "tls"), allow(dead_code))]
    fn is_h1_idle(&self) -> bool {
        self.proto.is_h1_idle()
            && self.streams.is_empty()
            && self.tx_plain.is_empty()
            && self.tx_wire.is_empty()
    }

    fn can_remove(&self) -> bool {
        self.in_flight_rx.is_none()
            && self.in_flight_tx.is_none()
            && (self.abort_now
                || (self.closing_after_tx
                    && self.tx_plain.is_empty()
                    && self.tx_wire.is_empty()
                    && !self.tls_needs_close_flush()))
    }

    fn tls_needs_close_flush(&self) -> bool {
        #[cfg(feature = "tls")]
        {
            match &self.transport {
                TcpTransport::Plain(_) => false,
                TcpTransport::Tls {
                    driver,
                    pending_control_alert,
                    close_notify_sent,
                    ..
                } => match driver.phase() {
                    TlsPhase::KernelOffload => {
                        pending_control_alert.is_some() || !*close_notify_sent
                    }
                    TlsPhase::Userspace | TlsPhase::DrainingForKtls | TlsPhase::Handshaking => {
                        driver.wants_write()
                    }
                    TlsPhase::CuttingOver => false,
                },
            }
        }
        #[cfg(not(feature = "tls"))]
        {
            false
        }
    }
}

// ============================================================================
// Shard State & ConnGroupSource<H>
// ============================================================================

struct ShardState<H: HttpService> {
    config: Arc<HttpServerConfig>,
    #[cfg(feature = "tls")]
    current_tls: Option<Arc<TlsServerConfig>>,
    service: Option<H>,
    io: Weak<AsyncIo>,
    clock: Clock,
    timeouts: Timeouts<ShardTimer>,
    notify_sink: Arc<dyn FrameSink>,
    counters: Arc<HttpServerCounters>,
    barrier: Arc<StopBarrier>,
    control_rx: Consumer<ShardControl, Single>,
    frame_control_rx: Consumer<ControlEvent, Single>,
    outbound_rx: Consumer<OutboundCmd, Single>,
    conns: Slab<TcpConnState>,
    frame_manager: FrameManager<(), HttpFrame<H>>,
    ready_frames: VecDeque<FrameBox>,
    next_conn_gen: u32,
    next_stream_gen: u32,
    rng_seed: u64,
    in_flight_ops: usize,
    ever_accepted: bool,
    stop_policy: Option<StopPolicy>,
    goaway_grace: Option<u64>,
    drain_limit: Option<u64>,
    escalated: bool,
    completed: bool,
}

impl<H: HttpService> ShardState<H> {
    #[inline]
    fn next_rng(&mut self) -> u64 {
        self.rng_seed = mix_with_zero_check(self.rng_seed.wrapping_add(0x9E37_79B9_7F4A_7C15));
        self.rng_seed
    }

    #[inline]
    fn alloc_stream_gen(&mut self) -> u32 {
        let gen_id = self.next_stream_gen;
        let next = gen_id.wrapping_add(1);
        self.next_stream_gen = if next == 0 { 1 } else { next };
        gen_id
    }
}

struct ShardKeyFrame<H: HttpService> {
    owner: Weak<ConnGroupSource<H>>,
}

impl<H: HttpService> ShardKeyFrame<H> {
    fn new(owner: Weak<ConnGroupSource<H>>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(owner.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { owner })
    }
}

impl<H: HttpService> Frame for ShardKeyFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(owner) = self.owner.upgrade() else {
            return Ok(());
        };
        owner.pump();
        Ok(())
    }

    fn recycle(frame: TypedFrame<Self>) {
        if let Some(owner) = frame.owner.upgrade() {
            owner.key.home(frame);
        }
    }
}

impl<H: HttpService> Drop for ShardKeyFrame<H> {
    fn drop(&mut self) {
        if let Some(owner) = self.owner.upgrade() {
            owner
                .key
                .home_replacement(ShardKeyFrame::new(self.owner.clone()), |k| {
                    k.owner = Weak::new()
                });
        }
    }
}

pub(crate) struct ConnGroupSource<H: HttpService> {
    shard_id: u32,
    single_connection: bool,
    downstream: DownstreamSlot,
    demand: AtomicU64,
    has_ready_frames: AtomicBool,
    events_pending: Arc<AtomicU64>,
    frame_seed: AtomicU64,
    key: KeySlot<ShardKeyFrame<H>>,
    control_tx: Producer<ShardControl, Multi>,
    frame_control_tx: Producer<ControlEvent, Multi>,
    outbound_tx: Producer<OutboundCmd, Multi>,
    wake: Arc<dyn ShardWake>,
    /// Timeouts are armed only once a stop has started, so before it a visit to an idle shard reads only.
    stop: Arc<StopBarrier>,
    state: SourceCell<ShardState<H>>,
}

impl<H: HttpService> ConnGroupSource<H> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        shard_id: u32,
        single_connection: bool,
        config: Arc<HttpServerConfig>,
        service: H,
        io: Weak<AsyncIo>,
        clock: Clock,
        notify_sink: Arc<dyn FrameSink>,
        counters: Arc<HttpServerCounters>,
        barrier: Arc<StopBarrier>,
    ) -> Arc<Self> {
        let control_q = MpscQueue::<ShardControl>::with_pool(32, 2);
        let frame_control_q = MpscQueue::<ControlEvent>::with_pool(32, 2);
        let outbound_q = MpscQueue::<OutboundCmd>::bounded(config.max_outbound_cmds);
        let events_pending = Arc::new(AtomicU64::new(0));
        let wake: Arc<dyn ShardWake> = Arc::new(ShardWakeImpl {
            events_pending: Arc::clone(&events_pending),
        });
        #[cfg(feature = "tls")]
        let current_tls = config.tls.clone();

        Arc::new_cyclic(|me: &Weak<Self>| {
            let seed = mix_with_zero_check(
                (me.as_ptr().cast::<()>().addr() as u64) ^ u64::from(shard_id).wrapping_add(1),
            );
            Self {
                shard_id,
                single_connection,
                downstream: DownstreamSlot::new(),
                demand: AtomicU64::new(0),
                has_ready_frames: AtomicBool::new(false),
                events_pending,
                frame_seed: AtomicU64::new(seed),
                key: KeySlot::with_key(ShardKeyFrame::new(me.clone())),
                control_tx: control_q.producer(),
                frame_control_tx: frame_control_q.producer(),
                outbound_tx: outbound_q.producer(),
                wake,
                stop: Arc::clone(&barrier),
                state: SourceCell::new(ShardState {
                    config,
                    #[cfg(feature = "tls")]
                    current_tls,
                    service: Some(service),
                    io,
                    clock,
                    timeouts: Timeouts::new(),
                    notify_sink,
                    counters,
                    barrier,
                    control_rx: control_q.consumer(),
                    frame_control_rx: frame_control_q.consumer(),
                    outbound_rx: outbound_q.consumer(),
                    conns: Slab::with_capacity(if single_connection { 1 } else { 32 }),
                    frame_manager: FrameManager::with_capacity(if single_connection {
                        8
                    } else {
                        64
                    })
                    .expect("the connection frame pool capacity is in range"),
                    ready_frames: VecDeque::new(),
                    next_conn_gen: 1,
                    next_stream_gen: 1,
                    rng_seed: seed,
                    in_flight_ops: 0,
                    ever_accepted: false,
                    stop_policy: None,
                    goaway_grace: None,
                    drain_limit: None,
                    escalated: false,
                    completed: false,
                }),
            }
        })
    }

    pub(crate) fn post_control(&self, event: ShardControl) {
        let _ = self.control_tx.offer(event);
        self.events_pending.fetch_add(1, Ordering::Release);
    }

    fn pump(self: &Arc<Self>) {
        let mut state = self.state.enter();
        if state.completed {
            return;
        }
        self.events_pending.swap(0, Ordering::AcqRel);

        // A visit takes the events queued when it starts and the timeouts due by then, so a stream of posts
        // cannot hold a timeout back. What is left waits for the next visit.
        let started = state.clock.now();
        let mut control = QueuedBatch::of(&state.control_rx);
        let mut frame_control = QueuedBatch::of(&state.frame_control_rx);

        let mut touched: Vec<usize> = Vec::new();
        // 1. Drain non-refusable ControlInbox events first.
        while let Some(ev) = control.next(&mut state.control_rx) {
            match ev {
                ShardControl::AcceptSocket(sock) => {
                    if let Some(slot) = self.on_accept_socket(&mut state, sock) {
                        touched.push(slot);
                    }
                }
                #[cfg(feature = "tls")]
                ShardControl::ReloadTls(tls_cfg) => {
                    state.current_tls = Some(tls_cfg);
                }
                ShardControl::DrainOrStop(policy) => {
                    self.on_drain_or_stop(&mut state, policy, &mut touched);
                }
                ShardControl::EscalateNow => {
                    self.on_escalate_now(&mut state, &mut touched);
                }
                ShardControl::RecvDone {
                    conn_slot,
                    conn_gen,
                    done,
                } => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_recv_done(&mut state, conn_slot, conn_gen, done);
                    touched.push(conn_slot);
                }
                ShardControl::SendDone {
                    conn_slot,
                    conn_gen,
                    done,
                } => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_send_done(&mut state, conn_slot, conn_gen, *done);
                    touched.push(conn_slot);
                }
                #[cfg(feature = "tls")]
                ShardControl::RecvTlsDone {
                    conn_slot,
                    conn_gen,
                    done,
                } => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_recv_tls_done(&mut state, conn_slot, conn_gen, done);
                    touched.push(conn_slot);
                }
                #[cfg(feature = "tls")]
                ShardControl::SendControlDone {
                    conn_slot,
                    conn_gen,
                    done,
                } => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_send_control_done(&mut state, conn_slot, conn_gen, done);
                    touched.push(conn_slot);
                }
            }
        }

        // 2. Drain non-refusable frame ControlEvents (credits, failures, cancellations).
        while let Some(ev) = frame_control.next(&mut state.frame_control_rx) {
            match ev {
                ControlEvent::StreamCreditReplenished { token } => {
                    let slot = token.conn_slot() as usize;
                    self.on_stream_credit(&mut state, token);
                    touched.push(slot);
                }
                ControlEvent::FailFromFrame { token, origin } => {
                    let slot = token.conn_slot() as usize;
                    self.on_fail_from_frame(&mut state, token, origin);
                    touched.push(slot);
                }
                ControlEvent::StreamStateChanged { token } => {
                    let slot = token.conn_slot() as usize;
                    self.on_stream_state_changed(&mut state, token);
                    touched.push(slot);
                }
            }
        }

        // Timeouts run after the events queued before their deadline.
        self.fire_timeouts(&mut state, started, &mut touched);

        // 3. Drain bounded batch of OutboundCmd items.
        let batch_limit = state
            .config
            .outbound_drain_batch
            .saturating_mul(state.conns.len().max(1));
        for _ in 0..batch_limit {
            let Some(cmd) = state.outbound_rx.poll() else {
                break;
            };
            let slot = outbound_cmd_token(&cmd).conn_slot() as usize;
            self.on_outbound_cmd(&mut state, cmd);
            touched.push(slot);
        }
        if !self.outbound_tx.is_empty() {
            self.events_pending.fetch_add(1, Ordering::Release);
        }

        // 4. Drive I/O (kTLS cutover, writes, reads, and cleanup) on touched connections.
        touched.sort_unstable();
        touched.dedup();
        for slot in touched {
            self.drive_conn(&mut state, slot);
        }

        // 5. Push ready worker HttpFrames up to banked demand.
        self.dispatch_ready_frames(&mut state);

        // 6. Check Phase 4 shutdown / single-connection auto-detach.
        self.maybe_finish_shard(&mut state);
    }

    fn dispatch_ready_frames(&self, state: &mut ShardState<H>) {
        let Some(downstream) = self.downstream.receiver() else {
            return;
        };
        while !state.ready_frames.is_empty() {
            let cur = self.demand.load(Ordering::Acquire);
            if cur == 0 {
                break;
            }
            if cur != u64::MAX {
                let _ = self
                    .demand
                    .try_update(Ordering::AcqRel, Ordering::Acquire, |d| {
                        Some(if d == u64::MAX {
                            u64::MAX
                        } else {
                            d.saturating_sub(1)
                        })
                    });
            }
            if let Some(frame) = state.ready_frames.pop_front() {
                downstream.push(frame);
            }
        }
        self.has_ready_frames
            .store(!state.ready_frames.is_empty(), Ordering::Release);
    }

    fn on_accept_socket(
        self: &Arc<Self>,
        state: &mut ShardState<H>,
        sock: OwnedSock,
    ) -> Option<usize> {
        state.ever_accepted = true;
        if state.stop_policy.is_some() {
            if let Some(io) = state.io.upgrade() {
                io.forget_socket(raw_sock(&sock));
            }
            state.counters.release_tcp_connection();
            drop(sock);
            return None;
        }

        let conn_gen = state.next_conn_gen;
        state.next_conn_gen = state.next_conn_gen.wrapping_add(1);

        #[cfg(feature = "tls")]
        let (transport, proto) = if let Some(tls_cfg) = state.current_tls.as_ref() {
            match tls_cfg.new_driver::<KtlsSock>() {
                Ok(driver) => (
                    TcpTransport::Tls {
                        sock: Some(sock),
                        driver,
                        pending_control_alert: None,
                        close_notify_sent: false,
                    },
                    ConnProto::AwaitingAlpn,
                ),
                Err(_) => {
                    state.counters.inc_tls_errors();
                    if let Some(io) = state.io.upgrade() {
                        io.forget_socket(raw_sock(&sock));
                    }
                    state.counters.release_tcp_connection();
                    drop(sock);
                    return None;
                }
            }
        } else {
            let proto = initial_plain_proto(&state.config);
            (TcpTransport::Plain(Some(sock)), proto)
        };

        #[cfg(not(feature = "tls"))]
        let (transport, proto) = {
            let proto = initial_plain_proto(&state.config);
            (TcpTransport::Plain(Some(sock)), proto)
        };

        let conn_slot = state.conns.insert(TcpConnState {
            conn_slot: 0,
            conn_gen,
            transport,
            proto,
            tx_plain: PieceChain::empty(),
            tx_plain_consumed: 0,
            tx_wire: PieceChain::empty(),
            tx_wire_submitted: 0,
            tx_wire_sent: 0,
            pending_plain_credits: VecDeque::new(),
            pending_wire_credits: VecDeque::new(),
            rx_leftover: VecDeque::new(),
            in_flight_rx: None,
            in_flight_rx_limit: None,
            in_flight_rx_canceling: false,
            in_flight_tx: None,
            closing_after_tx: false,
            peer_eof: false,
            abort_now: false,
            h1_active_gen: None,
            h1_chunked_response: false,
            streams: BTreeMap::new(),
            #[cfg(feature = "http2")]
            h2_id_to_gen: BTreeMap::new(),
            #[cfg(feature = "http2")]
            h2_events_scratch: Vec::with_capacity(8),
        });
        if let Some(conn) = state.conns.get_mut(conn_slot) {
            conn.conn_slot = conn_slot;
        }
        Some(conn_slot)
    }

    fn on_drain_or_stop(
        self: &Arc<Self>,
        state: &mut ShardState<H>,
        policy: StopPolicy,
        touched: &mut Vec<usize>,
    ) {
        if state.stop_policy.is_some() {
            if policy.drain_limit == Some(Duration::ZERO) {
                self.on_escalate_now(state, touched);
            }
            return;
        }
        state.stop_policy = Some(policy);
        let now = state.clock.now();

        let conn_slots: Vec<usize> = state.conns.iter().map(|(k, _)| k).collect();
        #[cfg_attr(not(feature = "http2"), allow(unused_mut))]
        let mut any_h2_phase1 = false;
        let io = state.io.upgrade();

        for slot in conn_slots {
            touched.push(slot);
            let Some(conn) = state.conns.get_mut(slot) else {
                continue;
            };
            // Signal active streams with `draining` + `on_drain` (distinct from cancel!).
            if policy.signal_active_streams {
                for stream in conn.streams.values() {
                    stream.drain_handle.trigger_drain();
                }
            }
            match &mut conn.proto {
                ConnProto::Http1(h1) => {
                    h1.mark_closing();
                    // A connection with no request in flight closes once its bytes are sent; a
                    // response still flushing is not a reason to keep it open afterwards.
                    if h1.is_idle() && conn.streams.is_empty() {
                        conn.closing_after_tx = true;
                        cancel_rx_op(conn, io.as_deref());
                    }
                }
                #[cfg(feature = "http2")]
                ConnProto::Http2(h2) => {
                    h2.start_graceful_shutdown();
                    if policy.goaway_rtt_grace.is_zero() {
                        h2.finalize_graceful_shutdown();
                    } else {
                        any_h2_phase1 = true;
                    }
                }
                #[cfg(feature = "http2")]
                ConnProto::DetectingH2c { .. } => {
                    conn.closing_after_tx = true;
                    cancel_rx_op(conn, io.as_deref());
                }
                #[cfg(feature = "tls")]
                ConnProto::AwaitingAlpn => {
                    conn.abort_now = true;
                    cancel_all_ops(conn, io.as_deref());
                }
            }
        }

        if any_h2_phase1 {
            let at = now + policy.goaway_rtt_grace;
            debug_assert!(
                self.stop.stop_started(),
                "a timeout was armed before a stop began"
            );
            state.goaway_grace = Some(state.timeouts.arm(at, ShardTimer::GoAwayGrace).generation);
        }

        if let Some(limit) = policy.drain_limit {
            if limit.is_zero() {
                self.on_escalate_now(state, touched);
            } else if !state.conns.is_empty() {
                let at = now + limit;
                debug_assert!(
                    self.stop.stop_started(),
                    "a timeout was armed before a stop began"
                );
                state.drain_limit = Some(state.timeouts.arm(at, ShardTimer::DrainLimit).generation);
            }
        }
    }

    /// Runs the timeouts whose deadline has passed and whose generation the shard still holds.
    fn fire_timeouts(&self, state: &mut ShardState<H>, now: Instant, touched: &mut Vec<usize>) {
        while let Some(timer) = state.timeouts.pop_due(now) {
            match timer {
                ShardTimer::GoAwayGrace(generation) if state.goaway_grace == Some(generation) => {
                    state.goaway_grace = None;
                    self.on_goaway_grace_expired(state, touched);
                }
                ShardTimer::DrainLimit(generation) if state.drain_limit == Some(generation) => {
                    state.drain_limit = None;
                    self.on_escalate_now(state, touched);
                }
                ShardTimer::GoAwayGrace(_) | ShardTimer::DrainLimit(_) => {}
            }
        }
    }

    fn on_goaway_grace_expired(&self, state: &mut ShardState<H>, touched: &mut Vec<usize>) {
        #[cfg(feature = "http2")]
        {
            let slots: Vec<usize> = state.conns.iter().map(|(k, _)| k).collect();
            for slot in slots {
                if let Some(conn) = state.conns.get_mut(slot)
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    h2.finalize_graceful_shutdown();
                    touched.push(slot);
                }
            }
        }
        #[cfg(not(feature = "http2"))]
        {
            let _ = (state, touched);
        }
    }

    fn on_escalate_now(&self, state: &mut ShardState<H>, touched: &mut Vec<usize>) {
        if state.escalated {
            return;
        }
        state.escalated = true;
        state.drain_limit = None;
        state.goaway_grace = None;
        let io = state.io.upgrade();
        let slots: Vec<usize> = state.conns.iter().map(|(k, _)| k).collect();
        for slot in slots {
            touched.push(slot);
            let Some(conn) = state.conns.get_mut(slot) else {
                continue;
            };
            for stream in conn.streams.values() {
                stream.close_tx_budget();
                stream.cancel_handle.cancel();
                if let Some(src) = &stream.subgraph_source {
                    src.complete();
                }
            }
            conn.streams.clear();
            conn.h1_active_gen = None;
            conn.clear_pending_tx_credits();
            #[cfg(feature = "http2")]
            {
                conn.h2_id_to_gen.clear();
                if let ConnProto::Http2(h2) = &mut conn.proto {
                    let sids = h2.active_stream_ids();
                    for sid in sids {
                        let _ = h2.reset_stream(sid, H2ErrorCode::Cancel);
                    }
                    h2.finalize_graceful_shutdown();
                }
            }
            conn.abort_now = true;
            conn.closing_after_tx = true;
            cancel_all_ops(conn, io.as_deref());
        }
    }

    fn on_recv_done(
        self: &Arc<Self>,
        state: &mut ShardState<H>,
        conn_slot: usize,
        conn_gen: u32,
        done: IoDone,
    ) {
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        let was_canceling = conn.in_flight_rx_canceling;
        conn.clear_in_flight_rx();

        let n = match done.result {
            Ok(0) => {
                conn.peer_eof = true;
                self.handle_peer_eof(state, conn_slot);
                return;
            }
            Ok(n) => n.min(done.buf.bytes.len()),
            Err(err) if Cancelled::is(&err) || (was_canceling && LimitPassed::is(&err)) => {
                return;
            }
            Err(err) if LimitPassed::is(&err) => {
                self.handle_read_timeout(state, conn_slot);
                return;
            }
            Err(_) => {
                self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
                return;
            }
        };

        let bytes = &done.buf.bytes[..n];
        #[cfg(feature = "tls")]
        let is_tls = matches!(conn.transport, TcpTransport::Tls { .. });
        #[cfg(not(feature = "tls"))]
        let is_tls = false;

        if is_tls {
            #[cfg(feature = "tls")]
            self.on_tls_ciphertext(state, conn_slot, bytes);
        } else {
            let piece = Piece::from(bytes.to_vec());
            self.feed_plaintext(state, conn_slot, piece);
        }
    }

    #[cfg(feature = "tls")]
    fn on_tls_ciphertext(&self, state: &mut ShardState<H>, conn_slot: usize, bytes: &[u8]) {
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let probe = io.ktls_probe();

        let step_res = {
            let Some(conn) = state.conns.get_mut(conn_slot) else {
                return;
            };
            let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                return;
            };
            driver.feed_ciphertext(bytes, probe)
        };

        let step = match step_res {
            Ok(step) => step,
            Err(_) => {
                state.counters.inc_tls_errors();
                self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
                return;
            }
        };

        // Select protocol once TLS handshake completes.
        if step.phase != TlsPhase::Handshaking {
            let need_init = state
                .conns
                .get(conn_slot)
                .is_some_and(|c| matches!(c.proto, ConnProto::AwaitingAlpn));
            if need_init {
                let proto_res = select_alpn_proto(&state.config, step.negotiated_alpn);
                match proto_res {
                    Ok(proto) => {
                        if let Some(conn) = state.conns.get_mut(conn_slot) {
                            conn.proto = proto;
                        }
                    }
                    Err(_) => {
                        state.counters.inc_tls_errors();
                        self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
                        return;
                    }
                }
            }
        }

        // Drain any decrypted plaintext into the selected HTTP protocol.
        let plain = {
            let Some(conn) = state.conns.get_mut(conn_slot) else {
                return;
            };
            let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                return;
            };
            if driver.plaintext_available() > 0 {
                Some(driver.drain_plaintext())
            } else {
                None
            }
        };
        if let Some(piece) = plain
            && !piece.is_empty()
        {
            self.feed_plaintext(state, conn_slot, piece);
        }

        if step.received_close_notify {
            if let Some(conn) = state.conns.get_mut(conn_slot) {
                conn.peer_eof = true;
            }
            self.handle_peer_eof(state, conn_slot);
        }
    }

    #[cfg(feature = "tls")]
    fn on_recv_tls_done(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        conn_gen: u32,
        done: TlsRecvDone,
    ) {
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        let was_canceling = conn.in_flight_rx_canceling;
        conn.clear_in_flight_rx();

        let (n, record_type) = match done.result {
            Ok((0, _)) => {
                conn.peer_eof = true;
                self.handle_peer_eof(state, conn_slot);
                return;
            }
            Ok((n, rt)) => (n.min(done.buf.bytes.len()), rt),
            Err(err) if Cancelled::is(&err) || (was_canceling && LimitPassed::is(&err)) => return,
            Err(err) if LimitPassed::is(&err) => {
                self.handle_read_timeout(state, conn_slot);
                return;
            }
            Err(_) => {
                self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
                return;
            }
        };

        let action = {
            let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                return;
            };
            driver.handle_ktls_record(record_type, &done.buf.bytes[..n])
        };

        match action {
            Ok(KtlsRecordAction::ApplicationData) => {
                let piece = Piece::from(done.buf.bytes[..n].to_vec());
                self.feed_plaintext(state, conn_slot, piece);
            }
            Ok(KtlsRecordAction::CloseNotify) => {
                if let Some(conn) = state.conns.get_mut(conn_slot) {
                    conn.peer_eof = true;
                }
                self.handle_peer_eof(state, conn_slot);
            }
            Ok(KtlsRecordAction::NewSessionTicket) => {}
            Ok(KtlsRecordAction::RetireOnKeyUpdate) => {
                // Stop kTLS RX reads (latched inside driver), drain active responses gracefully,
                // send outbound close_notify, and close.
                if let Some(conn) = state.conns.get_mut(conn_slot) {
                    match &mut conn.proto {
                        ConnProto::Http1(h1) => {
                            h1.mark_closing();
                            if conn.is_h1_idle() {
                                conn.closing_after_tx = true;
                            }
                        }
                        #[cfg(feature = "http2")]
                        ConnProto::Http2(h2) => {
                            h2.start_graceful_shutdown();
                            h2.finalize_graceful_shutdown();
                        }
                        _ => {
                            conn.closing_after_tx = true;
                        }
                    }
                }
            }
            Ok(KtlsRecordAction::SendUnexpectedMessageAndClose(_)) => {
                state.counters.inc_tls_errors();
                if let Some(conn) = state.conns.get_mut(conn_slot) {
                    if let TcpTransport::Tls {
                        pending_control_alert,
                        ..
                    } = &mut conn.transport
                    {
                        *pending_control_alert = Some(UNEXPECTED_MESSAGE_ALERT);
                    }
                    conn.closing_after_tx = true;
                }
            }
            Err(_) => {
                state.counters.inc_tls_errors();
                self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
            }
        }
    }

    fn on_send_done(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        conn_gen: u32,
        done: IoDoneVectored,
    ) {
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        conn.in_flight_tx = None;

        match done.result {
            Ok(written) => {
                conn.tx_wire_sent = conn.tx_wire_sent.saturating_add(written as u64);
                conn.release_sent_wire_credits();
                #[cfg(feature = "tls")]
                if let TcpTransport::Tls { driver, .. } = &mut conn.transport
                    && driver.phase() == TlsPhase::KernelOffload
                    && driver.record_tx_sent(1)
                {
                    match &mut conn.proto {
                        ConnProto::Http1(h1) => h1.mark_closing(),
                        #[cfg(feature = "http2")]
                        ConnProto::Http2(h2) => {
                            h2.start_graceful_shutdown();
                            h2.finalize_graceful_shutdown();
                        }
                        _ => conn.closing_after_tx = true,
                    }
                }
            }
            Err(err) if Cancelled::is(&err) => {}
            Err(_) => {
                self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
            }
        }
    }

    #[cfg(feature = "tls")]
    fn on_send_control_done(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        conn_gen: u32,
        _done: IoDone,
    ) {
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        conn.in_flight_tx = None;
        if let TcpTransport::Tls {
            close_notify_sent,
            pending_control_alert,
            ..
        } = &mut conn.transport
            && pending_control_alert.is_none()
        {
            *close_notify_sent = true;
        }
    }

    fn handle_peer_eof(&self, state: &mut ShardState<H>, conn_slot: usize) {
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        let has_pipelined = !conn.rx_leftover.is_empty();
        match &mut conn.proto {
            ConnProto::Http1(h1) => {
                if let Some(gen_id) = conn.h1_active_gen
                    && let Some(stream) = conn.streams.get(&gen_id)
                {
                    stream.peer_eof_handle.mark_peer_eof();
                    if !stream.request_ended {
                        h1.mark_closing();
                        // Peer dropped before finishing request body: cancel and abort.
                        self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
                    } else if !has_pipelined {
                        // Half-close after a complete request with no pipelined bytes waiting:
                        // let the in-flight response finish without canceling the stream;
                        // `h1.mark_closing()` closes after TX flushes.
                        h1.mark_closing();
                    }
                } else {
                    h1.mark_closing();
                    conn.closing_after_tx = true;
                }
            }
            #[cfg(any(feature = "tls", feature = "http2"))]
            _ => {
                for stream in conn.streams.values() {
                    stream.peer_eof_handle.mark_peer_eof();
                }
                self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
            }
        }
    }

    fn handle_read_timeout(&self, state: &mut ShardState<H>, conn_slot: usize) {
        let send_408 = {
            let Some(conn) = state.conns.get(conn_slot) else {
                return;
            };
            !conn.proto.is_h1_idle()
                && matches!(&conn.proto, ConnProto::Http1(_))
                && conn.h1_active_gen.is_none()
        };
        if send_408 {
            let reply = self.format_error_reply(
                state,
                408,
                ServerErrorOrigin::ReadTimeout,
                Version::Http11,
                None,
            );
            if let Some(conn) = state.conns.get_mut(conn_slot) {
                if let Some(h1) = conn.proto.h1_mut() {
                    let _ = h1.encode_error_reply(&reply, true, &mut conn.tx_plain);
                }
                conn.closing_after_tx = true;
            }
        } else {
            self.abort_conn(state, conn_slot, StreamAbortReason::TimedOut);
        }
    }

    fn abort_conn(&self, state: &mut ShardState<H>, conn_slot: usize, reason: StreamAbortReason) {
        let io = state.io.upgrade();
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        let abort_streams: Vec<ActiveStream> = take(&mut conn.streams).into_values().collect();
        conn.h1_active_gen = None;
        #[cfg(feature = "http2")]
        conn.h2_id_to_gen.clear();
        conn.clear_pending_tx_credits();
        conn.abort_now = true;
        conn.closing_after_tx = true;
        cancel_all_ops(conn, io.as_deref());

        for stream in abort_streams {
            stream.close_tx_budget();
            stream.cancel_handle.cancel();
            if stream.method.is_client_streaming() && !stream.request_ended {
                self.emit_stream_frame(
                    state,
                    &stream,
                    ServerInbound::StreamAborted { reason },
                    true,
                    0,
                );
            }
            if let Some(src) = &stream.subgraph_source {
                src.complete();
            }
        }
    }

    #[cfg_attr(not(feature = "http2"), allow(unused_mut))]
    fn feed_plaintext(&self, state: &mut ShardState<H>, conn_slot: usize, mut piece: Piece) {
        if piece.is_empty() {
            return;
        }
        // Handle h2c prior-knowledge preface detection if active.
        #[cfg(feature = "http2")]
        {
            let h2c_transition = {
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if let ConnProto::DetectingH2c { buf } = &mut conn.proto {
                    buf.extend_from_slice(piece.as_slice());
                    let check_len = buf.len().min(CLIENT_PREFACE.len());
                    if buf[..check_len] != CLIENT_PREFACE[..check_len] {
                        let all = take(buf);
                        Some((false, Piece::from(all)))
                    } else if buf.len() >= CLIENT_PREFACE.len() {
                        let all = take(buf);
                        Some((true, Piece::from(all)))
                    } else {
                        return; // Need more bytes to finish preface check.
                    }
                } else {
                    None
                }
            };
            if let Some((is_h2, all_piece)) = h2c_transition {
                let new_proto = if is_h2 {
                    ConnProto::Http2(Box::new(
                        H2Conn::new(H2Role::Server, state.config.h2)
                            .expect("H2Config validated at startup"),
                    ))
                } else {
                    ConnProto::Http1(Box::new(
                        H1ServerConn::new(state.config.h1).expect("H1Limits validated at startup"),
                    ))
                };
                if let Some(conn) = state.conns.get_mut(conn_slot) {
                    conn.proto = new_proto;
                }
                piece = all_piece;
            }
        }

        let is_h1 = state
            .conns
            .get(conn_slot)
            .is_some_and(|c| matches!(c.proto, ConnProto::Http1(_)));
        if is_h1 {
            self.feed_h1_piece(state, conn_slot, piece);
        } else {
            #[cfg(feature = "http2")]
            self.feed_h2_piece(state, conn_slot, piece);
        }
    }

    fn feed_h1_piece(&self, state: &mut ShardState<H>, conn_slot: usize, piece: Piece) {
        if let Some(conn) = state.conns.get_mut(conn_slot) {
            conn.rx_leftover.push_back(piece);
        }
        self.pump_h1_rx(state, conn_slot);
    }

    fn pump_h1_rx(&self, state: &mut ShardState<H>, conn_slot: usize) {
        loop {
            let (should_stop, next_piece) = {
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.abort_now || conn.closing_after_tx {
                    return;
                }
                // If an active H1 request has already finished its request body and is awaiting
                // response completion, pause parsing pipelined bytes until the response finishes.
                if let Some(gen_id) = conn.h1_active_gen
                    && conn.streams.get(&gen_id).is_some_and(|s| s.request_ended)
                {
                    return;
                }
                let Some(p) = conn.rx_leftover.pop_front() else {
                    if conn.peer_eof {
                        let unfinished = conn
                            .h1_active_gen
                            .and_then(|g| conn.streams.get(&g))
                            .is_some_and(|s| !s.request_ended);
                        if unfinished {
                            if let Some(h1) = conn.proto.h1_mut() {
                                h1.mark_closing();
                            }
                            self.abort_conn(state, conn_slot, StreamAbortReason::PeerClosed);
                        } else if conn.h1_active_gen.is_none() {
                            if let Some(h1) = conn.proto.h1_mut() {
                                h1.mark_closing();
                            }
                            conn.closing_after_tx = true;
                        } else if let Some(h1) = conn.proto.h1_mut() {
                            h1.mark_closing();
                        }
                    }
                    return;
                };
                (false, p)
            };
            if should_stop {
                return;
            }

            let mut cur = next_piece;
            while !cur.is_empty() {
                let feed_res = {
                    let Some(conn) = state.conns.get_mut(conn_slot) else {
                        return;
                    };
                    let Some(h1) = conn.proto.h1_mut() else {
                        return;
                    };
                    h1.feed(&cur)
                };

                match feed_res {
                    Err(err) => {
                        state.counters.inc_parse_errors();
                        let status = err.status().unwrap_or(400);
                        let reply = self.format_error_reply(
                            state,
                            status,
                            ServerErrorOrigin::Parse(h1_parse_to_legacy(&err)),
                            Version::Http11,
                            None,
                        );
                        if let Some(conn) = state.conns.get_mut(conn_slot) {
                            if let Some(h1) = conn.proto.h1_mut() {
                                let _ = h1.encode_error_reply(&reply, true, &mut conn.tx_plain);
                            }
                            conn.closing_after_tx = true;
                        }
                        return;
                    }
                    Ok((used, ev)) => {
                        let _ = cur.split_to(used);
                        let pause_after = self.handle_h1_event(state, conn_slot, ev);
                        if pause_after {
                            if let Some(conn) = state.conns.get_mut(conn_slot) {
                                if !cur.is_empty() {
                                    conn.rx_leftover.push_front(cur);
                                }
                                if conn.peer_eof
                                    && conn.rx_leftover.is_empty()
                                    && let Some(h1) = conn.proto.h1_mut()
                                {
                                    h1.mark_closing();
                                }
                            }
                            return;
                        }
                        if used == 0 {
                            break;
                        }
                    }
                }
            }
        }
    }

    /// Handles one `H1RequestEvent`. Returns `true` if parsing should pause (awaiting response
    /// completion or closing connection).
    fn handle_h1_event(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        ev: H1RequestEvent,
    ) -> bool {
        match ev {
            H1RequestEvent::NeedMore => false,
            H1RequestEvent::Head {
                head,
                framing,
                expect_continue,
                end_stream,
                ..
            } => {
                // Stop accepting new requests during shutdown.
                if state.stop_policy.is_some() {
                    if let Some(conn) = state.conns.get_mut(conn_slot) {
                        conn.closing_after_tx = true;
                    }
                    return true;
                }

                state.counters.inc_requests();
                let Some(service) = state.service.as_ref() else {
                    return true;
                };
                let decision = service.classify(&head);

                match decision {
                    RouteDecision::EarlyResponse {
                        head: mut resp_head,
                        body,
                    } => {
                        self.maybe_inject_alt_svc(state, &mut resp_head);
                        if let Some(conn) = state.conns.get_mut(conn_slot) {
                            if let Some(h1) = conn.proto.h1_mut() {
                                if !end_stream {
                                    h1.mark_closing();
                                }
                                let _ = h1.encode_response(&resp_head, body, &mut conn.tx_plain);
                                if !h1.should_keep_alive() {
                                    conn.closing_after_tx = true;
                                }
                            }
                            return conn.closing_after_tx;
                        }
                        true
                    }
                    RouteDecision::Handle {
                        method,
                        ordered,
                        max_body_bytes,
                    } => {
                        // Early 413 check before sending `100 Continue`.
                        if let (RequestBodyFraming::Fixed(cl), Some(limit)) =
                            (framing, max_body_bytes)
                            && cl > limit as u64
                        {
                            let reply = self.format_error_reply(
                                state,
                                413,
                                ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                                head.version,
                                Some(&head),
                            );
                            if let Some(conn) = state.conns.get_mut(conn_slot) {
                                if let Some(h1) = conn.proto.h1_mut() {
                                    let _ = h1.encode_error_reply(&reply, true, &mut conn.tx_plain);
                                }
                                conn.closing_after_tx = true;
                            }
                            return true;
                        }

                        if expect_continue
                            && let Some(conn) = state.conns.get_mut(conn_slot)
                            && let Some(h1) = conn.proto.h1_mut()
                        {
                            h1.encode_continue(&mut conn.tx_plain);
                        }

                        self.open_h1_stream(
                            state,
                            conn_slot,
                            head,
                            method,
                            ordered,
                            max_body_bytes,
                            end_stream,
                            None,
                        );
                        end_stream
                    }
                    RouteDecision::AttachSubgraph {
                        method,
                        ordered,
                        receiver,
                    } => {
                        if expect_continue
                            && let Some(conn) = state.conns.get_mut(conn_slot)
                            && let Some(h1) = conn.proto.h1_mut()
                        {
                            h1.encode_continue(&mut conn.tx_plain);
                        }
                        self.open_h1_stream(
                            state,
                            conn_slot,
                            head,
                            method,
                            ordered,
                            None,
                            end_stream,
                            Some(receiver),
                        );
                        end_stream
                    }
                }
            }
            H1RequestEvent::BodyPiece { piece, end_stream } => {
                let Some(gen_id) = state.conns.get(conn_slot).and_then(|c| c.h1_active_gen) else {
                    return true;
                };
                let piece_len = piece.len();
                let over_limit = {
                    let Some(conn) = state.conns.get_mut(conn_slot) else {
                        return true;
                    };
                    let Some(stream) = conn.streams.get_mut(&gen_id) else {
                        return true;
                    };
                    stream.body_bytes_seen = stream.body_bytes_seen.saturating_add(piece_len);
                    stream
                        .max_body_bytes
                        .is_some_and(|limit| stream.body_bytes_seen > limit)
                };
                if over_limit {
                    let req_head = state
                        .conns
                        .get(conn_slot)
                        .and_then(|c| c.streams.get(&gen_id))
                        .and_then(|s| s.request_head.clone());
                    let reply = self.format_error_reply(
                        state,
                        413,
                        ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                        Version::Http11,
                        req_head.as_ref(),
                    );
                    if let Some(conn) = state.conns.get_mut(conn_slot) {
                        if let Some(s) = conn.streams.remove(&gen_id) {
                            s.close_tx_budget();
                            s.cancel_handle.cancel();
                        }
                        conn.h1_active_gen = None;
                        if let Some(h1) = conn.proto.h1_mut() {
                            let _ = h1.encode_error_reply(&reply, true, &mut conn.tx_plain);
                        }
                        conn.closing_after_tx = true;
                    }
                    return true;
                }

                let is_streaming = state
                    .conns
                    .get(conn_slot)
                    .and_then(|c| c.streams.get(&gen_id))
                    .is_some_and(|s| s.method.is_client_streaming());

                if is_streaming {
                    let stream_snapshot = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return true;
                        };
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return true;
                        };
                        if end_stream {
                            stream.request_ended = true;
                        }
                        clone_stream_dispatch(stream)
                    };
                    self.emit_stream_frame_from_dispatch(
                        state,
                        &stream_snapshot,
                        ServerInbound::StreamData {
                            pieces: PieceChain::single(piece),
                            end_stream,
                        },
                        end_stream,
                        piece_len as u32,
                    );
                } else {
                    let ready_unary = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return true;
                        };
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return true;
                        };
                        stream.buffered_body.push(piece);
                        if end_stream {
                            stream.request_ended = true;
                            let head = stream.request_head.clone().expect("unary head saved");
                            let body = take(&mut stream.buffered_body);
                            Some((clone_stream_dispatch(stream), head, body))
                        } else {
                            None
                        }
                    };
                    if let Some((dispatch, head, body)) = ready_unary {
                        let consumed = body.len_bytes() as u32;
                        self.emit_stream_frame_from_dispatch(
                            state,
                            &dispatch,
                            ServerInbound::Request {
                                head,
                                body,
                                trailers: None,
                            },
                            true,
                            consumed,
                        );
                    }
                }
                end_stream
            }
            H1RequestEvent::Complete { trailers } => {
                let Some(gen_id) = state.conns.get(conn_slot).and_then(|c| c.h1_active_gen) else {
                    return true;
                };
                let is_streaming = state
                    .conns
                    .get(conn_slot)
                    .and_then(|c| c.streams.get(&gen_id))
                    .is_some_and(|s| s.method.is_client_streaming());

                if is_streaming {
                    let dispatch = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return true;
                        };
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return true;
                        };
                        stream.request_ended = true;
                        clone_stream_dispatch(stream)
                    };
                    if let Some(trailers) = trailers {
                        self.emit_stream_frame_from_dispatch(
                            state,
                            &dispatch,
                            ServerInbound::StreamTrailers { trailers },
                            true,
                            0,
                        );
                    } else {
                        self.emit_stream_frame_from_dispatch(
                            state,
                            &dispatch,
                            ServerInbound::StreamData {
                                pieces: PieceChain::empty(),
                                end_stream: true,
                            },
                            true,
                            0,
                        );
                    }
                } else {
                    let ready_unary = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return true;
                        };
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return true;
                        };
                        stream.request_ended = true;
                        let head = stream.request_head.clone().expect("unary head saved");
                        let body = take(&mut stream.buffered_body);
                        (clone_stream_dispatch(stream), head, body)
                    };
                    let (dispatch, head, body) = ready_unary;
                    let consumed = body.len_bytes() as u32;
                    self.emit_stream_frame_from_dispatch(
                        state,
                        &dispatch,
                        ServerInbound::Request {
                            head,
                            body,
                            trailers,
                        },
                        true,
                        consumed,
                    );
                }
                true
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn open_h1_stream(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        head: RequestHead,
        method: CommunicationMethod,
        ordered: bool,
        max_body_bytes: Option<usize>,
        end_stream: bool,
        subgraph_receiver: Option<Arc<dyn LatticeReceiver>>,
    ) {
        if method.is_server_streaming() || method.is_client_streaming() {
            state.counters.inc_streams();
        }
        if state.conns.get(conn_slot).is_none() {
            return;
        }
        let gen_id = state.alloc_stream_gen();

        let token = StreamToken::new(conn_slot as u32, gen_id);
        let stream_id_hash =
            mix_with_zero_check(token.as_u64() ^ ((u64::from(self.shard_id) << 32) | 0x4831_0001));
        let kill_switch = Arc::new(AtomicBool::new(false));
        let draining = Arc::new(AtomicBool::new(false));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            Some(self.frame_control_tx.clone()),
            Some(Arc::clone(&self.wake)),
            Some(Arc::clone(&state.notify_sink)),
        );
        let drain_handle =
            DrainHandle::new(Arc::clone(&draining), Some(Arc::clone(&state.notify_sink)));
        let peer_eof_handle = PeerEofHandle::new(Some(Arc::clone(&state.notify_sink)));
        if state.conns.get(conn_slot).is_some_and(|c| c.peer_eof) {
            peer_eof_handle.mark_peer_eof();
        }
        let tx_budget = if method.is_server_streaming() {
            state.config.max_stream_tx_bytes.map(|cap| {
                let budget = Arc::new(StreamTxBudget::new(
                    cap,
                    Some(Arc::clone(&state.notify_sink)),
                ));
                cancel_handle.attach_tx_budget(&budget);
                budget
            })
        } else {
            None
        };
        let subgraph_source = subgraph_receiver.map(|rx| {
            let src = StreamSourceHandle::new(
                token,
                NonZeroUsize::new(64).unwrap(),
                None,
                Some(Arc::clone(&self.wake)),
            );
            Arc::clone(&src).add_downstream(rx);
            src
        });

        let stream = ActiveStream {
            token,
            #[cfg(feature = "http2")]
            h2_stream_id: None,
            #[cfg(feature = "http2")]
            h2_tracked_queued_bytes: 0,
            method,
            ordered,
            stream_id_hash,
            max_body_bytes,
            body_bytes_seen: 0,
            request_head: Some(head.clone()),
            buffered_body: PieceChain::empty(),
            request_ended: end_stream,
            response_head_sent: false,
            response_done: false,
            kill_switch,
            cancel_handle,
            drain_handle,
            peer_eof_handle,
            tx_budget,
            responder_state: ServerResponder::new_shared_state(),
            credit: None,
            subgraph_source,
        };
        let dispatch = clone_stream_dispatch(&stream);

        if let Some(conn) = state.conns.get_mut(conn_slot) {
            conn.h1_active_gen = Some(gen_id);
            conn.h1_chunked_response = false;
            conn.streams.insert(gen_id, stream);
        }

        if method.is_client_streaming() {
            self.emit_stream_frame_from_dispatch(
                state,
                &dispatch,
                ServerInbound::StreamOpen { head },
                false,
                0,
            );
            if end_stream {
                self.emit_stream_frame_from_dispatch(
                    state,
                    &dispatch,
                    ServerInbound::StreamData {
                        pieces: PieceChain::empty(),
                        end_stream: true,
                    },
                    true,
                    0,
                );
            }
        } else if end_stream {
            self.emit_stream_frame_from_dispatch(
                state,
                &dispatch,
                ServerInbound::Request {
                    head,
                    body: PieceChain::empty(),
                    trailers: None,
                },
                true,
                0,
            );
        }
    }

    #[cfg(feature = "http2")]
    fn feed_h2_piece(&self, state: &mut ShardState<H>, conn_slot: usize, piece: Piece) {
        let (feed_res, events) = {
            let Some(conn) = state.conns.get_mut(conn_slot) else {
                return;
            };
            conn.h2_events_scratch.clear();
            let ConnProto::Http2(h2) = &mut conn.proto else {
                return;
            };
            let res = h2.feed(piece, &mut conn.h2_events_scratch);
            let evs = take(&mut conn.h2_events_scratch);
            (res, evs)
        };

        for ev in events {
            self.handle_h2_event(state, conn_slot, ev);
        }

        if feed_res.is_err() {
            state.counters.inc_parse_errors();
            if let Some(conn) = state.conns.get_mut(conn_slot) {
                conn.closing_after_tx = true;
            }
        }
    }

    #[cfg(feature = "http2")]
    fn handle_h2_event(&self, state: &mut ShardState<H>, conn_slot: usize, ev: H2Event) {
        match ev {
            H2Event::RequestHeaders {
                stream_id,
                head,
                end_stream,
            } => {
                state.counters.inc_requests();
                let Some(service) = state.service.as_ref() else {
                    return;
                };
                let decision = service.classify(&head);
                match decision {
                    RouteDecision::EarlyResponse {
                        head: mut resp_head,
                        body,
                    } => {
                        self.maybe_inject_alt_svc(state, &mut resp_head);
                        if let Some(conn) = state.conns.get_mut(conn_slot)
                            && let ConnProto::Http2(h2) = &mut conn.proto
                        {
                            let has_body = !body.is_empty();
                            if h2.send_response(stream_id, &resp_head, !has_body).is_ok()
                                && has_body
                            {
                                let _ = h2.send_data(stream_id, body, true);
                            }
                        }
                    }
                    RouteDecision::Handle {
                        method,
                        ordered,
                        max_body_bytes,
                    } => {
                        // Early 413 if Content-Length exceeds route limit.
                        if let Some(limit) = max_body_bytes
                            && let Some(cl_val) = head.headers.get_known(KnownHeader::ContentLength)
                            && let Ok(cl) = cl_val.as_str().trim().parse::<u64>()
                            && cl > limit as u64
                        {
                            let reply = self.format_error_reply(
                                state,
                                413,
                                ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                                Version::Http2,
                                Some(&head),
                            );
                            self.send_h2_error_reply(state, conn_slot, stream_id, &reply);
                            return;
                        }
                        self.open_h2_stream(
                            state,
                            conn_slot,
                            stream_id,
                            head,
                            method,
                            ordered,
                            max_body_bytes,
                            end_stream,
                            None,
                        );
                    }
                    RouteDecision::AttachSubgraph {
                        method,
                        ordered,
                        receiver,
                    } => {
                        self.open_h2_stream(
                            state,
                            conn_slot,
                            stream_id,
                            head,
                            method,
                            ordered,
                            None,
                            end_stream,
                            Some(receiver),
                        );
                    }
                }
            }
            H2Event::Data {
                stream_id,
                data,
                end_stream,
            } => {
                let Some(gen_id) = state
                    .conns
                    .get(conn_slot)
                    .and_then(|c| c.h2_id_to_gen.get(&stream_id).copied())
                else {
                    return;
                };
                let data_len = data.len();
                let over_limit = {
                    let Some(conn) = state.conns.get_mut(conn_slot) else {
                        return;
                    };
                    let Some(stream) = conn.streams.get_mut(&gen_id) else {
                        return;
                    };
                    stream.body_bytes_seen = stream.body_bytes_seen.saturating_add(data_len);
                    stream
                        .max_body_bytes
                        .is_some_and(|limit| stream.body_bytes_seen > limit)
                };
                if over_limit {
                    let req_head = state
                        .conns
                        .get(conn_slot)
                        .and_then(|c| c.streams.get(&gen_id))
                        .and_then(|s| s.request_head.clone());
                    let reply = self.format_error_reply(
                        state,
                        413,
                        ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                        Version::Http2,
                        req_head.as_ref(),
                    );
                    self.send_h2_error_reply(state, conn_slot, stream_id, &reply);
                    if let Some(conn) = state.conns.get_mut(conn_slot) {
                        conn.h2_id_to_gen.remove(&stream_id);
                        if let Some(s) = conn.streams.remove(&gen_id) {
                            s.close_tx_budget();
                            s.cancel_handle.cancel();
                        }
                    }
                    return;
                }

                let is_streaming = state
                    .conns
                    .get(conn_slot)
                    .and_then(|c| c.streams.get(&gen_id))
                    .is_some_and(|s| s.method.is_client_streaming());

                if is_streaming {
                    let dispatch = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return;
                        };
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return;
                        };
                        if end_stream {
                            stream.request_ended = true;
                        }
                        clone_stream_dispatch(stream)
                    };
                    self.emit_stream_frame_from_dispatch(
                        state,
                        &dispatch,
                        ServerInbound::StreamData {
                            pieces: if data.is_empty() {
                                PieceChain::empty()
                            } else {
                                PieceChain::single(data)
                            },
                            end_stream,
                        },
                        end_stream,
                        data_len as u32,
                    );
                    if end_stream
                        && let Some(conn) = state.conns.get_mut(conn_slot)
                        && conn
                            .streams
                            .get(&gen_id)
                            .is_some_and(|s| s.request_ended && s.response_done)
                    {
                        conn.h2_id_to_gen.remove(&stream_id);
                        if let Some(s) = conn.streams.remove(&gen_id) {
                            s.close_tx_budget();
                            if let Some(src) = &s.subgraph_source {
                                src.complete();
                            }
                        }
                    }
                } else {
                    // For buffered unary/ServerStream requests, credit the H2 stream window as
                    // bounded bytes are accepted so bodies larger than initial_stream_window_bytes
                    // never deadlock waiting for end_stream.
                    let ready_unary = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return;
                        };
                        if let ConnProto::Http2(h2) = &mut conn.proto
                            && data_len > 0
                        {
                            h2.credit_stream_recv(stream_id, data_len as u32);
                        }
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return;
                        };
                        if !data.is_empty() {
                            stream.buffered_body.push(data);
                        }
                        if end_stream {
                            stream.request_ended = true;
                            let head = stream.request_head.clone().expect("unary head saved");
                            let body = take(&mut stream.buffered_body);
                            Some((clone_stream_dispatch(stream), head, body))
                        } else {
                            None
                        }
                    };
                    if let Some((dispatch, head, body)) = ready_unary {
                        self.emit_stream_frame_from_dispatch(
                            state,
                            &dispatch,
                            ServerInbound::Request {
                                head,
                                body,
                                trailers: None,
                            },
                            true,
                            0,
                        );
                    }
                }
            }
            H2Event::Trailers {
                stream_id,
                trailers,
            } => {
                let Some(gen_id) = state
                    .conns
                    .get(conn_slot)
                    .and_then(|c| c.h2_id_to_gen.get(&stream_id).copied())
                else {
                    return;
                };
                let is_streaming = state
                    .conns
                    .get(conn_slot)
                    .and_then(|c| c.streams.get(&gen_id))
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let dispatch = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return;
                        };
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return;
                        };
                        stream.request_ended = true;
                        clone_stream_dispatch(stream)
                    };
                    self.emit_stream_frame_from_dispatch(
                        state,
                        &dispatch,
                        ServerInbound::StreamTrailers { trailers },
                        true,
                        0,
                    );
                    if let Some(conn) = state.conns.get_mut(conn_slot)
                        && conn
                            .streams
                            .get(&gen_id)
                            .is_some_and(|s| s.request_ended && s.response_done)
                    {
                        conn.h2_id_to_gen.remove(&stream_id);
                        if let Some(s) = conn.streams.remove(&gen_id) {
                            s.close_tx_budget();
                            if let Some(src) = &s.subgraph_source {
                                src.complete();
                            }
                        }
                    }
                } else {
                    let ready_unary = {
                        let Some(conn) = state.conns.get_mut(conn_slot) else {
                            return;
                        };
                        let Some(stream) = conn.streams.get_mut(&gen_id) else {
                            return;
                        };
                        stream.request_ended = true;
                        let head = stream.request_head.clone().expect("unary head saved");
                        let body = take(&mut stream.buffered_body);
                        (clone_stream_dispatch(stream), head, body)
                    };
                    let (dispatch, head, body) = ready_unary;
                    self.emit_stream_frame_from_dispatch(
                        state,
                        &dispatch,
                        ServerInbound::Request {
                            head,
                            body,
                            trailers: Some(trailers),
                        },
                        true,
                        0,
                    );
                }
            }
            H2Event::StreamReset {
                stream_id, error, ..
            } => {
                let removed = {
                    let Some(conn) = state.conns.get_mut(conn_slot) else {
                        return;
                    };
                    let Some(gen_id) = conn.h2_id_to_gen.remove(&stream_id) else {
                        return;
                    };
                    conn.streams.remove(&gen_id)
                };
                if let Some(stream) = removed {
                    stream.close_tx_budget();
                    stream.cancel_handle.cancel();
                    if stream.method.is_client_streaming() && !stream.request_ended {
                        self.emit_stream_frame(
                            state,
                            &stream,
                            ServerInbound::StreamAborted {
                                reason: StreamAbortReason::PeerReset(error),
                            },
                            true,
                            0,
                        );
                    }
                    if let Some(src) = &stream.subgraph_source {
                        src.complete();
                    }
                }
            }
            H2Event::GoAway { .. }
            | H2Event::PingAck { .. }
            | H2Event::SettingsAcknowledged
            | H2Event::RemoteSettingsUpdated
            | H2Event::InterimResponse { .. }
            | H2Event::ResponseHeaders { .. } => {}
        }
    }

    #[cfg(feature = "http2")]
    #[allow(clippy::too_many_arguments)]
    fn open_h2_stream(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        stream_id: u32,
        head: RequestHead,
        method: CommunicationMethod,
        ordered: bool,
        max_body_bytes: Option<usize>,
        end_stream: bool,
        subgraph_receiver: Option<Arc<dyn LatticeReceiver>>,
    ) {
        if method.is_server_streaming() || method.is_client_streaming() {
            state.counters.inc_streams();
        }
        if state.conns.get(conn_slot).is_none() {
            return;
        }
        let gen_id = state.alloc_stream_gen();

        let token = StreamToken::new(conn_slot as u32, gen_id);
        let stream_id_hash = mix_with_zero_check(
            token.as_u64() ^ (u64::from(stream_id) << 16) ^ u64::from(self.shard_id),
        );
        let kill_switch = Arc::new(AtomicBool::new(false));
        let draining = Arc::new(AtomicBool::new(false));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            Some(self.frame_control_tx.clone()),
            Some(Arc::clone(&self.wake)),
            Some(Arc::clone(&state.notify_sink)),
        );
        let drain_handle =
            DrainHandle::new(Arc::clone(&draining), Some(Arc::clone(&state.notify_sink)));
        let peer_eof_handle = PeerEofHandle::new(Some(Arc::clone(&state.notify_sink)));
        if state.conns.get(conn_slot).is_some_and(|c| c.peer_eof) {
            peer_eof_handle.mark_peer_eof();
        }
        let tx_budget = if method.is_server_streaming() {
            state.config.max_stream_tx_bytes.map(|cap| {
                let budget = Arc::new(StreamTxBudget::new(
                    cap,
                    Some(Arc::clone(&state.notify_sink)),
                ));
                cancel_handle.attach_tx_budget(&budget);
                budget
            })
        } else {
            None
        };
        let threshold = NonZeroU32::new(state.config.h2.stream_window_update_threshold.max(1))
            .expect("non-zero");
        let credit = Arc::new(StreamCredit::new(
            token,
            threshold,
            self.frame_control_tx.clone(),
            Some(Arc::clone(&self.wake)),
        ));
        let subgraph_source = subgraph_receiver.map(|rx| {
            let src = StreamSourceHandle::new(
                token,
                NonZeroUsize::new(64).unwrap(),
                Some(Arc::clone(&credit)),
                Some(Arc::clone(&self.wake)),
            );
            Arc::clone(&src).add_downstream(rx);
            src
        });

        let stream = ActiveStream {
            token,
            h2_stream_id: Some(stream_id),
            h2_tracked_queued_bytes: 0,
            method,
            ordered,
            stream_id_hash,
            max_body_bytes,
            body_bytes_seen: 0,
            request_head: Some(head.clone()),
            buffered_body: PieceChain::empty(),
            request_ended: end_stream,
            response_head_sent: false,
            response_done: false,
            kill_switch,
            cancel_handle,
            drain_handle,
            peer_eof_handle,
            tx_budget,
            responder_state: ServerResponder::new_shared_state(),
            credit: Some(Arc::clone(&credit)),
            subgraph_source,
        };
        let dispatch = clone_stream_dispatch(&stream);

        if let Some(conn) = state.conns.get_mut(conn_slot) {
            if let ConnProto::Http2(h2) = &mut conn.proto {
                h2.attach_stream_credit(stream_id, credit);
            }
            conn.h2_id_to_gen.insert(stream_id, gen_id);
            conn.streams.insert(gen_id, stream);
        }

        if method.is_client_streaming() {
            self.emit_stream_frame_from_dispatch(
                state,
                &dispatch,
                ServerInbound::StreamOpen { head },
                false,
                0,
            );
            if end_stream {
                self.emit_stream_frame_from_dispatch(
                    state,
                    &dispatch,
                    ServerInbound::StreamData {
                        pieces: PieceChain::empty(),
                        end_stream: true,
                    },
                    true,
                    0,
                );
            }
        } else if end_stream {
            self.emit_stream_frame_from_dispatch(
                state,
                &dispatch,
                ServerInbound::Request {
                    head,
                    body: PieceChain::empty(),
                    trailers: None,
                },
                true,
                0,
            );
        }
    }

    fn on_stream_credit(&self, state: &mut ShardState<H>, token: StreamToken) {
        #[cfg(feature = "http2")]
        {
            let conn_slot = token.conn_slot() as usize;
            let gen_id = token.stream_gen_id();
            let Some(conn) = state.conns.get_mut(conn_slot) else {
                return;
            };
            let Some(sid) = conn.streams.get(&gen_id).and_then(|s| s.h2_stream_id) else {
                return;
            };
            if let ConnProto::Http2(h2) = &mut conn.proto {
                let _ = h2.drain_stream_credit(sid);
            }
        }
        #[cfg(not(feature = "http2"))]
        {
            let _ = (state, token);
        }
    }

    fn on_stream_state_changed(&self, state: &mut ShardState<H>, token: StreamToken) {
        let conn_slot = token.conn_slot() as usize;
        let gen_id = token.stream_gen_id();
        if let Some(conn) = state.conns.get(conn_slot)
            && let Some(stream) = conn.streams.get(&gen_id)
            && stream.cancel_handle.is_canceled()
        {
            stream.close_tx_budget();
        }
    }

    fn on_fail_from_frame(
        &self,
        state: &mut ShardState<H>,
        token: StreamToken,
        origin: ServerErrorOrigin,
    ) {
        let conn_slot = token.conn_slot() as usize;
        let gen_id = token.stream_gen_id();

        let (already_sent, response_done, version, req_head, h2_sid) = {
            let Some(conn) = state.conns.get(conn_slot) else {
                return;
            };
            let Some(stream) = conn.streams.get(&gen_id) else {
                return;
            };
            let ver = match &conn.proto {
                ConnProto::Http1(_) => Version::Http11,
                #[cfg(feature = "http2")]
                ConnProto::Http2(_) => Version::Http2,
                #[cfg(any(feature = "tls", feature = "http2"))]
                _ => Version::Http11,
            };
            #[cfg(feature = "http2")]
            let sid = stream.h2_stream_id;
            #[cfg(not(feature = "http2"))]
            let sid: Option<u32> = None;
            (
                stream.response_head_sent,
                stream.response_done,
                ver,
                stream.request_head.clone(),
                sid,
            )
        };

        if response_done {
            if let Some(conn) = state.conns.get_mut(conn_slot) {
                let request_ended = if let Some(s) = conn.streams.remove(&gen_id) {
                    s.close_tx_budget();
                    if !s.request_ended {
                        s.cancel_handle.cancel();
                    }
                    if let Some(src) = &s.subgraph_source {
                        src.complete();
                    }
                    s.request_ended
                } else {
                    true
                };
                match &mut conn.proto {
                    ConnProto::Http1(h1) => {
                        if !request_ended {
                            h1.mark_closing();
                            conn.h1_active_gen = None;
                            conn.closing_after_tx = true;
                        }
                    }
                    #[cfg(feature = "http2")]
                    ConnProto::Http2(h2) => {
                        if let Some(sid) = h2_sid {
                            conn.h2_id_to_gen.remove(&sid);
                            if !request_ended {
                                h2.stop_recv_after_response(sid, H2ErrorCode::NoError);
                            }
                        }
                    }
                    #[cfg(any(feature = "tls", feature = "http2"))]
                    _ => {}
                }
            }
            return;
        }

        if already_sent {
            // Headers were already committed: cut H1 connection or reset H2 stream.
            if let Some(conn) = state.conns.get_mut(conn_slot) {
                if let Some(s) = conn.streams.remove(&gen_id) {
                    s.close_tx_budget();
                    s.cancel_handle.cancel();
                    if let Some(src) = &s.subgraph_source {
                        src.complete();
                    }
                }
                match &mut conn.proto {
                    ConnProto::Http1(h1) => {
                        h1.mark_closing();
                        conn.h1_active_gen = None;
                        conn.closing_after_tx = true;
                    }
                    #[cfg(feature = "http2")]
                    ConnProto::Http2(h2) => {
                        if let Some(sid) = h2_sid {
                            conn.h2_id_to_gen.remove(&sid);
                            let _ = h2.reset_stream(sid, H2ErrorCode::InternalError);
                        }
                    }
                    #[cfg(any(feature = "tls", feature = "http2"))]
                    _ => {}
                }
            }
            return;
        }

        let reply = self.format_error_reply(state, 500, origin, version, req_head.as_ref());
        if let Some(_sid) = h2_sid {
            #[cfg(feature = "http2")]
            self.send_h2_error_reply(state, conn_slot, _sid, &reply);
            if let Some(conn) = state.conns.get_mut(conn_slot) {
                #[cfg(feature = "http2")]
                conn.h2_id_to_gen.remove(&_sid);
                let mut request_ended = true;
                if let Some(s) = conn.streams.remove(&gen_id) {
                    s.close_tx_budget();
                    request_ended = s.request_ended;
                    if !s.request_ended {
                        s.cancel_handle.cancel();
                    }
                    if let Some(src) = &s.subgraph_source {
                        src.complete();
                    }
                }
                #[cfg(feature = "http2")]
                if !request_ended && let ConnProto::Http2(h2) = &mut conn.proto {
                    h2.stop_recv_after_response(_sid, H2ErrorCode::NoError);
                }
                #[cfg(not(feature = "http2"))]
                let _ = request_ended;
            }
        } else if let Some(conn) = state.conns.get_mut(conn_slot) {
            let force_close = conn.streams.get(&gen_id).is_some_and(|s| !s.request_ended);
            if let Some(h1) = conn.proto.h1_mut() {
                let _ = h1.encode_error_reply(&reply, force_close, &mut conn.tx_plain);
                if !h1.should_keep_alive() {
                    conn.closing_after_tx = true;
                }
            }
            if let Some(s) = conn.streams.remove(&gen_id) {
                s.close_tx_budget();
                if force_close {
                    s.cancel_handle.cancel();
                }
                if let Some(src) = &s.subgraph_source {
                    src.complete();
                }
            }
            conn.h1_active_gen = None;
            if conn.peer_eof && conn.rx_leftover.is_empty() {
                conn.closing_after_tx = true;
            }
            if !conn.closing_after_tx {
                self.pump_h1_rx(state, conn_slot);
            }
        }
    }

    fn on_outbound_cmd(&self, state: &mut ShardState<H>, cmd: OutboundCmd) {
        let token = outbound_cmd_token(&cmd);
        let conn_slot = token.conn_slot() as usize;
        let gen_id = token.stream_gen_id();

        let is_h1 = state
            .conns
            .get(conn_slot)
            .is_some_and(|c| matches!(c.proto, ConnProto::Http1(_)));

        if is_h1 {
            self.on_h1_outbound_cmd(state, conn_slot, gen_id, cmd);
        } else {
            #[cfg(feature = "http2")]
            self.on_h2_outbound_cmd(state, conn_slot, gen_id, cmd);
        }
    }

    fn on_h1_outbound_cmd(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        gen_id: u32,
        cmd: OutboundCmd,
    ) {
        let mut finished_h1_request = false;
        match cmd {
            OutboundCmd::Respond {
                mut head,
                body,
                end_stream,
                ..
            } => {
                self.maybe_inject_alt_svc(state, &mut head);
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.h1_active_gen != Some(gen_id) {
                    return;
                }
                let mut request_ended = true;
                if let Some(s) = conn.streams.get_mut(&gen_id) {
                    request_ended = s.request_ended;
                    s.response_head_sent = true;
                    s.response_done = end_stream;
                }
                if let Some(h1) = conn.proto.h1_mut() {
                    if end_stream && !request_ended && head.status >= 200 {
                        h1.mark_closing();
                    }
                    if h1.encode_response(&head, body, &mut conn.tx_plain).is_err() {
                        h1.mark_closing();
                        conn.closing_after_tx = true;
                    }
                    if end_stream {
                        finished_h1_request = true;
                        if !h1.should_keep_alive() {
                            conn.closing_after_tx = true;
                        }
                    }
                }
            }
            OutboundCmd::OpenStream { mut head, .. } => {
                self.maybe_inject_alt_svc(state, &mut head);
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.h1_active_gen != Some(gen_id) {
                    return;
                }
                if let Some(s) = conn.streams.get_mut(&gen_id) {
                    s.response_head_sent = true;
                }
                if let Some(h1) = conn.proto.h1_mut() {
                    if h1
                        .encode_chunked_response_head(&head, &mut conn.tx_plain)
                        .is_err()
                    {
                        h1.mark_closing();
                        conn.closing_after_tx = true;
                    } else {
                        conn.h1_chunked_response = true;
                    }
                }
            }
            OutboundCmd::SendPieces { pieces, .. } => {
                let n = pieces.len_bytes();
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.h1_active_gen != Some(gen_id) || !conn.h1_chunked_response {
                    if let Some(stream) = conn.streams.get(&gen_id)
                        && let Some(budget) = &stream.tx_budget
                    {
                        budget.release(n);
                    }
                    return;
                }
                let budget = conn.streams.get(&gen_id).and_then(|s| s.tx_budget.clone());
                if let Some(h1) = conn.proto.h1_mut() {
                    h1.encode_response_chunk(pieces, &mut conn.tx_plain);
                    if let Some(budget) = budget
                        && n > 0
                    {
                        let plain_end = conn.tx_plain_end();
                        conn.pending_plain_credits.push_back((plain_end, budget, n));
                    }
                } else if let Some(budget) = budget {
                    budget.release(n);
                }
            }
            OutboundCmd::SendTrailers { trailers, .. } => {
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.h1_active_gen != Some(gen_id) || !conn.h1_chunked_response {
                    return;
                }
                if let Some(h1) = conn.proto.h1_mut() {
                    if h1
                        .encode_response_trailers(Some(&trailers), &mut conn.tx_plain)
                        .is_err()
                    {
                        h1.mark_closing();
                        conn.closing_after_tx = true;
                    }
                    if !h1.should_keep_alive() {
                        conn.closing_after_tx = true;
                    }
                }
                conn.h1_chunked_response = false;
                finished_h1_request = true;
            }
            OutboundCmd::Complete { .. } => {
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.h1_active_gen != Some(gen_id) || !conn.h1_chunked_response {
                    return;
                }
                if let Some(h1) = conn.proto.h1_mut() {
                    if h1
                        .encode_response_trailers(None, &mut conn.tx_plain)
                        .is_err()
                    {
                        h1.mark_closing();
                        conn.closing_after_tx = true;
                    }
                    if !h1.should_keep_alive() {
                        conn.closing_after_tx = true;
                    }
                }
                conn.h1_chunked_response = false;
                finished_h1_request = true;
            }
            OutboundCmd::Reset { .. } => {
                if let Some(conn) = state.conns.get_mut(conn_slot) {
                    if let Some(s) = conn.streams.remove(&gen_id) {
                        s.close_tx_budget();
                        s.cancel_handle.cancel();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                    conn.h1_active_gen = None;
                    conn.closing_after_tx = true;
                    if let Some(h1) = conn.proto.h1_mut() {
                        h1.mark_closing();
                    }
                }
                return;
            }
            OutboundCmd::SendError {
                status,
                headers,
                body,
                ..
            } => {
                let reply = ErrorReply {
                    status,
                    headers,
                    body,
                };
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.h1_active_gen != Some(gen_id) {
                    return;
                }
                let force_close = conn.streams.get(&gen_id).is_some_and(|s| !s.request_ended);
                if let Some(h1) = conn.proto.h1_mut() {
                    let _ = h1.encode_error_reply(&reply, force_close, &mut conn.tx_plain);
                    if !h1.should_keep_alive() {
                        conn.closing_after_tx = true;
                    }
                }
                finished_h1_request = true;
            }
        }

        if finished_h1_request {
            let should_pump_next = {
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if let Some(s) = conn.streams.remove(&gen_id) {
                    s.close_tx_budget();
                    if !s.request_ended {
                        s.cancel_handle.cancel();
                    }
                    if let Some(src) = &s.subgraph_source {
                        src.complete();
                    }
                }
                conn.h1_active_gen = None;
                if conn.peer_eof && conn.rx_leftover.is_empty() {
                    conn.closing_after_tx = true;
                }
                !conn.closing_after_tx && !conn.rx_leftover.is_empty()
            };
            if should_pump_next {
                self.pump_h1_rx(state, conn_slot);
            }
        }
    }

    #[cfg(feature = "http2")]
    fn on_h2_outbound_cmd(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        gen_id: u32,
        cmd: OutboundCmd,
    ) {
        let Some(stream_id) = state
            .conns
            .get(conn_slot)
            .and_then(|c| c.streams.get(&gen_id))
            .and_then(|s| s.h2_stream_id)
        else {
            return;
        };

        let mut finished = false;
        let mut force_remove = false;
        let mut cancel_stream = false;
        match cmd {
            OutboundCmd::Respond {
                mut head,
                body,
                end_stream,
                ..
            } => {
                self.maybe_inject_alt_svc(state, &mut head);
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if let Some(s) = conn.streams.get_mut(&gen_id) {
                    s.response_head_sent = true;
                    s.response_done = end_stream;
                }
                if let ConnProto::Http2(h2) = &mut conn.proto {
                    let has_body = !body.is_empty();
                    if h2
                        .send_response(stream_id, &head, end_stream && !has_body)
                        .is_ok()
                        && has_body
                    {
                        let _ = h2.send_data(stream_id, body, end_stream);
                    }
                }
                finished = end_stream;
            }
            OutboundCmd::OpenStream { mut head, .. } => {
                self.maybe_inject_alt_svc(state, &mut head);
                let Some(conn) = state.conns.get_mut(conn_slot) else {
                    return;
                };
                if let Some(s) = conn.streams.get_mut(&gen_id) {
                    s.response_head_sent = true;
                }
                if let ConnProto::Http2(h2) = &mut conn.proto {
                    let _ = h2.send_response(stream_id, &head, false);
                }
            }
            OutboundCmd::SendPieces { pieces, .. } => {
                let n = pieces.len_bytes();
                if let Some(conn) = state.conns.get_mut(conn_slot) {
                    let sent = if let ConnProto::Http2(h2) = &mut conn.proto {
                        h2.send_data(stream_id, pieces, false).is_ok()
                    } else {
                        false
                    };
                    if let Some(s) = conn.streams.get_mut(&gen_id) {
                        if sent {
                            s.h2_tracked_queued_bytes = s.h2_tracked_queued_bytes.saturating_add(n);
                        } else if let Some(budget) = &s.tx_budget {
                            budget.release(n);
                        }
                    }
                }
            }
            OutboundCmd::SendTrailers { trailers, .. } => {
                if let Some(conn) = state.conns.get_mut(conn_slot)
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    let _ = h2.send_trailers(stream_id, &trailers);
                }
                finished = true;
            }
            OutboundCmd::Complete { .. } => {
                if let Some(conn) = state.conns.get_mut(conn_slot)
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    let _ = h2.send_data(stream_id, PieceChain::empty(), true);
                }
                finished = true;
            }
            OutboundCmd::Reset { error, .. } => {
                if let Some(conn) = state.conns.get_mut(conn_slot)
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    let _ = h2.reset_stream(stream_id, H2ErrorCode::from_protocol_error(error));
                }
                finished = true;
                force_remove = true;
                cancel_stream = true;
            }
            OutboundCmd::SendError {
                status,
                headers,
                body,
                ..
            } => {
                let mut request_ended = true;
                if let Some(conn) = state.conns.get_mut(conn_slot)
                    && let Some(s) = conn.streams.get_mut(&gen_id)
                {
                    request_ended = s.request_ended;
                    s.response_head_sent = true;
                }
                let reply = ErrorReply {
                    status,
                    headers,
                    body,
                };
                self.send_h2_error_reply(state, conn_slot, stream_id, &reply);
                if !request_ended
                    && let Some(conn) = state.conns.get_mut(conn_slot)
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    h2.stop_recv_after_response(stream_id, H2ErrorCode::NoError);
                }
                finished = true;
                force_remove = true;
                cancel_stream = !request_ended;
            }
        }

        if finished && let Some(conn) = state.conns.get_mut(conn_slot) {
            if let Some(s) = conn.streams.get_mut(&gen_id) {
                s.response_done = true;
                s.h2_tracked_queued_bytes = 0;
                s.close_tx_budget();
            }
            let can_remove = force_remove
                || conn
                    .streams
                    .get(&gen_id)
                    .is_some_and(|s| s.request_ended || !s.method.is_client_streaming());
            if can_remove {
                conn.h2_id_to_gen.remove(&stream_id);
                if let Some(s) = conn.streams.remove(&gen_id) {
                    if cancel_stream {
                        s.cancel_handle.cancel();
                    }
                    if let Some(src) = &s.subgraph_source {
                        src.complete();
                    }
                }
            }
        }
    }

    #[cfg(feature = "http2")]
    fn send_h2_error_reply(
        &self,
        state: &mut ShardState<H>,
        conn_slot: usize,
        stream_id: u32,
        reply: &ErrorReply,
    ) {
        let mut head = ResponseHead::new(reply.status).with_version(Version::Http2);
        head.headers = reply.headers.clone();
        self.maybe_inject_alt_svc(state, &mut head);
        if let Some(conn) = state.conns.get_mut(conn_slot)
            && let ConnProto::Http2(h2) = &mut conn.proto
        {
            let has_body = !reply.body.is_empty();
            if h2.send_response(stream_id, &head, !has_body).is_ok() && has_body {
                let _ = h2.send_data(stream_id, reply.body.clone(), true);
            }
        }
    }

    fn format_error_reply(
        &self,
        state: &ShardState<H>,
        status: u16,
        origin: ServerErrorOrigin,
        version: Version,
        request_head: Option<&RequestHead>,
    ) -> ErrorReply {
        let ctx = ErrorReplyContext {
            status,
            origin,
            version,
            request_head,
        };
        let formatted = invoke_error_formatter(state.config.error_formatter.as_ref(), &ctx);
        if formatted.fallback.is_some() {
            state.counters.inc_error_format_fallbacks();
        }
        formatted.reply
    }

    fn maybe_inject_alt_svc(&self, state: &ShardState<H>, head: &mut ResponseHead) {
        if let Some(alt_svc) = &state.config.alt_svc
            && head.status >= 200
            && head.headers.get_known(KnownHeader::AltSvc).is_none()
        {
            head.headers.push(KnownHeader::AltSvc, alt_svc.clone());
        }
    }

    fn emit_stream_frame(
        &self,
        state: &mut ShardState<H>,
        stream: &ActiveStream,
        inbound: ServerInbound,
        end_of_stream: bool,
        consumed_bytes: u32,
    ) {
        let dispatch = clone_stream_dispatch(stream);
        self.emit_stream_frame_from_dispatch(
            state,
            &dispatch,
            inbound,
            end_of_stream,
            consumed_bytes,
        );
    }

    fn emit_stream_frame_from_dispatch(
        &self,
        state: &mut ShardState<H>,
        dispatch: &StreamDispatchInfo,
        inbound: ServerInbound,
        end_of_stream: bool,
        consumed_bytes: u32,
    ) {
        let Some(service) = state.service.clone() else {
            return;
        };
        let responder = ServerResponder::new(
            dispatch.token,
            dispatch.method,
            self.outbound_tx.clone(),
            self.frame_control_tx.clone(),
            Some(Arc::clone(&self.wake)),
            dispatch.cancel_handle.clone(),
            dispatch.drain_handle.clone(),
            Arc::clone(&dispatch.responder_state),
        )
        .with_peer_eof(dispatch.peer_eof_handle.clone())
        .with_tx_budget(dispatch.tx_budget.clone());
        let rng_seed = state.next_rng();
        let frame = checkout_http_frame(
            &mut state.frame_manager,
            HttpFrameDispatch {
                context: service,
                method: dispatch.method,
                stream_token: dispatch.token,
                stream_id_hash: dispatch.stream_id_hash,
                ordered: dispatch.ordered,
                end_of_stream,
                consumed_bytes,
                kill_switch: Some(Arc::clone(&dispatch.kill_switch)),
                rng_seed,
                inbound,
                responder,
                credit: dispatch.credit.clone(),
            },
        );
        let boxed = frame.into_box();
        if let Some(src) = &dispatch.subgraph_source {
            let _ = src.enqueue(boxed);
        } else {
            state.ready_frames.push_back(boxed);
        }
    }

    fn drive_conn(self: &Arc<Self>, state: &mut ShardState<H>, conn_slot: usize) {
        let Some(io) = state.io.upgrade() else {
            if let Some(mut conn) = state.conns.remove(conn_slot) {
                for stream in conn.streams.values() {
                    stream.close_tx_budget();
                    stream.cancel_handle.cancel();
                }
                conn.clear_pending_tx_credits();
                conn.clear_in_flight_rx();
                conn.transport.close_socket(None);
                state.counters.release_tcp_connection();
            }
            return;
        };

        // 1. Poll H2 outbound frames into `tx_plain` and check H2 drain completion.
        #[cfg(feature = "http2")]
        if let Some(conn) = state.conns.get_mut(conn_slot)
            && let ConnProto::Http2(h2) = &mut conn.proto
        {
            let mut wrote_any = false;
            while h2.has_pending_write() && conn.tx_plain.len_bytes() < 256 * 1024 {
                let wrote = h2.poll_write(&mut conn.tx_plain, 64 * 1024);
                if wrote == 0 {
                    break;
                }
                wrote_any = true;
            }
            if wrote_any {
                let plain_end = conn
                    .tx_plain_consumed
                    .saturating_add(conn.tx_plain.len_bytes() as u64);
                for stream in conn.streams.values_mut() {
                    if stream.h2_tracked_queued_bytes > 0
                        && let Some(sid) = stream.h2_stream_id
                    {
                        let still_in_h2 = h2.stream_outbound_data_bytes(sid);
                        if still_in_h2 < stream.h2_tracked_queued_bytes {
                            let drained_body = stream.h2_tracked_queued_bytes - still_in_h2;
                            stream.h2_tracked_queued_bytes = still_in_h2;
                            if let Some(budget) = &stream.tx_budget {
                                conn.pending_plain_credits.push_back((
                                    plain_end,
                                    Arc::clone(budget),
                                    drained_body,
                                ));
                            }
                        }
                    }
                }
            }
            if h2.is_drained() && !h2.has_pending_write() {
                conn.closing_after_tx = true;
            }
        }

        // 2. For TLS userspace / DrainingForKtls: encrypt `tx_plain` -> `tx_wire`, attempt kTLS
        //    cutover when all 5 preconditions hold, and queue close_notify when closing.
        #[cfg(feature = "tls")]
        self.drive_tls_stage(state, conn_slot, &io);

        // 3. For plain TCP or kTLS KernelOffload: move `tx_plain` straight to `tx_wire`.
        if let Some(conn) = state.conns.get_mut(conn_slot)
            && conn.transport.writes_plain_directly()
            && !conn.tx_plain.is_empty()
        {
            let plain = take(&mut conn.tx_plain);
            conn.tx_plain_consumed = conn
                .tx_plain_consumed
                .saturating_add(plain.len_bytes() as u64);
            conn.tx_wire.push_chain(plain);
            conn.promote_plain_credits_to_wire();
        }

        // 4. Submit coalesced vectored TX (or kTLS control alert) if none is in flight.
        self.try_submit_tx(state, conn_slot, &io);

        // 5. If closing_after_tx with nothing left to send, cancel any in-flight RX read so the
        //    socket reaps and closes promptly.
        if let Some(conn) = state.conns.get_mut(conn_slot)
            && conn.closing_after_tx
            && conn.tx_plain.is_empty()
            && conn.tx_wire.is_empty()
            && conn.in_flight_tx.is_none()
            && !conn.tls_needs_close_flush()
        {
            cancel_rx_op(conn, Some(&io));
        }

        // 6. Arm RX read if needed and none is in flight.
        self.try_submit_rx(state, conn_slot, &io);

        // 7. Reclaim finished / aborted connection once zero AsyncIo ops remain on its socket.
        let remove = state
            .conns
            .get(conn_slot)
            .is_some_and(TcpConnState::can_remove);
        if remove && let Some(mut conn) = state.conns.remove(conn_slot) {
            for stream in conn.streams.values() {
                stream.close_tx_budget();
                stream.cancel_handle.cancel();
                if let Some(src) = &stream.subgraph_source {
                    src.complete();
                }
            }
            conn.clear_pending_tx_credits();
            conn.clear_in_flight_rx();
            conn.transport.close_socket(Some(&io));
            state.counters.release_tcp_connection();
        }
    }

    #[cfg(feature = "tls")]
    fn drive_tls_stage(&self, state: &mut ShardState<H>, conn_slot: usize, io: &AsyncIo) {
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        let mut consumed_plain = 0usize;
        {
            let TcpTransport::Tls {
                sock,
                driver,
                pending_control_alert,
                close_notify_sent,
            } = &mut conn.transport
            else {
                return;
            };

            match driver.phase() {
                TlsPhase::Handshaking => {
                    drain_tls_outbound(driver, &mut conn.tx_wire);
                }
                TlsPhase::DrainingForKtls => {
                    // Flush remaining handshake/ticket bytes first; keep HTTP `tx_plain` queued until
                    // cutover completes (or falls back to userspace).
                    drain_tls_outbound(driver, &mut conn.tx_wire);
                    let tx_busy = conn.in_flight_tx.is_some() || !conn.tx_wire.is_empty();
                    let rx_busy = conn.in_flight_rx.is_some();
                    if driver.can_cutover_to_ktls(tx_busy, rx_busy)
                        && let Some(owned_sock) = sock.take()
                    {
                        match driver.try_cutover_to_ktls(io, owned_sock, false, false) {
                            Ok(CutoverOutcome::KernelOffload) => {
                                state.counters.inc_ktls_active();
                            }
                            Ok(CutoverOutcome::FallbackUserspace(returned_sock)) => {
                                *sock = Some(returned_sock);
                                state.counters.inc_ktls_fallbacks();
                                consumed_plain = encrypt_plain_to_wire(
                                    driver,
                                    &mut conn.tx_plain,
                                    &mut conn.tx_wire,
                                );
                            }
                            Ok(CutoverOutcome::NotReady(returned_sock)) => {
                                *sock = Some(returned_sock);
                            }
                            Err((_, returned_sock)) => {
                                *sock = Some(returned_sock);
                                state.counters.inc_tls_errors();
                                conn.abort_now = true;
                                conn.closing_after_tx = true;
                            }
                        }
                    }
                }
                TlsPhase::Userspace => {
                    consumed_plain =
                        encrypt_plain_to_wire(driver, &mut conn.tx_plain, &mut conn.tx_wire);
                    if conn.closing_after_tx && conn.tx_plain.is_empty() && !*close_notify_sent {
                        *close_notify_sent = true;
                        driver.queue_close_notify();
                        drain_tls_outbound(driver, &mut conn.tx_wire);
                    }
                }
                TlsPhase::KernelOffload => {
                    if conn.closing_after_tx
                        && conn.tx_plain.is_empty()
                        && conn.tx_wire.is_empty()
                        && conn.in_flight_tx.is_none()
                        && !*close_notify_sent
                        && pending_control_alert.is_none()
                    {
                        *pending_control_alert = Some(CLOSE_NOTIFY_ALERT);
                    }
                }
                TlsPhase::CuttingOver => {}
            }
        }
        if consumed_plain > 0 {
            conn.tx_plain_consumed = conn.tx_plain_consumed.saturating_add(consumed_plain as u64);
            conn.promote_plain_credits_to_wire();
        }
    }

    fn try_submit_tx(self: &Arc<Self>, state: &mut ShardState<H>, conn_slot: usize, io: &AsyncIo) {
        let write_limit = state.config.write_limit;
        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        if conn.in_flight_tx.is_some() || conn.abort_now {
            return;
        }
        let conn_gen = conn.conn_gen;

        // Priority 1: Vectored data write (`tx_wire`).
        if !conn.tx_wire.is_empty() {
            let mut vbuf = VectoredBuf::new();
            let drained = conn.tx_wire.drain_into_vectored(&mut vbuf, usize::MAX);
            if drained == 0 {
                return;
            }
            let frame = ConnSendVecIoFrame::new(self, conn_slot, conn_gen);
            let res = match &conn.transport {
                TcpTransport::Plain(Some(sock)) => io.send_vectored_frame_with(
                    raw_sock(sock),
                    vbuf,
                    OpOptions { limit: write_limit },
                    frame,
                ),
                #[cfg(feature = "tls")]
                TcpTransport::Tls {
                    sock: Some(sock), ..
                } => io.send_vectored_frame_with(
                    raw_sock(sock),
                    vbuf,
                    OpOptions { limit: write_limit },
                    frame,
                ),
                #[cfg(feature = "tls")]
                TcpTransport::Tls { driver, .. } if driver.ktls_sock().is_some() => io
                    .send_vectored_frame_with(
                        driver.ktls_sock().expect("checked"),
                        vbuf,
                        OpOptions { limit: write_limit },
                        frame,
                    ),
                _ => {
                    let mut frame = frame;
                    frame.disarm();
                    conn.abort_now = true;
                    return;
                }
            };
            match res {
                Ok(op_id) => {
                    conn.tx_wire_submitted = conn.tx_wire_submitted.saturating_add(drained as u64);
                    conn.in_flight_tx = Some(op_id);
                    state.in_flight_ops += 1;
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    conn.abort_now = true;
                }
            }
        } else {
            // Priority 2: kTLS outbound control alert (`close_notify` or `unexpected_message`).
            #[cfg(feature = "tls")]
            if let TcpTransport::Tls {
                driver,
                pending_control_alert,
                close_notify_sent,
                ..
            } = &mut conn.transport
                && let Some(alert) = pending_control_alert.take()
                && let Some(ktls) = driver.ktls_sock()
            {
                let frame = ConnSendControlIoFrame::new(self, conn_slot, conn_gen);
                let buf = IoBuf {
                    bytes: alert.to_vec(),
                    filled: alert.len(),
                };
                match io.send_tls_control_frame_with(
                    ktls,
                    TlsRecordType::ALERT,
                    buf,
                    OpOptions { limit: write_limit },
                    frame,
                ) {
                    Ok(op_id) => {
                        if alert == CLOSE_NOTIFY_ALERT {
                            *close_notify_sent = true;
                        }
                        conn.in_flight_tx = Some(op_id);
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        conn.abort_now = true;
                    }
                }
            }
        }
    }

    fn try_submit_rx(self: &Arc<Self>, state: &mut ShardState<H>, conn_slot: usize, io: &AsyncIo) {
        let read_chunk = state.config.read_chunk;
        let idle_limit = state.config.idle_limit;
        let header_limit = state.config.header_read_limit;
        let body_limit = state.config.body_read_limit;
        #[cfg(feature = "tls")]
        let tls_handshake_limit = state.current_tls.as_ref().and_then(|t| t.handshake_limit());

        let Some(conn) = state.conns.get_mut(conn_slot) else {
            return;
        };
        if conn.abort_now || conn.peer_eof || conn.closing_after_tx {
            return;
        }
        let limit = conn.rx_read_limit(
            idle_limit,
            header_limit,
            body_limit,
            #[cfg(feature = "tls")]
            tls_handshake_limit,
        );
        if let Some(op_id) = conn.in_flight_rx {
            if limit != conn.in_flight_rx_limit && !conn.in_flight_rx_canceling {
                io.cancel(op_id);
                conn.in_flight_rx_canceling = true;
            }
            return;
        }
        let conn_gen = conn.conn_gen;

        match &conn.transport {
            TcpTransport::Plain(Some(sock)) => {
                let raw = raw_sock(sock);
                let buf = IoBuf {
                    bytes: vec![0u8; read_chunk],
                    filled: 0,
                };
                let frame = ConnRecvIoFrame::new(self, conn_slot, conn_gen);
                match io.recv_frame_with(raw, buf, OpOptions { limit }, frame) {
                    Ok(op_id) => {
                        conn.in_flight_rx = Some(op_id);
                        conn.in_flight_rx_limit = limit;
                        conn.in_flight_rx_canceling = false;
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        conn.abort_now = true;
                    }
                }
            }
            #[cfg(feature = "tls")]
            TcpTransport::Tls { sock, driver, .. } => match driver.phase() {
                TlsPhase::Handshaking | TlsPhase::Userspace => {
                    let Some(sock) = sock.as_ref() else {
                        return;
                    };
                    let buf = IoBuf {
                        bytes: vec![0u8; read_chunk],
                        filled: 0,
                    };
                    let frame = ConnRecvIoFrame::new(self, conn_slot, conn_gen);
                    match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            conn.in_flight_rx = Some(op_id);
                            conn.in_flight_rx_limit = limit;
                            conn.in_flight_rx_canceling = false;
                            state.in_flight_ops += 1;
                        }
                        Err(mut refused) => {
                            refused.then.disarm();
                            conn.abort_now = true;
                        }
                    }
                }
                TlsPhase::DrainingForKtls => {
                    // Only read the exact missing bytes of a straddling record; once empty,
                    // withhold plain reads so kTLS cutover can proceed race-free.
                    let missing = match driver.missing_record_bytes() {
                        Ok(Some(n)) => n,
                        Ok(None) => return,
                        Err(_) => {
                            state.counters.inc_tls_errors();
                            conn.abort_now = true;
                            return;
                        }
                    };
                    let Some(sock) = sock.as_ref() else {
                        return;
                    };
                    let buf = IoBuf {
                        bytes: vec![0u8; missing],
                        filled: 0,
                    };
                    let frame = ConnRecvIoFrame::new(self, conn_slot, conn_gen);
                    match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            conn.in_flight_rx = Some(op_id);
                            conn.in_flight_rx_limit = limit;
                            conn.in_flight_rx_canceling = false;
                            state.in_flight_ops += 1;
                        }
                        Err(mut refused) => {
                            refused.then.disarm();
                            conn.abort_now = true;
                        }
                    }
                }
                TlsPhase::KernelOffload => {
                    if driver.is_rx_stopped_on_key_update() {
                        return;
                    }
                    let Some(ktls) = driver.ktls_sock() else {
                        return;
                    };
                    let buf = IoBuf {
                        bytes: vec![0u8; read_chunk],
                        filled: 0,
                    };
                    let frame = ConnRecvTlsIoFrame::new(self, conn_slot, conn_gen);
                    match io.recv_tls_frame_with(ktls, buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            conn.in_flight_rx = Some(op_id);
                            conn.in_flight_rx_limit = limit;
                            conn.in_flight_rx_canceling = false;
                            state.in_flight_ops += 1;
                        }
                        Err(mut refused) => {
                            refused.then.disarm();
                            conn.abort_now = true;
                        }
                    }
                }
                TlsPhase::CuttingOver => {}
            },
            _ => {}
        }
    }

    fn maybe_finish_shard(&self, state: &mut ShardState<H>) {
        if state.completed {
            return;
        }
        let should_complete = if self.single_connection {
            (state.ever_accepted || state.stop_policy.is_some())
                && state.conns.is_empty()
                && state.in_flight_ops == 0
                && state.ready_frames.is_empty()
        } else {
            state.stop_policy.is_some()
                && state.conns.is_empty()
                && state.in_flight_ops == 0
                && state.ready_frames.is_empty()
        };
        if !should_complete {
            return;
        }

        state.completed = true;
        // Release any unaccepted sockets that raced shard completion.
        let io_ref = state.io.upgrade();
        while let Some(ev) = state.control_rx.poll() {
            if let ShardControl::AcceptSocket(sock) = ev {
                if let Some(io) = &io_ref {
                    io.forget_socket(raw_sock(&sock));
                }
                state.counters.release_tcp_connection();
                drop(sock);
            }
        }
        drop(io_ref);
        state.service = None;
        state.io = Weak::new();
        self.has_ready_frames.store(false, Ordering::Release);
        self.downstream.complete();
        state.barrier.component_done();
    }
}

impl<H: HttpService> ConnGroupSource<H> {
    /// Whether no event, command or ready frame is waiting for a pump.
    fn idle(&self) -> bool {
        self.events_pending.load(Ordering::Acquire) == 0
            && self.control_tx.is_empty()
            && self.frame_control_tx.is_empty()
            && self.outbound_tx.is_empty()
            && !self.has_ready_frames.load(Ordering::Acquire)
    }

    /// Whether a timeout is due. The caller holds the key, so no `pump` is inside the state.
    fn deadline_passed(&self) -> bool {
        let state = self.state.enter();
        state
            .timeouts
            .next_deadline()
            .is_some_and(|at| at <= state.clock.now())
    }
}

impl<H: HttpService> LatticeSource for ConnGroupSource<H> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let _ = self
            .demand
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                Some(cur.saturating_add(demand))
            });

        if self.idle() && !self.stop.stop_started() {
            return;
        }
        let Some(downstream) = self.downstream.receiver() else {
            return;
        };
        let Some(mut key) = self.key.take() else {
            return;
        };
        if self.idle() && !self.deadline_passed() {
            self.key.home(key);
            return;
        }
        let seed = self.frame_seed.fetch_add(1, Ordering::Relaxed);
        key.header_mut().randomize_hash(seed.wrapping_add(1));
        downstream.push(key.into_box());
    }

    fn complete(&self) {
        self.downstream.complete();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }
}

// ============================================================================
// Helper functions
// ============================================================================

struct StreamDispatchInfo {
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
}

fn clone_stream_dispatch(stream: &ActiveStream) -> StreamDispatchInfo {
    StreamDispatchInfo {
        token: stream.token,
        method: stream.method,
        ordered: stream.ordered,
        stream_id_hash: stream.stream_id_hash,
        kill_switch: Arc::clone(&stream.kill_switch),
        cancel_handle: stream.cancel_handle.clone(),
        drain_handle: stream.drain_handle.clone(),
        peer_eof_handle: stream.peer_eof_handle.clone(),
        tx_budget: stream.tx_budget.clone(),
        responder_state: Arc::clone(&stream.responder_state),
        credit: stream.credit.clone(),
        subgraph_source: stream.subgraph_source.clone(),
    }
}

fn outbound_cmd_token(cmd: &OutboundCmd) -> StreamToken {
    match cmd {
        OutboundCmd::Respond { token, .. }
        | OutboundCmd::OpenStream { token, .. }
        | OutboundCmd::SendPieces { token, .. }
        | OutboundCmd::SendTrailers { token, .. }
        | OutboundCmd::Complete { token }
        | OutboundCmd::Reset { token, .. }
        | OutboundCmd::SendError { token, .. } => *token,
    }
}

fn initial_plain_proto(config: &HttpServerConfig) -> ConnProto {
    #[cfg(feature = "http2")]
    if config.h2.enable_h2c_prior_knowledge {
        return ConnProto::DetectingH2c {
            buf: Vec::with_capacity(CLIENT_PREFACE.len()),
        };
    }
    ConnProto::Http1(Box::new(
        H1ServerConn::new(config.h1).expect("H1Limits validated at startup"),
    ))
}

#[cfg(feature = "tls")]
fn select_alpn_proto(
    config: &HttpServerConfig,
    alpn: Option<AlpnProtocol>,
) -> Result<ConnProto, ()> {
    match alpn {
        #[cfg(feature = "http2")]
        Some(AlpnProtocol::Http2) => Ok(ConnProto::Http2(Box::new(
            H2Conn::new(H2Role::Server, config.h2).expect("H2Config validated at startup"),
        ))),
        Some(AlpnProtocol::Http11) | None => Ok(ConnProto::Http1(Box::new(
            H1ServerConn::new(config.h1).expect("H1Limits validated at startup"),
        ))),
        _ => Err(()),
    }
}

#[cfg(feature = "tls")]
fn drain_tls_outbound(driver: &mut TlsDriver<KtlsSock>, tx_wire: &mut PieceChain) {
    if !driver.wants_write() {
        return;
    }
    let mut out = Vec::new();
    if driver.drain_outbound_ciphertext(&mut out).is_ok() && !out.is_empty() {
        tx_wire.push(Piece::from(out));
    }
}

#[cfg(feature = "tls")]
fn encrypt_plain_to_wire(
    driver: &mut TlsDriver<KtlsSock>,
    tx_plain: &mut PieceChain,
    tx_wire: &mut PieceChain,
) -> usize {
    let mut total_consumed = 0usize;
    while !tx_plain.is_empty() {
        let mut consumed = 0usize;
        for seg in tx_plain.iter() {
            match driver.write_plaintext(seg.as_slice()) {
                Ok(n) if n > 0 => {
                    consumed += n;
                    if n < seg.len() {
                        break;
                    }
                }
                _ => break,
            }
        }
        if consumed == 0 {
            break;
        }
        tx_plain.advance(consumed);
        total_consumed = total_consumed.saturating_add(consumed);
        drain_tls_outbound(driver, tx_wire);
    }
    drain_tls_outbound(driver, tx_wire);
    total_consumed
}

fn cancel_rx_op(conn: &mut TcpConnState, io: Option<&AsyncIo>) {
    if let (Some(op_id), Some(io)) = (conn.in_flight_rx, io)
        && !conn.in_flight_rx_canceling
    {
        io.cancel(op_id);
        conn.in_flight_rx_canceling = true;
    }
}

fn cancel_all_ops(conn: &mut TcpConnState, io: Option<&AsyncIo>) {
    if let Some(io) = io {
        if let Some(op_id) = conn.in_flight_rx
            && !conn.in_flight_rx_canceling
        {
            io.cancel(op_id);
            conn.in_flight_rx_canceling = true;
        }
        if let Some(op_id) = conn.in_flight_tx {
            io.cancel(op_id);
        }
    }
}

fn h1_parse_to_legacy(err: &H1ParseError) -> crate::message::ParseError {
    use crate::message::ParseError;
    match err {
        H1ParseError::RequestLineTooLong => ParseError::RequestLineTooLong,
        H1ParseError::StatusLineTooLong => ParseError::StatusLineTooLong,
        H1ParseError::HeadersTooLarge | H1ParseError::TrailersTooLarge => {
            ParseError::HeadersTooLarge
        }
        H1ParseError::TooManyHeaders => ParseError::TooManyHeaders,
        H1ParseError::BodyTooLarge => ParseError::BodyTooLarge,
        H1ParseError::UnsupportedVersion => ParseError::UnsupportedVersion,
        H1ParseError::BadMethod => ParseError::BadMethod,
        H1ParseError::BadTarget => ParseError::BadTarget,
        H1ParseError::BadVersion => ParseError::BadVersion,
        H1ParseError::BadHost => ParseError::BadHost,
        H1ParseError::BadContentLength => ParseError::BadContentLength,
        H1ParseError::ConflictingContentLength => ParseError::ConflictingContentLength,
        H1ParseError::TransferEncodingWithContentLength => {
            ParseError::TransferEncodingWithContentLength
        }
        H1ParseError::BadTransferEncoding => ParseError::BadTransferEncoding,
        H1ParseError::ObsoleteFolding => ParseError::ObsoleteFolding,
        H1ParseError::SpaceBeforeColon => ParseError::SpaceBeforeColon,
        H1ParseError::BadHeaderName => ParseError::BadHeaderName,
        H1ParseError::BadHeaderValue => ParseError::BadHeaderValue,
        H1ParseError::BadLineEnding => ParseError::BadLineEnding,
        H1ParseError::BadHeaderLine => ParseError::BadHeaderLine,
        _ => ParseError::BadRequestLine,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/server_conn.rs"]
mod tests;
