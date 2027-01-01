//! Per-connection TCP `LatticeSource` (`TcpConnSource<H>`) driving HTTP/1.1, HTTP/2 (`h2` and
//! `h2c`), userspace TLS 1.2/1.3, and race-free Linux kTLS (`SOL_TLS`) cutover on a single-writer
//! `SourceCell` with zero hot-path locks.

use euhedral_data_structures::sync::Callback;
use std::collections::{BTreeMap, VecDeque};
use std::mem::take;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::FrameManager;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, QueuedBatch, Single};
use euhedral_graph::clock::Clock;
use euhedral_graph::sequencer::Slot;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{AsyncIo, Cancelled, IoDone, IoDoneVectored, LimitPassed, OpId, OwnedSock};
#[cfg(feature = "tls")]
use euhedral_io::{KtlsSock, TlsRecvDone};

use crate::conn_info::{ConnInfoCell, ConnInfoLink};
use crate::error::{
    ErrorReply, ErrorReplyContext, ServerErrorOrigin, StreamAbortReason, invoke_error_formatter,
};
use crate::frame::{
    CancelHandle, CommunicationMethod, ControlEvent, DrainHandle, HttpFrame, HttpFrameDispatch,
    HttpService, OutboundCmd, PeerEofHandle, ServerInbound, ServerResponder, ShardWake,
    StreamCredit, StreamSourceHandle, StreamToken, StreamTxBudget, checkout_http_frame,
};
use crate::message::{KnownHeader, RequestHead, ResponseHead, Version};
use crate::piece::{Piece, PieceChain};
use crate::proto::h1::H1ServerConn;
#[cfg(feature = "http2")]
use crate::proto::h2::frame::{CLIENT_PREFACE, H2ErrorCode};
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Conn, H2Event, H2Role};
use crate::station::{ReadyQueue, WeakReadySink};
use crate::stream_state::{StateSlot, StreamState};
use crate::timeouts::{TimeoutCapacityError, Timeouts};
#[cfg(feature = "tls")]
use crate::tls::{TlsPhase, TlsServerConfig};

use super::h1::{DeferredH1Barrier, H1Pipeline, H1SequencedOut};
use super::tls_io::{TcpTransport, cancel_all_ops, cancel_rx_op, raw_sock};
use super::{HttpServerConfig, HttpServerCounters, StopBarrier, StopPolicy};

/// Lock-free wake hook notifying a [`TcpConnSource`] that control or outbound work arrived.
#[derive(Debug)]
struct ConnWakeImpl {
    events_pending: Arc<AtomicU64>,
}

impl ShardWake for ConnWakeImpl {
    #[inline]
    fn wake(&self) {
        self.events_pending.fetch_add(1, Ordering::Release);
    }
}

/// Non-refusable internal control events pushed to a [`TcpConnSource`]'s control inbox.
pub(crate) enum ConnControl {
    AcceptSocket(OwnedSock),
    #[cfg(feature = "tls")]
    ReloadTls(Arc<TlsServerConfig>),
    DrainOrStop(StopPolicy),
    EscalateNow,
    RecvDone(IoDone),
    SendDone(Box<IoDoneVectored>),
    #[cfg(feature = "tls")]
    RecvTlsDone(TlsRecvDone),
    #[cfg(feature = "tls")]
    SendControlDone(IoDone),
}

/// A timeout of the connection; the number is the generation it was armed with.
#[derive(Clone, Copy)]
pub(crate) enum ConnTimer {
    GoAwayGrace(u64),
    DrainLimit(u64),
}

// ============================================================================
// Per-Connection & Per-Stream State
// ============================================================================

pub(crate) enum ConnProto {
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
    pub(crate) fn h1_mut(&mut self) -> Option<&mut H1ServerConn> {
        match self {
            Self::Http1(h1) => Some(h1),
            #[cfg(any(feature = "tls", feature = "http2"))]
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn is_h1_parser_idle(&self) -> bool {
        match self {
            Self::Http1(h1) => h1.parser_is_idle(),
            #[cfg(any(feature = "tls", feature = "http2"))]
            _ => false,
        }
    }
}

pub(crate) struct ActiveStream {
    pub(crate) token: StreamToken,
    #[cfg(feature = "http2")]
    pub(crate) h2_stream_id: Option<u32>,
    #[cfg(feature = "http2")]
    pub(crate) h2_tracked_queued_bytes: usize,
    pub(crate) method: CommunicationMethod,
    pub(crate) ordered: bool,
    pub(crate) stream_id_hash: u64,
    pub(crate) max_body_bytes: Option<usize>,
    pub(crate) body_bytes_seen: usize,
    pub(crate) request_head: Option<RequestHead>,
    pub(crate) buffered_body: PieceChain,
    pub(crate) request_ended: bool,
    pub(crate) response_head_sent: bool,
    pub(crate) response_done: bool,
    #[cfg(feature = "http2")]
    pub(crate) close_after_response: bool,
    pub(crate) h1_is_head: bool,
    pub(crate) h1_version: Version,
    pub(crate) h1_keep_alive: bool,
    pub(crate) h1_slot: Option<Slot<H1SequencedOut>>,
    pub(crate) h1_interim_heads: Vec<ResponseHead>,
    pub(crate) kill_switch: Arc<AtomicBool>,
    pub(crate) cancel_handle: CancelHandle,
    pub(crate) drain_handle: DrainHandle,
    pub(crate) peer_eof_handle: PeerEofHandle,
    pub(crate) tx_budget: Option<Arc<StreamTxBudget>>,
    pub(crate) responder_state: Arc<AtomicU8>,
    pub(crate) credit: Option<Arc<StreamCredit>>,
    pub(crate) subgraph_source: Option<Arc<StreamSourceHandle>>,
    pub(crate) stream_state: Option<Arc<StateSlot>>,
}

impl ActiveStream {
    #[inline]
    pub(crate) fn close_tx_budget(&self) {
        if let Some(budget) = &self.tx_budget {
            budget.close();
        }
    }
}

pub(crate) struct TcpConn {
    pub(crate) transport: TcpTransport,
    pub(crate) proto: ConnProto,
    pub(crate) tx_plain: PieceChain,
    pub(crate) tx_plain_consumed: u64,
    pub(crate) tx_wire: PieceChain,
    pub(crate) tx_wire_submitted: u64,
    pub(crate) tx_wire_sent: u64,
    pub(crate) pending_plain_credits: VecDeque<(u64, Arc<StreamTxBudget>, usize)>,
    pub(crate) pending_wire_credits: VecDeque<(u64, Arc<StreamTxBudget>, usize)>,
    pub(crate) rx_leftover: VecDeque<Piece>,
    pub(crate) in_flight_rx: Option<OpId>,
    pub(crate) in_flight_rx_limit: Option<Duration>,
    pub(crate) in_flight_rx_canceling: bool,
    pub(crate) in_flight_tx: Option<OpId>,
    pub(crate) closing_after_tx: bool,
    /// A service asked to close; `closing_after_tx` is set once HTTP/2 has written its queue.
    pub(crate) close_when_flushed: bool,
    pub(crate) peer_eof: bool,
    pub(crate) abort_now: bool,
    pub(crate) h1_pipeline: Option<H1Pipeline>,
    pub(crate) h1_reading_body_gen: Option<u32>,
    pub(crate) h1_barrier_gen: Option<u32>,
    pub(crate) h1_deferred_barrier: Option<DeferredH1Barrier>,
    pub(crate) h1_chunked_response: bool,
    pub(crate) h1_pipeline_stopped: bool,
    pub(crate) streams: BTreeMap<u32, ActiveStream>,
    #[cfg(feature = "http2")]
    pub(crate) h2_id_to_gen: BTreeMap<u32, u32>,
    #[cfg(feature = "http2")]
    pub(crate) h2_events_scratch: Vec<H2Event>,
}

impl TcpConn {
    #[inline]
    pub(crate) fn tx_plain_end(&self) -> u64 {
        self.tx_plain_consumed
            .saturating_add(self.tx_plain.len_bytes() as u64)
    }

    #[inline]
    pub(crate) fn tx_wire_end(&self) -> u64 {
        self.tx_wire_submitted
            .saturating_add(self.tx_wire.len_bytes() as u64)
    }

    #[inline]
    pub(crate) fn h1_pending_pipeline(&self) -> usize {
        self.h1_pipeline.as_ref().map_or(0, H1Pipeline::pending)
    }

    pub(crate) fn promote_plain_credits_to_wire(&mut self) {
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

    pub(crate) fn release_sent_wire_credits(&mut self) {
        while let Some(&(wire_wm, _, _)) = self.pending_wire_credits.front() {
            if wire_wm <= self.tx_wire_sent {
                let (_, budget, bytes) = self.pending_wire_credits.pop_front().expect("checked");
                budget.release(bytes);
            } else {
                break;
            }
        }
    }

    pub(crate) fn clear_pending_tx_credits(&mut self) {
        self.pending_plain_credits.clear();
        self.pending_wire_credits.clear();
    }

    pub(crate) fn clear_in_flight_rx(&mut self) {
        self.in_flight_rx = None;
        self.in_flight_rx_limit = None;
        self.in_flight_rx_canceling = false;
    }

    #[cfg(feature = "http2")]
    fn has_active_streams(&self) -> bool {
        !self.streams.is_empty()
    }

    pub(crate) fn rx_read_limit(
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
                if self.h1_reading_body_gen.is_some()
                    || self.streams.values().any(|s| !s.request_ended)
                {
                    body_limit
                } else if !self.streams.is_empty() || self.h1_pending_pipeline() > 0 {
                    None
                } else if !h1.parser_is_idle() {
                    header_limit
                } else {
                    idle_limit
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
    pub(crate) fn is_h1_idle(&self) -> bool {
        self.proto.is_h1_parser_idle()
            && self.streams.is_empty()
            && self.h1_pending_pipeline() == 0
            && self.h1_deferred_barrier.is_none()
            && self.tx_plain.is_empty()
            && self.tx_wire.is_empty()
    }

    /// Takes every stream off the connection and drops its pending HTTP/1.1 and credit state.
    fn detach_streams(&mut self) -> Vec<ActiveStream> {
        let streams = take(&mut self.streams).into_values().collect();
        self.h1_barrier_gen = None;
        self.h1_reading_body_gen = None;
        self.h1_deferred_barrier = None;
        self.h1_pipeline_stopped = true;
        if let Some(pipeline) = &mut self.h1_pipeline {
            pipeline.discard_all();
        }
        #[cfg(feature = "http2")]
        self.h2_id_to_gen.clear();
        self.clear_pending_tx_credits();
        streams
    }

    pub(crate) fn can_remove(&self) -> bool {
        self.in_flight_rx.is_none()
            && self.in_flight_tx.is_none()
            && (self.abort_now
                || (self.closing_after_tx
                    && self.tx_plain.is_empty()
                    && self.tx_wire.is_empty()
                    && !self.transport.needs_close_flush()))
    }
}

// ============================================================================
// Single-Connection State & TcpConnSource<H>
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum FirstRequest {
    Pending,
    Received,
    DrainOnDetach,
}

pub(crate) struct TcpConnState<H: HttpService> {
    pub(crate) config: Arc<HttpServerConfig>,
    #[cfg(feature = "tls")]
    pub(crate) current_tls: Option<Arc<TlsServerConfig>>,
    pub(crate) service: Option<H>,
    pub(crate) io: Weak<AsyncIo>,
    pub(crate) clock: Clock,
    pub(crate) timeouts: Timeouts<ConnTimer>,
    pub(crate) counters: Arc<HttpServerCounters>,
    control_rx: Consumer<ConnControl, Single>,
    frame_control_rx: Consumer<ControlEvent, Single>,
    outbound_rx: Consumer<OutboundCmd, Single>,
    pub(crate) conn: Option<TcpConn>,
    frame_manager: FrameManager<(), HttpFrame<H>>,
    pub(crate) next_stream_gen: u32,
    rng_seed: u64,
    pub(crate) in_flight_ops: usize,
    ever_accepted: bool,
    first_request: FirstRequest,
    pub(crate) stop_policy: Option<StopPolicy>,
    pub(crate) goaway_grace: Option<u64>,
    pub(crate) drain_limit: Option<u64>,
    pub(crate) escalated: bool,
    completed: bool,
}

impl<H: HttpService> TcpConnState<H> {
    pub(super) fn record_request(&mut self) {
        self.counters.inc_requests();
        if self.first_request == FirstRequest::Pending {
            self.first_request = FirstRequest::Received;
        }
    }

    pub(super) fn draining_first_request(&self) -> bool {
        self.first_request == FirstRequest::DrainOnDetach
    }

    pub(super) fn drain_handle(&self, sink: &Arc<dyn FrameSink>) -> DrainHandle {
        let draining = self.draining_first_request()
            && self
                .stop_policy
                .is_some_and(|policy| policy.signal_active_streams);
        DrainHandle::new(Arc::new(AtomicBool::new(draining)), Some(Arc::clone(sink)))
    }

    #[inline]
    fn next_rng(&mut self) -> u64 {
        self.rng_seed = mix_with_zero_check(self.rng_seed.wrapping_add(0x9E37_79B9_7F4A_7C15));
        self.rng_seed
    }

    #[inline]
    pub(crate) fn alloc_stream_gen(&mut self) -> u32 {
        let gen_id = self.next_stream_gen;
        let next = gen_id.wrapping_add(1);
        self.next_stream_gen = if next == 0 { 1 } else { next };
        gen_id
    }
}

struct ConnKeyFrame<H: HttpService> {
    owner: Weak<TcpConnSource<H>>,
}

impl<H: HttpService> ConnKeyFrame<H> {
    fn new(owner: Weak<TcpConnSource<H>>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(owner.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { owner })
    }
}

impl<H: HttpService> Frame for ConnKeyFrame<H> {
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

impl<H: HttpService> Drop for ConnKeyFrame<H> {
    fn drop(&mut self) {
        if let Some(owner) = self.owner.upgrade() {
            owner
                .key
                .home_replacement(ConnKeyFrame::new(self.owner.clone()), |k| {
                    k.owner = Weak::new();
                });
        }
    }
}

pub(crate) struct TcpConnSource<H: HttpService> {
    conn_id: u32,
    downstream: DownstreamSlot,
    ready: Arc<ReadyQueue>,
    ready_sink: Arc<dyn FrameSink>,
    events_pending: Arc<AtomicU64>,
    pub(crate) frame_seed: AtomicU64,
    key: KeySlot<ConnKeyFrame<H>>,
    control_tx: Producer<ConnControl, Multi>,
    frame_control_tx: Producer<ControlEvent, Multi>,
    outbound_tx: Producer<OutboundCmd, Multi>,
    wake: Arc<dyn ShardWake>,
    info: Arc<ConnInfoCell>,
    info_link: Arc<ConnInfoLink>,
    /// Timeouts are armed only once a stop has started, so before it an idle visit reads only.
    stop: Arc<StopBarrier>,
    intake_notified: AtomicBool,
    barrier_notified: AtomicBool,
    state: SourceCell<TcpConnState<H>>,
}

impl<H: HttpService> TcpConnSource<H> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        conn_id: u32,
        config: Arc<HttpServerConfig>,
        #[cfg(feature = "tls")] current_tls: Option<Arc<TlsServerConfig>>,
        service: H,
        io: Weak<AsyncIo>,
        clock: Clock,
        counters: Arc<HttpServerCounters>,
        barrier: Arc<StopBarrier>,
    ) -> Result<Arc<Self>, TimeoutCapacityError> {
        let timeouts = Timeouts::with_capacity(2)?;
        let (_, control_q_producer, control_q_consumer) =
            MpscQueue::<ConnControl>::with_pool_and_handles(16, 2);
        let (_, frame_control_q_producer, frame_control_q_consumer) =
            MpscQueue::<ControlEvent>::with_pool_and_handles(16, 2);
        let (_, outbound_q_producer, outbound_q_consumer) =
            MpscQueue::<OutboundCmd>::with_pool_and_handles(64, 4);
        let events_pending = Arc::new(AtomicU64::new(0));
        let wake: Arc<dyn ShardWake> = Arc::new(ConnWakeImpl {
            events_pending: Arc::clone(&events_pending),
        });

        let info = ConnInfoCell::new();
        let info_link = ConnInfoLink::bound(Arc::clone(&info));
        let ready = Arc::new(ReadyQueue::new());
        let ready_sink: Arc<dyn FrameSink> = Arc::new(WeakReadySink::new(&ready));

        Ok(Arc::new_cyclic(|me: &Weak<Self>| {
            let seed = mix_with_zero_check(
                (me.as_ptr().cast::<()>().addr() as u64) ^ u64::from(conn_id).wrapping_add(1),
            );
            Self {
                conn_id,
                downstream: DownstreamSlot::new(),
                ready,
                ready_sink,
                events_pending,
                frame_seed: AtomicU64::new(seed),
                key: KeySlot::with_key(ConnKeyFrame::new(me.clone())),
                control_tx: control_q_producer,
                frame_control_tx: frame_control_q_producer,
                outbound_tx: outbound_q_producer,
                wake,
                info,
                info_link,
                stop: barrier,
                intake_notified: AtomicBool::new(false),
                barrier_notified: AtomicBool::new(false),
                state: SourceCell::new(TcpConnState {
                    config,
                    #[cfg(feature = "tls")]
                    current_tls,
                    service: Some(service),
                    io,
                    clock,
                    timeouts,
                    counters,
                    control_rx: control_q_consumer,
                    frame_control_rx: frame_control_q_consumer,
                    outbound_rx: outbound_q_consumer,
                    conn: None,
                    frame_manager: FrameManager::with_capacity(16)
                        .expect("the connection frame pool capacity is in range"),
                    next_stream_gen: 1,
                    rng_seed: seed,
                    in_flight_ops: 0,
                    ever_accepted: false,
                    first_request: FirstRequest::Pending,
                    stop_policy: None,
                    goaway_grace: None,
                    drain_limit: None,
                    escalated: false,
                    completed: false,
                }),
            }
        }))
    }

    #[inline]
    pub(crate) fn conn_id(&self) -> u32 {
        self.conn_id
    }

    #[inline]
    pub(crate) fn ready_sink(&self) -> Arc<dyn FrameSink> {
        Arc::clone(&self.ready_sink)
    }

    #[inline]
    pub(crate) fn frame_control_tx(&self) -> Producer<ControlEvent, Multi> {
        self.frame_control_tx.clone()
    }

    #[inline]
    pub(crate) fn wake_handle(&self) -> Arc<dyn ShardWake> {
        Arc::clone(&self.wake)
    }

    pub(crate) fn post_control(&self, event: ConnControl) {
        let _ = self.control_tx.offer(event);
        self.events_pending.fetch_add(1, Ordering::Release);
    }

    #[inline]
    pub(crate) fn notify_intake_done(&self) {
        if !self.intake_notified.swap(true, Ordering::AcqRel) {
            self.stop.intake_done();
        }
    }

    #[inline]
    fn notify_barrier_done(&self) {
        self.notify_intake_done();
        if !self.barrier_notified.swap(true, Ordering::AcqRel) {
            self.stop.component_done();
        }
    }

    fn pump(self: &Arc<Self>) {
        let mut state = self.state.enter();
        if state.completed {
            return;
        }
        self.events_pending.swap(0, Ordering::AcqRel);

        // A visit takes the events queued when it starts and the timeouts due by then, so a
        // stream of posts cannot hold a timeout back.
        let started = state.clock.now();
        self.observe_detach(&mut state);
        // An expired first-request window must close before a queued read can open a stream.
        if state.draining_first_request() {
            self.fire_timeouts(&mut state, started);
        }
        let mut control = QueuedBatch::of(&state.control_rx);
        let mut frame_control = QueuedBatch::of(&state.frame_control_rx);

        // 1. Drain non-refusable control events first.
        while let Some(ev) = control.next(&mut state.control_rx) {
            match ev {
                ConnControl::AcceptSocket(sock) => {
                    self.on_accept_socket(&mut state, sock);
                }
                #[cfg(feature = "tls")]
                ConnControl::ReloadTls(tls_cfg) => {
                    state.current_tls = Some(tls_cfg);
                }
                ConnControl::DrainOrStop(policy) => {
                    self.on_drain_or_stop(&mut state, policy);
                }
                ConnControl::EscalateNow => {
                    self.on_escalate_now(&mut state);
                }
                ConnControl::RecvDone(done) => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_recv_done(&mut state, done);
                }
                ConnControl::SendDone(done) => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_send_done(&mut state, *done);
                }
                #[cfg(feature = "tls")]
                ConnControl::RecvTlsDone(done) => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_recv_tls_done(&mut state, done);
                }
                #[cfg(feature = "tls")]
                ConnControl::SendControlDone(done) => {
                    state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
                    self.on_send_control_done(&mut state, done);
                }
            }
        }

        // 2. Drain non-refusable frame ControlEvents (credits, failures, cancellations).
        while let Some(ev) = frame_control.next(&mut state.frame_control_rx) {
            match ev {
                ControlEvent::StreamCreditReplenished { token } => {
                    self.on_stream_credit(&mut state, token);
                }
                ControlEvent::FailFromFrame { token, origin } => {
                    self.on_fail_from_frame(&mut state, token, origin);
                }
                ControlEvent::StreamStateChanged { token } => {
                    self.on_stream_state_changed(&mut state, token);
                }
            }
        }

        // Timeouts run after the events queued before their deadline.
        self.fire_timeouts(&mut state, started);

        // 3. Drain bounded batch of OutboundCmd items.
        let batch_limit = state.config.outbound_drain_batch;
        for _ in 0..batch_limit {
            let Some(cmd) = state.outbound_rx.poll() else {
                break;
            };
            self.on_outbound_cmd(&mut state, cmd);
        }
        // Apply close commands in this batch before encoding the corresponding H1 heads.
        if state
            .conn
            .as_ref()
            .is_some_and(|conn| conn.h1_pending_pipeline() != 0)
        {
            self.drain_h1_sequencer_and_resume(&mut state);
        }
        if !self.outbound_tx.is_empty() {
            self.events_pending.fetch_add(1, Ordering::Release);
        }

        // 4. Drive I/O (H2 poll, kTLS cutover, writes, reads, and socket cleanup).
        self.drive_conn(&mut state);

        // 5. Check graceful finish once connection and all AsyncIo ops are gone.
        //    Never calls `downstream.push()` here: ready frames drain via `pull()` / `request()`.
        self.maybe_finish(&mut state);
    }

    pub(crate) fn on_accept_socket(
        self: &Arc<Self>,
        state: &mut TcpConnState<H>,
        sock: OwnedSock,
    ) -> bool {
        state.ever_accepted = true;
        if state.stop_policy.is_some() || state.conn.is_some() {
            if let Some(io) = state.io.upgrade() {
                io.forget_socket(raw_sock(&sock));
            }
            state.counters.release_tcp_connection();
            drop(sock);
            return false;
        }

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
                    return false;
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

        state.conn = Some(TcpConn {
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
            close_when_flushed: false,
            peer_eof: false,
            abort_now: false,
            h1_pipeline: None,
            h1_reading_body_gen: None,
            h1_barrier_gen: None,
            h1_deferred_barrier: None,
            h1_chunked_response: false,
            h1_pipeline_stopped: false,
            streams: BTreeMap::new(),
            #[cfg(feature = "http2")]
            h2_id_to_gen: BTreeMap::new(),
            #[cfg(feature = "http2")]
            h2_events_scratch: Vec::with_capacity(8),
        });
        self.observe_detach(state);
        true
    }

    // A listener still reaping its accept may not have forwarded the stop yet.
    fn observe_detach(&self, state: &mut TcpConnState<H>) {
        if state.stop_policy.is_none()
            && state.conn.is_some()
            && let Some((policy, _)) = self.stop.detach_policy()
        {
            self.on_drain_or_stop(state, policy);
        }
    }

    pub(crate) fn on_drain_or_stop(&self, state: &mut TcpConnState<H>, policy: StopPolicy) {
        if state.stop_policy.is_some() {
            if policy.drain_limit == Some(Duration::ZERO) {
                self.on_escalate_now(state);
            }
            return;
        }
        state.stop_policy = Some(policy);
        let now = state.clock.now();

        let detach = self.stop.detach_policy();
        if detach.is_some()
            && policy.drain_limit != Some(Duration::ZERO)
            && state.first_request == FirstRequest::Pending
            && state
                .conn
                .as_ref()
                .is_some_and(|c| !c.abort_now && !c.closing_after_tx)
        {
            state.first_request = FirstRequest::DrainOnDetach;
        } else {
            self.stop_intake(state, policy, now);
        }

        if let Some(limit) = policy.drain_limit {
            if limit.is_zero() {
                self.on_escalate_now(state);
            } else if state.conn.is_some() {
                debug_assert!(
                    self.stop.stop_started(),
                    "a timeout was armed before a stop began"
                );
                let started = detach.map_or(now, |(_, started)| started);
                state.drain_limit = started
                    .checked_add(limit)
                    .filter(|&at| at > now)
                    .and_then(|at| state.timeouts.arm_reserved(at, ConnTimer::DrainLimit).ok())
                    .map(|timer| timer.generation);
                if state.drain_limit.is_none() {
                    self.on_escalate_now(state);
                }
            }
        }
    }

    fn stop_intake(&self, state: &mut TcpConnState<H>, policy: StopPolicy, now: Instant) {
        #[cfg_attr(not(feature = "http2"), allow(unused_mut))]
        let mut h2_phase1 = false;
        let io = state.io.upgrade();

        if let Some(conn) = state.conn.as_mut() {
            conn.stop_h1_intake();

            if policy.signal_active_streams {
                for stream in conn.streams.values() {
                    stream.drain_handle.trigger_drain();
                }
            }
            let h1_pending = conn.h1_pending_pipeline();
            match &mut conn.proto {
                ConnProto::Http1(h1) => {
                    if conn.streams.is_empty() && h1_pending == 0 {
                        h1.mark_closing();
                        conn.closing_after_tx = true;
                        cancel_rx_op(conn, io.as_deref());
                    } else if conn.h1_barrier_gen.is_some() {
                        h1.mark_closing();
                    }
                }
                #[cfg(feature = "http2")]
                ConnProto::Http2(h2) => {
                    h2.start_graceful_shutdown();
                    if policy.goaway_rtt_grace.is_zero() {
                        h2.finalize_graceful_shutdown();
                    } else if !h2.is_goaway_finalized() {
                        h2_phase1 = true;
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

        if h2_phase1 {
            debug_assert!(
                self.stop.stop_started(),
                "a timeout was armed before a stop began"
            );
            state.goaway_grace = now
                .checked_add(policy.goaway_rtt_grace)
                .and_then(|at| state.timeouts.arm_reserved(at, ConnTimer::GoAwayGrace).ok())
                .map(|timer| timer.generation);
            if state.goaway_grace.is_none() {
                self.on_goaway_grace_expired(state);
            }
        } else {
            self.notify_intake_done();
        }
    }

    fn fire_timeouts(&self, state: &mut TcpConnState<H>, now: Instant) {
        while let Some(timer) = state.timeouts.pop_due(now) {
            match timer {
                ConnTimer::GoAwayGrace(generation) if state.goaway_grace == Some(generation) => {
                    state.goaway_grace = None;
                    self.on_goaway_grace_expired(state);
                }
                ConnTimer::DrainLimit(generation) if state.drain_limit == Some(generation) => {
                    state.drain_limit = None;
                    self.on_escalate_now(state);
                }
                ConnTimer::GoAwayGrace(_) | ConnTimer::DrainLimit(_) => {}
            }
        }
    }

    fn on_goaway_grace_expired(&self, state: &mut TcpConnState<H>) {
        #[cfg(feature = "http2")]
        if let Some(conn) = state.conn.as_mut()
            && let ConnProto::Http2(h2) = &mut conn.proto
        {
            h2.finalize_graceful_shutdown();
        }
        #[cfg(not(feature = "http2"))]
        let _ = state;
        self.notify_intake_done();
    }

    fn on_escalate_now(&self, state: &mut TcpConnState<H>) {
        if state.escalated {
            return;
        }
        state.escalated = true;
        state.drain_limit = None;
        state.goaway_grace = None;
        let io = state.io.upgrade();
        if let Some(conn) = state.conn.as_mut() {
            for stream in conn.streams.values() {
                stream.close_tx_budget();
                stream.cancel_handle.cancel();
                if let Some(src) = &stream.subgraph_source {
                    src.complete();
                }
            }
            conn.streams.clear();
            conn.h1_barrier_gen = None;
            conn.h1_reading_body_gen = None;
            conn.h1_deferred_barrier = None;
            conn.h1_pipeline_stopped = true;
            if let Some(pipeline) = &mut conn.h1_pipeline {
                pipeline.discard_all();
            }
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
        self.notify_intake_done();
    }

    fn on_recv_done(&self, state: &mut TcpConnState<H>, done: IoDone) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        let was_canceling = conn.in_flight_rx_canceling;
        conn.clear_in_flight_rx();

        let n = match done.result {
            Ok(0) => {
                conn.peer_eof = true;
                self.handle_peer_eof(state);
                return;
            }
            Ok(n) => n.min(done.buf.bytes.len()),
            Err(err) if Cancelled::is(&err) || (was_canceling && LimitPassed::is(&err)) => {
                return;
            }
            Err(err) if LimitPassed::is(&err) => {
                self.handle_read_timeout(state);
                return;
            }
            Err(_) => {
                self.abort_conn(state, StreamAbortReason::PeerClosed);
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
            self.on_tls_ciphertext(state, bytes);
        } else {
            let piece = Piece::from(bytes.to_vec());
            self.feed_plaintext(state, piece);
        }
    }

    fn on_send_done(&self, state: &mut TcpConnState<H>, done: IoDoneVectored) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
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
                    conn.stop_h1_intake();
                    match &mut conn.proto {
                        ConnProto::Http1(h1) => h1.mark_closing(),
                        #[cfg(feature = "http2")]
                        ConnProto::Http2(h2) => {
                            h2.start_graceful_shutdown();
                            h2.finalize_graceful_shutdown();
                            if state.stop_policy.is_some() {
                                state.goaway_grace = None;
                                self.notify_intake_done();
                            }
                        }
                        _ => conn.closing_after_tx = true,
                    }
                }
            }
            Err(err) if Cancelled::is(&err) => {}
            Err(_) => {
                self.abort_conn(state, StreamAbortReason::PeerClosed);
            }
        }
    }

    pub(crate) fn handle_peer_eof(&self, state: &mut TcpConnState<H>) {
        let is_h1 = state
            .conn
            .as_ref()
            .is_some_and(|c| matches!(c.proto, ConnProto::Http1(_)));
        if is_h1 {
            self.handle_h1_peer_eof(state);
        } else {
            if let Some(conn) = state.conn.as_mut() {
                for stream in conn.streams.values() {
                    stream.peer_eof_handle.mark_peer_eof();
                }
            }
            self.abort_conn(state, StreamAbortReason::PeerClosed);
        }
    }

    pub(crate) fn handle_read_timeout(&self, state: &mut TcpConnState<H>) {
        let send_408 = state.conn.as_ref().is_some_and(|conn| {
            matches!(&conn.proto, ConnProto::Http1(h1) if !h1.parser_is_idle())
                && conn.streams.is_empty()
                && conn.h1_pending_pipeline() == 0
        });
        if send_408 {
            let reply = self.format_error_reply(
                state,
                408,
                ServerErrorOrigin::ReadTimeout,
                Version::Http11,
                None,
            );
            if let Some(conn) = state.conn.as_mut() {
                if let Some(h1) = conn.proto.h1_mut() {
                    let _ = h1.encode_error_reply(&reply, true, &mut conn.tx_plain);
                }
                conn.closing_after_tx = true;
            }
        } else {
            self.abort_conn(state, StreamAbortReason::TimedOut);
        }
    }

    pub(crate) fn abort_conn(&self, state: &mut TcpConnState<H>, reason: StreamAbortReason) {
        let io = state.io.upgrade();
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        let streams = conn.detach_streams();
        conn.abort_now = true;
        conn.closing_after_tx = true;
        cancel_all_ops(conn, io.as_deref());
        if state.stop_policy.is_some() {
            state.goaway_grace = None;
            self.notify_intake_done();
        }
        self.end_streams(state, streams, reason);
    }

    /// Closes the connection of stream `gen_id` once what is queued is written. Ignored when the
    /// connection is already closing.
    pub(super) fn on_close_conn(&self, state: &mut TcpConnState<H>, gen_id: u32) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        if conn.closing_after_tx || conn.close_when_flushed {
            return;
        }
        if matches!(conn.proto, ConnProto::Http1(_)) && conn.close_h1_pipeline_at(gen_id) {
            return;
        }
        #[cfg(feature = "http2")]
        let own_h2_id = conn.streams.get(&gen_id).and_then(|s| s.h2_stream_id);
        #[cfg(feature = "http2")]
        if let ConnProto::Http2(h2) = &mut conn.proto {
            h2.close_after_responses(own_h2_id);
            conn.close_when_flushed = true;
        }
        self.finish_connection_close(state);
    }

    pub(super) fn finish_connection_close(&self, state: &mut TcpConnState<H>) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        conn.closing_after_tx = !conn.close_when_flushed;
        let streams = conn.detach_streams();
        if state.stop_policy.is_some() {
            state.goaway_grace = None;
            self.notify_intake_done();
        }
        self.end_streams(state, streams, StreamAbortReason::LocalCancel);
    }

    /// Closes the connection at once. Ignored when it is already aborting.
    fn on_abort_conn(&self, state: &mut TcpConnState<H>) {
        if state.conn.as_ref().is_some_and(|c| !c.abort_now) {
            self.abort_conn(state, StreamAbortReason::LocalCancel);
        }
    }

    pub(crate) fn end_stream(
        &self,
        state: &mut TcpConnState<H>,
        stream: ActiveStream,
        reason: StreamAbortReason,
    ) {
        stream.close_tx_budget();
        stream.cancel_handle.cancel();
        if stream.method.is_client_streaming() && !stream.request_ended {
            // The stream's own kill switch is set above, and a frame carrying it would be
            // dropped unrun: the notice rides a live switch of its own.
            let mut dispatch = clone_stream_dispatch(&stream);
            dispatch.kill_switch = Arc::new(AtomicBool::new(false));
            self.emit_stream_frame_from_dispatch(
                state,
                &dispatch,
                ServerInbound::StreamAborted { reason },
                true,
                0,
            );
        }
        if let Some(src) = &stream.subgraph_source {
            src.complete();
        }
    }

    fn end_streams(
        &self,
        state: &mut TcpConnState<H>,
        streams: Vec<ActiveStream>,
        reason: StreamAbortReason,
    ) {
        for stream in streams {
            self.end_stream(state, stream, reason);
        }
    }

    #[cfg_attr(not(feature = "http2"), allow(unused_mut))]
    pub(crate) fn feed_plaintext(&self, state: &mut TcpConnState<H>, mut piece: Piece) {
        self.observe_detach(state);
        if piece.is_empty()
            || state
                .conn
                .as_ref()
                .is_none_or(|c| c.abort_now || c.closing_after_tx)
        {
            return;
        }
        #[cfg(feature = "http2")]
        {
            let h2c_transition = {
                let Some(conn) = state.conn.as_mut() else {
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
                        return;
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
                if let Some(conn) = state.conn.as_mut() {
                    conn.proto = new_proto;
                }
                piece = all_piece;
            }
        }

        let is_h1 = state
            .conn
            .as_ref()
            .is_some_and(|c| matches!(c.proto, ConnProto::Http1(_)));
        if is_h1 {
            self.feed_h1_piece(state, piece);
        } else {
            #[cfg(feature = "http2")]
            self.feed_h2_piece(state, piece);
        }
    }

    fn on_stream_credit(&self, state: &mut TcpConnState<H>, token: StreamToken) {
        if token.conn_slot() != self.conn_id {
            return;
        }
        #[cfg(feature = "http2")]
        self.on_h2_stream_credit(state, token.stream_gen_id());
        #[cfg(not(feature = "http2"))]
        let _ = state;
    }

    fn on_stream_state_changed(&self, state: &mut TcpConnState<H>, token: StreamToken) {
        if token.conn_slot() != self.conn_id {
            return;
        }
        let gen_id = token.stream_gen_id();
        if let Some(conn) = state.conn.as_mut()
            && let Some(stream) = conn.streams.get_mut(&gen_id)
            && stream.cancel_handle.is_canceled()
        {
            stream.close_tx_budget();
            // Frames of a canceled stream are skipped, so the table's hold is the last one that
            // can outlive them: let go of it so the state drops with the stream's last frame.
            stream.stream_state = None;
        }
    }

    pub(crate) fn on_fail_from_frame(
        &self,
        state: &mut TcpConnState<H>,
        token: StreamToken,
        origin: ServerErrorOrigin,
    ) {
        if token.conn_slot() != self.conn_id {
            return;
        }
        let gen_id = token.stream_gen_id();

        #[cfg(feature = "http2")]
        let h2_sid = state
            .conn
            .as_ref()
            .and_then(|c| c.streams.get(&gen_id))
            .and_then(|s| s.h2_stream_id);
        #[cfg(not(feature = "http2"))]
        let h2_sid: Option<u32> = None;

        if let Some(_sid) = h2_sid {
            #[cfg(feature = "http2")]
            self.on_h2_fail_from_frame(state, gen_id, _sid, origin);
        } else {
            self.on_h1_fail_from_frame(state, gen_id, origin);
        }
    }

    fn on_outbound_cmd(&self, state: &mut TcpConnState<H>, cmd: OutboundCmd) {
        let token = outbound_cmd_token(&cmd);
        if token.conn_slot() != self.conn_id {
            return;
        }
        let gen_id = token.stream_gen_id();

        match cmd {
            OutboundCmd::CloseConnection { .. } => {
                self.on_close_conn(state, gen_id);
                return;
            }
            OutboundCmd::AbortConnection { .. } => {
                self.on_abort_conn(state);
                return;
            }
            _ => {}
        }

        let is_h1 = state
            .conn
            .as_ref()
            .is_some_and(|c| matches!(c.proto, ConnProto::Http1(_)));

        if is_h1 {
            self.on_h1_outbound_cmd(state, gen_id, cmd);
        } else {
            #[cfg(feature = "http2")]
            self.on_h2_outbound_cmd(state, gen_id, cmd);
        }
    }

    pub(crate) fn format_error_reply(
        &self,
        state: &TcpConnState<H>,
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

    pub(crate) fn maybe_inject_alt_svc(&self, state: &TcpConnState<H>, head: &mut ResponseHead) {
        if let Some(alt_svc) = &state.config.alt_svc
            && head.status >= 200
            && head.headers.get_known(KnownHeader::AltSvc).is_none()
        {
            head.headers.push(KnownHeader::AltSvc, alt_svc.clone());
        }
    }

    pub(crate) fn emit_stream_frame_from_dispatch(
        &self,
        state: &mut TcpConnState<H>,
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
        .with_tx_budget(dispatch.tx_budget.clone())
        .with_stream_slot(dispatch.stream_state.clone())
        .with_conn_info_link(Arc::clone(&self.info_link));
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
            let _ = self.ready.offer(boxed);
        }
    }

    pub(crate) fn drive_conn(self: &Arc<Self>, state: &mut TcpConnState<H>) {
        let Some(io) = state.io.upgrade() else {
            if let Some(mut conn) = state.conn.take() {
                for stream in conn.streams.values() {
                    stream.close_tx_budget();
                    stream.cancel_handle.cancel();
                    if let Some(src) = &stream.subgraph_source {
                        src.complete();
                    }
                }
                if let Some(pipeline) = &mut conn.h1_pipeline {
                    pipeline.discard_all();
                }
                conn.clear_pending_tx_credits();
                conn.clear_in_flight_rx();
                conn.transport.close_socket(None);
                state.counters.release_tcp_connection();
            }
            return;
        };

        if let Some(conn) = state.conn.as_ref() {
            conn.transport.sample_conn_info(&self.info, &io);
        }

        // 1. Poll H2 outbound frames into `tx_plain` and check H2 drain completion.
        #[cfg(feature = "http2")]
        self.poll_h2_outbound(state);

        // 2. For TLS userspace / DrainingForKtls: encrypt `tx_plain` -> `tx_wire`, attempt kTLS
        //    cutover when all 5 preconditions hold, and queue close_notify when closing.
        #[cfg(feature = "tls")]
        self.drive_tls_stage(state, &io);

        // 3. For plain TCP or kTLS KernelOffload: move `tx_plain` straight to `tx_wire`.
        if let Some(conn) = state.conn.as_mut()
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
        self.try_submit_tx(state, &io);

        // 5. If closing_after_tx with nothing left to send, cancel any in-flight RX read so the
        //    socket reaps and closes promptly.
        if let Some(conn) = state.conn.as_mut()
            && conn.closing_after_tx
            && conn.tx_plain.is_empty()
            && conn.tx_wire.is_empty()
            && conn.in_flight_tx.is_none()
            && !conn.transport.needs_close_flush()
        {
            cancel_rx_op(conn, Some(&io));
        }

        // 6. Arm RX read if needed and none is in flight.
        self.try_submit_rx(state, &io);

        // 7. Reclaim finished / aborted connection once zero AsyncIo ops remain on its socket.
        if state.conn.as_ref().is_some_and(TcpConn::can_remove)
            && let Some(mut conn) = state.conn.take()
        {
            for stream in conn.streams.values() {
                stream.close_tx_budget();
                stream.cancel_handle.cancel();
                if let Some(src) = &stream.subgraph_source {
                    src.complete();
                }
            }
            if let Some(pipeline) = &mut conn.h1_pipeline {
                pipeline.discard_all();
            }
            conn.clear_pending_tx_credits();
            conn.clear_in_flight_rx();
            conn.transport.close_socket(Some(&io));
            state.counters.release_tcp_connection();
        }
    }

    fn maybe_finish(&self, state: &mut TcpConnState<H>) {
        if state.completed {
            return;
        }
        let should_finish = (state.ever_accepted || state.stop_policy.is_some())
            && state.conn.is_none()
            && state.in_flight_ops == 0;
        if !should_finish {
            return;
        }

        state.completed = true;
        self.notify_intake_done();
        // Release any unaccepted socket that raced completion.
        let io_ref = state.io.upgrade();
        while let Some(ev) = state.control_rx.poll() {
            if let ConnControl::AcceptSocket(sock) = ev {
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
        // Graceful finish: drain all already-emitted ready frames via `pull()` / `request()`
        // before completing downstream and notifying StopBarrier.
        if self.ready.finish(&self.downstream) {
            self.notify_barrier_done();
        }
    }

    /// Whether no event or outbound command is waiting for a pump.
    fn idle(&self) -> bool {
        self.events_pending.load(Ordering::Acquire) == 0
            && self.control_tx.is_empty()
            && self.frame_control_tx.is_empty()
            && self.outbound_tx.is_empty()
    }

    /// The caller holds the key, so no `pump` is inside the state.
    fn stop_visit_due(&self) -> bool {
        let state = self.state.enter();
        (state.stop_policy.is_none() && state.conn.is_some() && self.stop.detaching())
            || state
                .timeouts
                .next_deadline()
                .is_some_and(|at| at <= state.clock.now())
    }
}

impl<H: HttpService> LatticeSource for TcpConnSource<H> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let (pulled, completed) = self.ready.pull(&self.downstream, consumer, stop, demand);
        if completed {
            self.notify_barrier_done();
        }
        pulled
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let Some(downstream) = self.downstream.fast_receiver() else {
            return;
        };
        let (pushed, completed) =
            self.ready
                .drain_to_receiver(&self.downstream, &downstream, demand);
        if completed {
            self.notify_barrier_done();
            return;
        }
        let remaining = demand.saturating_sub(pushed);
        if remaining == 0 || self.ready.is_finishing() || self.downstream.is_complete() {
            return;
        }
        if self.idle() && !self.stop.stop_started() {
            return;
        }
        let Some(mut key) = self.key.take() else {
            return;
        };
        if self.ready.is_finishing() {
            self.key.home(key);
            if self.ready.try_complete_if_drained(&self.downstream) {
                self.notify_barrier_done();
            }
            return;
        }
        if self.idle() && !self.stop_visit_due() {
            self.key.home(key);
            return;
        }
        let seed = self.frame_seed.fetch_add(1, Ordering::Relaxed);
        key.header_mut().randomize_hash(seed.wrapping_add(1));
        downstream.push(key.into_box());
    }

    fn complete(&self) {
        self.ready.complete(&self.downstream);
        self.notify_barrier_done();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

// ============================================================================
// Helper functions
// ============================================================================

pub(crate) struct StreamDispatchInfo {
    pub(crate) token: StreamToken,
    pub(crate) method: CommunicationMethod,
    pub(crate) ordered: bool,
    pub(crate) stream_id_hash: u64,
    pub(crate) kill_switch: Arc<AtomicBool>,
    pub(crate) cancel_handle: CancelHandle,
    pub(crate) drain_handle: DrainHandle,
    pub(crate) peer_eof_handle: PeerEofHandle,
    pub(crate) tx_budget: Option<Arc<StreamTxBudget>>,
    pub(crate) responder_state: Arc<AtomicU8>,
    pub(crate) credit: Option<Arc<StreamCredit>>,
    pub(crate) subgraph_source: Option<Arc<StreamSourceHandle>>,
    pub(crate) stream_state: Option<Arc<StateSlot>>,
}

/// Asks the service for the state of the stream opening with `head`.
pub(crate) fn open_stream_slot<H: HttpService>(
    service: Option<&H>,
    head: &RequestHead,
) -> Option<Arc<StateSlot>> {
    service?.open_stream_state(head).map(StreamState::into_slot)
}

pub(crate) fn clone_stream_dispatch(stream: &ActiveStream) -> StreamDispatchInfo {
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
        stream_state: stream.stream_state.clone(),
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
        | OutboundCmd::CloseConnection { token }
        | OutboundCmd::AbortConnection { token }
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

#[cfg(test)]
#[path = "../../tests/unit/server_conn.rs"]
mod tests;
