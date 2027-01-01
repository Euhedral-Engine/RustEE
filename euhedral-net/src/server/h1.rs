//! HTTP/1.1 request dispatch, `Sequencer`-ordered pipelining, and outbound encoding on
//! [`TcpConnSource`](super::conn::TcpConnSource).

use std::mem::take;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use euhedral_core::generics::{FrameSink, LatticeReceiver, LatticeSource};
use euhedral_data_structures::pool::MAX_CAPACITY as POOL_MAX_CAPACITY;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Single};
use euhedral_graph::sequencer::{Sequencer, Slot, Ticket};
use euhedral_hashing::hasher_api::mix_with_zero_check;

use crate::error::{ErrorReply, ServerErrorOrigin, StreamAbortReason};
use crate::frame::{
    CancelHandle, CommunicationMethod, HttpService, OutboundCmd, PeerEofHandle, RouteDecision,
    ServerInbound, ServerResponder, StreamSourceHandle, StreamToken, StreamTxBudget,
};
use crate::message::{KnownHeader, Method, RequestHead, ResponseHead, Version};
use crate::piece::{Piece, PieceChain};
use crate::proto::h1::{H1ParseError, H1RequestEvent, RequestBodyFraming};

use super::conn::{
    ActiveStream, TcpConn, TcpConnSource, TcpConnState, clone_stream_dispatch, open_stream_slot,
};

/// One concluded HTTP/1.1 pipelined response emitted in strict request arrival order by
/// [`euhedral_graph::sequencer::Sequencer`].
pub(crate) enum H1SequencedOut {
    Response {
        gen_id: Option<u32>,
        interim_heads: Vec<ResponseHead>,
        head: ResponseHead,
        body: PieceChain,
        is_head_request: bool,
        request_version: Version,
        keep_alive: bool,
        force_close: bool,
    },
    Error {
        gen_id: Option<u32>,
        reply: ErrorReply,
        is_head_request: bool,
        request_version: Version,
        force_close: bool,
    },
    AbortConnection {
        gen_id: Option<u32>,
    },
}

impl H1SequencedOut {
    #[inline]
    fn gen_id(&self) -> Option<u32> {
        match self {
            Self::Response { gen_id, .. }
            | Self::Error { gen_id, .. }
            | Self::AbortConnection { gen_id } => *gen_id,
        }
    }
}

/// Per-connection HTTP/1.1 response ordering pipeline backed by [`Sequencer`].
pub(crate) struct H1Pipeline {
    sequencer: Arc<Sequencer<Arc<Ticket<H1SequencedOut>>>>,
    concluded_rx: Consumer<H1SequencedOut, Single>,
    pending: usize,
}

impl H1Pipeline {
    pub(crate) fn new(max_pipelined: usize) -> Self {
        let (_, tx, rx) = MpscQueue::<H1SequencedOut>::with_pool_and_handles(16, 2);
        let ticket_cap = max_pipelined.clamp(2, POOL_MAX_CAPACITY);
        let sequencer = Sequencer::ordered_with_capacity(
            move |item: H1SequencedOut| {
                let _ = tx.offer(item);
            },
            ticket_cap,
        )
        .expect("ticket_cap is in valid pool capacity range");
        Self {
            sequencer,
            concluded_rx: rx,
            pending: 0,
        }
    }

    #[inline]
    pub(crate) fn pending(&self) -> usize {
        self.pending
    }

    pub(crate) fn register(&mut self) -> Slot<H1SequencedOut> {
        self.pending += 1;
        self.sequencer.register()
    }

    pub(crate) fn poll_concluded(&mut self) -> Option<H1SequencedOut> {
        let item = self.concluded_rx.poll()?;
        self.pending = self.pending.saturating_sub(1);
        Some(item)
    }

    pub(crate) fn discard_all(&mut self) {
        while self.concluded_rx.poll().is_some() {}
        self.pending = 0;
    }
}

/// Parsed non-pipelineable HTTP/1.1 request head held until preceding pipelined unary responses
/// drain out of [`H1Pipeline`].
pub(crate) struct DeferredH1Barrier {
    pub(crate) head: RequestHead,
    pub(crate) keep_alive: bool,
    pub(crate) expect_continue: bool,
    pub(crate) end_stream: bool,
    pub(crate) method: CommunicationMethod,
    pub(crate) ordered: bool,
    pub(crate) max_body_bytes: Option<usize>,
    pub(crate) subgraph_receiver: Option<Arc<dyn LatticeReceiver>>,
}

/// Returns `true` when `head` requests a protocol upgrade (RFC 9112 prevents pipelining past it).
pub(crate) fn has_upgrade_header(head: &RequestHead) -> bool {
    if head.headers.get_known(KnownHeader::Upgrade).is_some() {
        return true;
    }
    head.headers
        .get_all_known(KnownHeader::Connection)
        .any(|val| {
            val.as_str()
                .split(',')
                .any(|part| part.trim().eq_ignore_ascii_case("upgrade"))
        })
}

fn ensure_h1_pipeline(conn: &mut TcpConn, max_pipelined: usize) -> &mut H1Pipeline {
    conn.h1_pipeline
        .get_or_insert_with(|| H1Pipeline::new(max_pipelined))
}

fn cleanup_h1_stream(conn: &mut TcpConn, gen_id: u32, force_cancel: bool) {
    if let Some(s) = conn.streams.remove(&gen_id) {
        s.close_tx_budget();
        if force_cancel || !s.request_ended {
            s.cancel_handle.cancel();
        }
        if let Some(src) = &s.subgraph_source {
            src.complete();
        }
    }
}

impl TcpConn {
    /// A concluded slot can still be waiting for earlier replies. Keep its stream alive
    /// until the sequencer reaches it. An unanswered slot closes without a response.
    pub(super) fn close_h1_pipeline_at(&mut self, gen_id: u32) -> bool {
        if self.h1_barrier_gen == Some(gen_id) {
            return false;
        }
        let Some(stream) = self.streams.get_mut(&gen_id) else {
            return false;
        };
        stream.h1_keep_alive = false;
        let slot = stream.h1_slot.take();
        self.stop_h1_pipeline_input();
        if let Some(slot) = slot {
            slot.complete(H1SequencedOut::AbortConnection {
                gen_id: Some(gen_id),
            });
        }
        true
    }

    fn stop_h1_pipeline_input(&mut self) {
        // A unary responder only runs after its entire request arrives. Any partial
        // body belongs to a later slot and must not turn peer EOF into an abort.
        if let Some(later) = self.h1_reading_body_gen.take() {
            cleanup_h1_stream(self, later, true);
        }
        self.stop_h1_intake();
    }

    fn h1_input_finished(&self) -> bool {
        self.h1_pipeline_stopped && self.h1_reading_body_gen.is_none()
    }

    pub(super) fn stop_h1_intake(&mut self) {
        self.h1_pipeline_stopped = true;
        self.h1_deferred_barrier = None;
        if self.h1_input_finished() {
            self.rx_leftover.clear();
        }
    }
}

impl<H: HttpService> TcpConnSource<H> {
    pub(crate) fn feed_h1_piece(&self, state: &mut TcpConnState<H>, piece: Piece) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        // Continue reading for peer EOF, but drop bytes beyond the final body.
        if conn.h1_input_finished() {
            return;
        }
        conn.rx_leftover.push_back(piece);
        self.pump_h1_rx(state);
    }

    pub(crate) fn pump_h1_rx(&self, state: &mut TcpConnState<H>) {
        let max_pipelined = state.config.max_h1_pipelined_requests;
        loop {
            let next_piece = {
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if conn.abort_now || conn.closing_after_tx {
                    return;
                }
                if conn.h1_reading_body_gen.is_none()
                    && (conn.h1_pipeline_stopped || conn.h1_deferred_barrier.is_some())
                {
                    return;
                }
                if let Some(gen_id) = conn.h1_barrier_gen
                    && conn.streams.get(&gen_id).is_some_and(|s| s.request_ended)
                {
                    return;
                }
                if conn.h1_reading_body_gen.is_none()
                    && conn.h1_barrier_gen.is_none()
                    && conn.h1_pending_pipeline() >= max_pipelined
                {
                    return;
                }
                let Some(p) = conn.rx_leftover.pop_front() else {
                    if conn.peer_eof {
                        let unfinished = conn.streams.values().any(|s| !s.request_ended);
                        if unfinished {
                            if let Some(h1) = conn.proto.h1_mut() {
                                h1.mark_closing();
                            }
                            self.abort_conn(state, StreamAbortReason::PeerClosed);
                        } else if conn.streams.is_empty() && conn.h1_pending_pipeline() == 0 {
                            if let Some(h1) = conn.proto.h1_mut() {
                                h1.mark_closing();
                            }
                            conn.closing_after_tx = true;
                        }
                    }
                    return;
                };
                p
            };

            let mut cur = next_piece;
            while !cur.is_empty() {
                let feed_res = {
                    let Some(conn) = state.conn.as_mut() else {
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
                        let sequenced = if let Some(conn) = state.conn.as_mut() {
                            conn.stop_h1_intake();
                            if conn.h1_pending_pipeline() > 0 {
                                let slot = ensure_h1_pipeline(conn, max_pipelined).register();
                                slot.complete(H1SequencedOut::Error {
                                    gen_id: None,
                                    reply,
                                    is_head_request: false,
                                    request_version: Version::Http11,
                                    force_close: true,
                                });
                                true
                            } else {
                                if let Some(h1) = conn.proto.h1_mut() {
                                    let _ = h1.encode_error_reply(&reply, true, &mut conn.tx_plain);
                                }
                                conn.closing_after_tx = true;
                                false
                            }
                        } else {
                            false
                        };
                        if sequenced {
                            self.drain_h1_sequencer_only(state, false);
                        }
                        return;
                    }
                    Ok((used, ev)) => {
                        let _ = cur.split_to(used);
                        let pause_after = self.handle_h1_event(state, ev, !cur.is_empty());
                        if pause_after {
                            if let Some(conn) = state.conn.as_mut() {
                                if conn.h1_input_finished() {
                                    conn.rx_leftover.clear();
                                } else if !cur.is_empty() {
                                    conn.rx_leftover.push_front(cur);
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

    /// Handles one `H1RequestEvent`. Returns `true` if parsing should pause.
    fn handle_h1_event(
        &self,
        state: &mut TcpConnState<H>,
        ev: H1RequestEvent,
        has_more_in_cur: bool,
    ) -> bool {
        let max_pipelined = state.config.max_h1_pipelined_requests;
        match ev {
            H1RequestEvent::NeedMore => false,
            H1RequestEvent::Head {
                head,
                framing,
                keep_alive,
                expect_continue,
                end_stream,
            } => {
                let draining_first = state.draining_first_request();
                let Some(conn) = state.conn.as_mut() else {
                    return true;
                };
                if conn.h1_pipeline_stopped {
                    if conn.streams.is_empty() && conn.h1_pending_pipeline() == 0 {
                        conn.closing_after_tx = true;
                    }
                    return true;
                }
                if draining_first {
                    conn.h1_pipeline_stopped = true;
                    if let Some(h1) = conn.proto.h1_mut() {
                        h1.mark_closing();
                    }
                    self.notify_intake_done();
                }
                let keep_alive = keep_alive && !draining_first;
                state.record_request();
                let Some(service) = state.service.as_ref() else {
                    return true;
                };
                let decision = service.classify(&head);
                let is_head = head.method == Method::Head;
                let version = head.version;
                let upgrade = has_upgrade_header(&head);

                match decision {
                    RouteDecision::EarlyResponse {
                        head: mut resp_head,
                        body,
                    } => {
                        self.maybe_inject_alt_svc(state, &mut resp_head);
                        let force_close =
                            !end_stream || !keep_alive || upgrade || resp_head.close_connection;
                        if let Some(conn) = state.conn.as_mut() {
                            if force_close {
                                conn.h1_pipeline_stopped = true;
                            }
                            let slot = ensure_h1_pipeline(conn, max_pipelined).register();
                            slot.complete(H1SequencedOut::Response {
                                gen_id: None,
                                interim_heads: Vec::new(),
                                head: resp_head,
                                body,
                                is_head_request: is_head,
                                request_version: version,
                                keep_alive,
                                force_close,
                            });
                        }
                        self.drain_h1_sequencer_only(state, has_more_in_cur);
                        let Some(conn) = state.conn.as_ref() else {
                            return true;
                        };
                        force_close
                            || conn.closing_after_tx
                            || conn.h1_pending_pipeline() >= max_pipelined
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
                                version,
                                Some(&head),
                            );
                            if let Some(conn) = state.conn.as_mut() {
                                conn.h1_pipeline_stopped = true;
                                let slot = ensure_h1_pipeline(conn, max_pipelined).register();
                                slot.complete(H1SequencedOut::Error {
                                    gen_id: None,
                                    reply,
                                    is_head_request: is_head,
                                    request_version: version,
                                    force_close: true,
                                });
                            }
                            self.drain_h1_sequencer_only(state, false);
                            return true;
                        }

                        // RFC 9112: only pipeline complete or fixed-length unary requests without
                        // `Upgrade`, `Expect: 100-continue`, or chunked/streaming bodies.
                        let pipelineable = method == CommunicationMethod::SingleResponse
                            && framing != RequestBodyFraming::Chunked
                            && !expect_continue
                            && !upgrade;

                        if pipelineable {
                            if !keep_alive && let Some(conn) = state.conn.as_mut() {
                                conn.h1_pipeline_stopped = true;
                            }
                            self.open_h1_pipelined_stream(
                                state,
                                head,
                                max_body_bytes,
                                keep_alive,
                                end_stream,
                            );
                            if !end_stream {
                                return false;
                            }
                            let at_cap = state
                                .conn
                                .as_ref()
                                .is_none_or(|c| c.h1_pending_pipeline() >= max_pipelined);
                            !keep_alive || at_cap
                        } else {
                            let has_earlier = state.conn.as_ref().is_some_and(|c| {
                                c.h1_pending_pipeline() > 0 || !c.streams.is_empty()
                            });
                            if has_earlier {
                                if let Some(conn) = state.conn.as_mut() {
                                    conn.h1_deferred_barrier = Some(DeferredH1Barrier {
                                        head,
                                        keep_alive,
                                        expect_continue,
                                        end_stream,
                                        method,
                                        ordered,
                                        max_body_bytes,
                                        subgraph_receiver: None,
                                    });
                                }
                                return true;
                            }
                            self.start_h1_barrier(
                                state,
                                DeferredH1Barrier {
                                    head,
                                    keep_alive,
                                    expect_continue,
                                    end_stream,
                                    method,
                                    ordered,
                                    max_body_bytes,
                                    subgraph_receiver: None,
                                },
                            );
                            end_stream
                        }
                    }
                    RouteDecision::AttachSubgraph {
                        method,
                        ordered,
                        receiver,
                    } => {
                        let has_earlier = state
                            .conn
                            .as_ref()
                            .is_some_and(|c| c.h1_pending_pipeline() > 0 || !c.streams.is_empty());
                        let barrier = DeferredH1Barrier {
                            head,
                            keep_alive,
                            expect_continue,
                            end_stream,
                            method,
                            ordered,
                            max_body_bytes: None,
                            subgraph_receiver: Some(receiver),
                        };
                        if has_earlier {
                            if let Some(conn) = state.conn.as_mut() {
                                conn.h1_deferred_barrier = Some(barrier);
                            }
                            return true;
                        }
                        self.start_h1_barrier(state, barrier);
                        end_stream
                    }
                }
            }
            H1RequestEvent::BodyPiece { piece, end_stream } => {
                let Some(gen_id) = state.conn.as_ref().and_then(|c| c.h1_reading_body_gen) else {
                    return true;
                };
                let piece_len = piece.len();
                let over_limit = {
                    let Some(conn) = state.conn.as_mut() else {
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
                        .conn
                        .as_ref()
                        .and_then(|c| c.streams.get(&gen_id))
                        .and_then(|s| s.request_head.clone());
                    let reply = self.format_error_reply(
                        state,
                        413,
                        ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                        Version::Http11,
                        req_head.as_ref(),
                    );
                    let sequenced = if let Some(conn) = state.conn.as_mut() {
                        conn.h1_reading_body_gen = None;
                        conn.h1_pipeline_stopped = true;
                        let slot_info = conn.streams.get_mut(&gen_id).and_then(|s| {
                            s.h1_slot
                                .take()
                                .map(|slot| (slot, s.h1_is_head, s.h1_version))
                        });
                        if let Some((slot, is_head_request, request_version)) = slot_info {
                            slot.complete(H1SequencedOut::Error {
                                gen_id: Some(gen_id),
                                reply,
                                is_head_request,
                                request_version,
                                force_close: true,
                            });
                            true
                        } else {
                            if let Some(s) = conn.streams.remove(&gen_id) {
                                s.close_tx_budget();
                                s.cancel_handle.cancel();
                            }
                            conn.h1_barrier_gen = None;
                            if let Some(h1) = conn.proto.h1_mut() {
                                let _ = h1.encode_error_reply(&reply, true, &mut conn.tx_plain);
                            }
                            conn.closing_after_tx = true;
                            false
                        }
                    } else {
                        false
                    };
                    if sequenced {
                        self.drain_h1_sequencer_only(state, false);
                    }
                    return true;
                }

                if end_stream && let Some(conn) = state.conn.as_mut() {
                    conn.h1_reading_body_gen = None;
                }

                let (is_streaming, is_pipelined, keep_alive) =
                    match state.conn.as_ref().and_then(|c| c.streams.get(&gen_id)) {
                        Some(s) => (
                            s.method.is_client_streaming(),
                            s.h1_slot.is_some(),
                            s.h1_keep_alive,
                        ),
                        None => return true,
                    };

                if is_streaming {
                    let stream_snapshot = {
                        let Some(conn) = state.conn.as_mut() else {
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
                    end_stream
                } else {
                    let ready_unary = {
                        let Some(conn) = state.conn.as_mut() else {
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
                    if !end_stream {
                        return false;
                    }
                    if is_pipelined {
                        let at_cap = state.conn.as_ref().is_none_or(|c| {
                            c.h1_pipeline_stopped || c.h1_pending_pipeline() >= max_pipelined
                        });
                        !keep_alive || at_cap
                    } else {
                        true
                    }
                }
            }
            H1RequestEvent::Complete { trailers } => {
                let Some(gen_id) = state.conn.as_ref().and_then(|c| c.h1_reading_body_gen) else {
                    return true;
                };
                if let Some(conn) = state.conn.as_mut() {
                    conn.h1_reading_body_gen = None;
                }
                let is_streaming = state
                    .conn
                    .as_ref()
                    .and_then(|c| c.streams.get(&gen_id))
                    .is_some_and(|s| s.method.is_client_streaming());

                if is_streaming {
                    let dispatch = {
                        let Some(conn) = state.conn.as_mut() else {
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
                        let Some(conn) = state.conn.as_mut() else {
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

    /// Opens a pipelined HTTP/1.1 unary request backed by a [`Sequencer`] [`Slot`] and dispatched
    /// as an **unordered** pullable `HttpFrame` so workers execute pipelined requests in parallel
    /// while responses write onto `tx_plain` strictly in arrival order.
    fn open_h1_pipelined_stream(
        &self,
        state: &mut TcpConnState<H>,
        head: RequestHead,
        max_body_bytes: Option<usize>,
        keep_alive: bool,
        end_stream: bool,
    ) {
        if state.conn.is_none() {
            return;
        }
        let gen_id = state.alloc_stream_gen();
        let max_pipelined = state.config.max_h1_pipelined_requests;
        let is_head = head.method == Method::Head;
        let version = head.version;

        let token = StreamToken::new(self.conn_id(), gen_id);
        let stream_id_hash =
            mix_with_zero_check(token.as_u64() ^ ((u64::from(self.conn_id()) << 32) | 0x4831_0001));
        let ready_sink: Arc<dyn FrameSink> = self.ready_sink();
        let kill_switch = Arc::new(AtomicBool::new(false));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            Some(self.frame_control_tx()),
            Some(self.wake_handle()),
            Some(Arc::clone(&ready_sink)),
        );
        let drain_handle = state.drain_handle(&ready_sink);
        let peer_eof_handle = PeerEofHandle::new(Some(Arc::clone(&ready_sink)));
        if state.conn.as_ref().is_some_and(|c| c.peer_eof) {
            peer_eof_handle.mark_peer_eof();
        }

        let slot = {
            let conn = state.conn.as_mut().expect("checked");
            ensure_h1_pipeline(conn, max_pipelined).register()
        };

        let stream_state = open_stream_slot(state.service.as_ref(), &head);
        let stream = ActiveStream {
            token,
            #[cfg(feature = "http2")]
            h2_stream_id: None,
            #[cfg(feature = "http2")]
            h2_tracked_queued_bytes: 0,
            method: CommunicationMethod::SingleResponse,
            // Pipelined unary requests are independent single-frame work items; dispatch them
            // unordered so workers pull and run them in parallel while Sequencer orders replies.
            ordered: false,
            stream_id_hash,
            max_body_bytes,
            body_bytes_seen: 0,
            request_head: Some(head.clone()),
            buffered_body: PieceChain::empty(),
            request_ended: end_stream,
            response_head_sent: false,
            response_done: false,
            #[cfg(feature = "http2")]
            close_after_response: false,
            h1_is_head: is_head,
            h1_version: version,
            h1_keep_alive: keep_alive,
            h1_slot: Some(slot),
            h1_interim_heads: Vec::new(),
            kill_switch,
            cancel_handle,
            drain_handle,
            peer_eof_handle,
            tx_budget: None,
            responder_state: ServerResponder::new_shared_state(),
            credit: None,
            subgraph_source: None,
            stream_state,
        };
        let dispatch = clone_stream_dispatch(&stream);

        if let Some(conn) = state.conn.as_mut() {
            if !end_stream {
                conn.h1_reading_body_gen = Some(gen_id);
            }
            conn.streams.insert(gen_id, stream);
        }

        if end_stream {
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

    fn start_h1_barrier(&self, state: &mut TcpConnState<H>, barrier: DeferredH1Barrier) {
        let DeferredH1Barrier {
            head,
            keep_alive,
            expect_continue,
            end_stream,
            method,
            ordered,
            max_body_bytes,
            subgraph_receiver,
        } = barrier;

        if expect_continue
            && let Some(conn) = state.conn.as_mut()
            && let Some(h1) = conn.proto.h1_mut()
        {
            h1.encode_continue(&mut conn.tx_plain);
        }

        if method.is_server_streaming() || method.is_client_streaming() {
            state.counters.inc_streams();
        }
        if state.conn.is_none() {
            return;
        }
        let gen_id = state.alloc_stream_gen();
        let is_head = head.method == Method::Head;
        let version = head.version;

        let token = StreamToken::new(self.conn_id(), gen_id);
        let stream_id_hash =
            mix_with_zero_check(token.as_u64() ^ ((u64::from(self.conn_id()) << 32) | 0x4831_0001));
        let ready_sink: Arc<dyn FrameSink> = self.ready_sink();
        let kill_switch = Arc::new(AtomicBool::new(false));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            Some(self.frame_control_tx()),
            Some(self.wake_handle()),
            Some(Arc::clone(&ready_sink)),
        );
        let drain_handle = state.drain_handle(&ready_sink);
        let peer_eof_handle = PeerEofHandle::new(Some(Arc::clone(&ready_sink)));
        if state.conn.as_ref().is_some_and(|c| c.peer_eof) {
            peer_eof_handle.mark_peer_eof();
        }
        let tx_budget = if method.is_server_streaming() {
            state.config.max_stream_tx_bytes.map(|cap| {
                let budget = Arc::new(StreamTxBudget::new(cap, Some(Arc::clone(&ready_sink))));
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
                Some(self.wake_handle()),
            );
            Arc::clone(&src).add_downstream(rx);
            src
        });

        let stream_state = open_stream_slot(state.service.as_ref(), &head);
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
            #[cfg(feature = "http2")]
            close_after_response: false,
            h1_is_head: is_head,
            h1_version: version,
            h1_keep_alive: keep_alive,
            h1_slot: None,
            h1_interim_heads: Vec::new(),
            kill_switch,
            cancel_handle,
            drain_handle,
            peer_eof_handle,
            tx_budget,
            responder_state: ServerResponder::new_shared_state(),
            credit: None,
            subgraph_source,
            stream_state,
        };
        let dispatch = clone_stream_dispatch(&stream);

        if let Some(conn) = state.conn.as_mut() {
            conn.h1_barrier_gen = Some(gen_id);
            conn.h1_reading_body_gen = (!end_stream).then_some(gen_id);
            if !keep_alive {
                conn.stop_h1_intake();
            }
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

    /// Drains concluded [`Sequencer`] outputs into `tx_plain` without touching `rx_leftover`
    /// or re-entering `pump_h1_rx`. Safe to call from inside `pump_h1_rx` / `handle_h1_event`
    /// while the caller still holds unparsed bytes in a local slice (`has_unparsed_in_cur`).
    fn drain_h1_sequencer_only(&self, state: &mut TcpConnState<H>, has_unparsed_in_cur: bool) {
        let stopping = state.stop_policy.is_some();

        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        loop {
            let next = conn
                .h1_pipeline
                .as_mut()
                .and_then(H1Pipeline::poll_concluded);
            let Some(out) = next else {
                break;
            };
            if conn.abort_now || conn.closing_after_tx {
                if let Some(gen_id) = out.gen_id() {
                    cleanup_h1_stream(conn, gen_id, false);
                }
                continue;
            }
            let pending_after = conn.h1_pending_pipeline();
            let is_last = pending_after == 0
                && (stopping
                    || conn.h1_pipeline_stopped
                    || (!has_unparsed_in_cur
                        && conn.rx_leftover.is_empty()
                        && conn.h1_deferred_barrier.is_none()));

            let close_requested = conn.h1_pipeline_stopped
                && out
                    .gen_id()
                    .and_then(|id| conn.streams.get(&id))
                    .is_some_and(|s| !s.h1_keep_alive);
            match out {
                H1SequencedOut::Response {
                    gen_id,
                    interim_heads,
                    head,
                    body,
                    is_head_request,
                    request_version,
                    keep_alive,
                    force_close,
                } => {
                    let close_now = close_requested
                        || force_close
                        || !keep_alive
                        || ((stopping || conn.peer_eof) && is_last);
                    if let Some(h1) = conn.proto.h1_mut() {
                        for interim in &interim_heads {
                            let _ = h1.encode_pipelined_response(
                                interim,
                                PieceChain::empty(),
                                is_head_request,
                                request_version,
                                true,
                                &mut conn.tx_plain,
                            );
                        }
                        if h1
                            .encode_pipelined_response(
                                &head,
                                body,
                                is_head_request,
                                request_version,
                                !close_now,
                                &mut conn.tx_plain,
                            )
                            .is_err()
                        {
                            h1.mark_closing();
                            conn.closing_after_tx = true;
                        } else if close_now {
                            conn.closing_after_tx = true;
                        }
                    }
                    if let Some(gen_id) = gen_id {
                        cleanup_h1_stream(conn, gen_id, force_close);
                    }
                }
                H1SequencedOut::Error {
                    gen_id,
                    reply,
                    is_head_request,
                    request_version,
                    force_close,
                } => {
                    let close_now =
                        close_requested || force_close || ((stopping || conn.peer_eof) && is_last);
                    if let Some(h1) = conn.proto.h1_mut() {
                        let mut head =
                            ResponseHead::new(reply.status).with_version(Version::Http11);
                        head.headers = reply.headers;
                        let _ = h1.encode_pipelined_response(
                            &head,
                            reply.body,
                            is_head_request,
                            request_version,
                            !close_now,
                            &mut conn.tx_plain,
                        );
                        if close_now {
                            conn.closing_after_tx = true;
                        }
                    }
                    if let Some(gen_id) = gen_id {
                        cleanup_h1_stream(conn, gen_id, force_close);
                    }
                }
                H1SequencedOut::AbortConnection { gen_id } => {
                    if let Some(gen_id) = gen_id {
                        cleanup_h1_stream(conn, gen_id, true);
                    }
                    if let Some(h1) = conn.proto.h1_mut() {
                        h1.mark_closing();
                    }
                    conn.closing_after_tx = true;
                }
            }
            if conn.closing_after_tx {
                self.finish_connection_close(state);
                return;
            }
        }
    }

    /// Drains concluded [`Sequencer`] outputs and resumes any deferred barrier or paused
    /// `rx_leftover` parsing. Only called outside `pump_h1_rx`.
    pub(super) fn drain_h1_sequencer_and_resume(&self, state: &mut TcpConnState<H>) {
        self.drain_h1_sequencer_only(state, false);

        let max_pipelined = state.config.max_h1_pipelined_requests;
        let mut deferred_to_start: Option<DeferredH1Barrier> = None;
        let mut should_pump_next = false;

        if let Some(conn) = state.conn.as_mut()
            && !conn.closing_after_tx
            && !conn.abort_now
        {
            if conn.h1_pending_pipeline() == 0
                && conn.streams.is_empty()
                && conn.h1_deferred_barrier.is_some()
            {
                deferred_to_start = conn.h1_deferred_barrier.take();
            } else if conn.h1_barrier_gen.is_none()
                && conn.h1_deferred_barrier.is_none()
                && !conn.h1_pipeline_stopped
                && conn.h1_pending_pipeline() < max_pipelined
                && !conn.rx_leftover.is_empty()
            {
                should_pump_next = true;
            } else if conn.peer_eof
                && conn.streams.is_empty()
                && conn.h1_pending_pipeline() == 0
                && conn.rx_leftover.is_empty()
                && conn.h1_deferred_barrier.is_none()
            {
                if let Some(h1) = conn.proto.h1_mut() {
                    h1.mark_closing();
                }
                conn.closing_after_tx = true;
            }
        }

        if let Some(barrier) = deferred_to_start {
            let needs_body = !barrier.end_stream;
            self.start_h1_barrier(state, barrier);
            if needs_body {
                self.pump_h1_rx(state);
            }
        } else if should_pump_next {
            self.pump_h1_rx(state);
        }
    }

    pub(crate) fn on_h1_fail_from_frame(
        &self,
        state: &mut TcpConnState<H>,
        gen_id: u32,
        origin: ServerErrorOrigin,
    ) {
        let Some((already_sent, response_done, req_head)) = state
            .conn
            .as_ref()
            .and_then(|c| c.streams.get(&gen_id))
            .map(|s| {
                (
                    s.response_head_sent,
                    s.response_done,
                    s.request_head.clone(),
                )
            })
        else {
            return;
        };

        if response_done {
            if let Some(conn) = state.conn.as_mut() {
                let is_barrier = conn.h1_barrier_gen == Some(gen_id);
                if is_barrier {
                    let ended = if let Some(s) = conn.streams.remove(&gen_id) {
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
                    if !ended {
                        if let Some(h1) = conn.proto.h1_mut() {
                            h1.mark_closing();
                        }
                        conn.h1_barrier_gen = None;
                        conn.h1_reading_body_gen = None;
                        conn.closing_after_tx = true;
                    }
                }
            }
            return;
        }

        if already_sent {
            if let Some(conn) = state.conn.as_mut() {
                if let Some(s) = conn.streams.remove(&gen_id) {
                    s.close_tx_budget();
                    s.cancel_handle.cancel();
                    if let Some(src) = &s.subgraph_source {
                        src.complete();
                    }
                }
                if let Some(h1) = conn.proto.h1_mut() {
                    h1.mark_closing();
                }
                conn.h1_barrier_gen = None;
                conn.h1_reading_body_gen = None;
                conn.closing_after_tx = true;
            }
            return;
        }

        let reply = self.format_error_reply(state, 500, origin, Version::Http11, req_head.as_ref());
        let sequenced = if let Some(conn) = state.conn.as_mut() {
            let slot_info = conn.streams.get_mut(&gen_id).and_then(|s| {
                s.h1_slot.take().map(|slot| {
                    s.response_head_sent = true;
                    s.response_done = true;
                    (
                        slot,
                        s.h1_is_head,
                        s.h1_version,
                        !s.request_ended || !s.h1_keep_alive,
                    )
                })
            });
            if let Some((slot, is_head_request, request_version, force_close)) = slot_info {
                slot.complete(H1SequencedOut::Error {
                    gen_id: Some(gen_id),
                    reply,
                    is_head_request,
                    request_version,
                    force_close,
                });
                true
            } else {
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
                if conn.h1_barrier_gen == Some(gen_id) {
                    conn.h1_barrier_gen = None;
                }
                if conn.h1_reading_body_gen == Some(gen_id) {
                    conn.h1_reading_body_gen = None;
                }
                if conn.peer_eof && conn.rx_leftover.is_empty() {
                    conn.closing_after_tx = true;
                }
                false
            }
        } else {
            false
        };

        if sequenced {
            self.drain_h1_sequencer_and_resume(state);
        } else if state.conn.as_ref().is_some_and(|c| !c.closing_after_tx) {
            self.pump_h1_rx(state);
        }
    }

    pub(crate) fn on_h1_outbound_cmd(
        &self,
        state: &mut TcpConnState<H>,
        gen_id: u32,
        cmd: OutboundCmd,
    ) {
        let is_pipelined = state
            .conn
            .as_ref()
            .and_then(|c| c.streams.get(&gen_id))
            .is_some_and(|s| s.h1_slot.is_some());

        if is_pipelined {
            self.on_h1_pipelined_outbound_cmd(state, gen_id, cmd);
            return;
        }

        let mut finished_barrier = false;
        match cmd {
            OutboundCmd::Respond {
                mut head,
                body,
                end_stream,
                ..
            } => {
                self.maybe_inject_alt_svc(state, &mut head);
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if conn.h1_barrier_gen != Some(gen_id) {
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
                        finished_barrier = true;
                        if !h1.should_keep_alive() {
                            conn.closing_after_tx = true;
                        }
                    }
                }
            }
            OutboundCmd::OpenStream { mut head, .. } => {
                self.maybe_inject_alt_svc(state, &mut head);
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if conn.h1_barrier_gen != Some(gen_id) {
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
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if conn.h1_barrier_gen != Some(gen_id) || !conn.h1_chunked_response {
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
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if conn.h1_barrier_gen != Some(gen_id) || !conn.h1_chunked_response {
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
                finished_barrier = true;
            }
            OutboundCmd::Complete { .. } => {
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if conn.h1_barrier_gen != Some(gen_id) || !conn.h1_chunked_response {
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
                finished_barrier = true;
            }
            OutboundCmd::Reset { .. } => {
                if let Some(conn) = state.conn.as_mut() {
                    if let Some(s) = conn.streams.remove(&gen_id) {
                        s.close_tx_budget();
                        s.cancel_handle.cancel();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                    conn.h1_barrier_gen = None;
                    conn.h1_reading_body_gen = None;
                    conn.closing_after_tx = true;
                    if let Some(h1) = conn.proto.h1_mut() {
                        h1.mark_closing();
                    }
                }
                return;
            }
            // Taken out before dispatch by the connection's `on_outbound_cmd`.
            OutboundCmd::CloseConnection { .. } | OutboundCmd::AbortConnection { .. } => {}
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
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if conn.h1_barrier_gen != Some(gen_id) {
                    return;
                }
                let force_close = conn.streams.get(&gen_id).is_some_and(|s| !s.request_ended);
                if let Some(h1) = conn.proto.h1_mut() {
                    let _ = h1.encode_error_reply(&reply, force_close, &mut conn.tx_plain);
                    if !h1.should_keep_alive() {
                        conn.closing_after_tx = true;
                    }
                }
                finished_barrier = true;
            }
        }

        if finished_barrier {
            let should_pump_next = {
                let Some(conn) = state.conn.as_mut() else {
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
                conn.h1_barrier_gen = None;
                if conn.h1_reading_body_gen == Some(gen_id) {
                    conn.h1_reading_body_gen = None;
                }
                if conn.peer_eof && conn.rx_leftover.is_empty() {
                    conn.closing_after_tx = true;
                }
                !conn.closing_after_tx && !conn.rx_leftover.is_empty()
            };
            if should_pump_next {
                self.pump_h1_rx(state);
            }
        }
    }

    fn on_h1_pipelined_outbound_cmd(
        &self,
        state: &mut TcpConnState<H>,
        gen_id: u32,
        cmd: OutboundCmd,
    ) {
        match cmd {
            OutboundCmd::Respond {
                mut head,
                body,
                end_stream,
                ..
            } => {
                self.maybe_inject_alt_svc(state, &mut head);
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                let Some(stream) = conn.streams.get_mut(&gen_id) else {
                    return;
                };
                if !end_stream {
                    stream.h1_interim_heads.push(head);
                    return;
                }
                if let Some(slot) = stream.h1_slot.take() {
                    stream.response_head_sent = true;
                    stream.response_done = true;
                    let interim_heads = take(&mut stream.h1_interim_heads);
                    let force_close = !stream.request_ended && head.status >= 200;
                    let close = head.close_connection;

                    slot.complete(H1SequencedOut::Response {
                        gen_id: Some(gen_id),
                        interim_heads,
                        head,
                        body,
                        is_head_request: stream.h1_is_head,
                        request_version: stream.h1_version,
                        keep_alive: stream.h1_keep_alive && !close,
                        force_close,
                    });
                    if close {
                        conn.stop_h1_pipeline_input();
                    }
                }
            }
            // Taken out before dispatch by the connection's `on_outbound_cmd`.
            OutboundCmd::CloseConnection { .. } | OutboundCmd::AbortConnection { .. } => {}
            OutboundCmd::SendError {
                status,
                headers,
                body,
                ..
            } => {
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                let Some(stream) = conn.streams.get_mut(&gen_id) else {
                    return;
                };
                if let Some(slot) = stream.h1_slot.take() {
                    stream.response_head_sent = true;
                    stream.response_done = true;
                    slot.complete(H1SequencedOut::Error {
                        gen_id: Some(gen_id),
                        reply: ErrorReply {
                            status,
                            headers,
                            body,
                        },
                        is_head_request: stream.h1_is_head,
                        request_version: stream.h1_version,
                        force_close: !stream.request_ended || !stream.h1_keep_alive,
                    });
                }
            }
            OutboundCmd::Reset { .. } => {
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                let Some(stream) = conn.streams.get_mut(&gen_id) else {
                    return;
                };
                if let Some(slot) = stream.h1_slot.take() {
                    stream.response_done = true;
                    slot.complete(H1SequencedOut::AbortConnection {
                        gen_id: Some(gen_id),
                    });
                }
            }
            OutboundCmd::OpenStream { .. }
            | OutboundCmd::SendPieces { .. }
            | OutboundCmd::SendTrailers { .. }
            | OutboundCmd::Complete { .. } => {}
        }
    }

    pub(crate) fn handle_h1_peer_eof(&self, state: &mut TcpConnState<H>) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        let has_unfinished = conn.streams.values().any(|s| !s.request_ended);
        for stream in conn.streams.values() {
            stream.peer_eof_handle.mark_peer_eof();
        }
        if has_unfinished {
            if let Some(h1) = conn.proto.h1_mut() {
                h1.mark_closing();
            }
            self.abort_conn(state, StreamAbortReason::PeerClosed);
            return;
        }
        let has_remaining = !conn.rx_leftover.is_empty() || conn.h1_deferred_barrier.is_some();
        if conn.streams.is_empty() && conn.h1_pending_pipeline() == 0 && !has_remaining {
            if let Some(h1) = conn.proto.h1_mut() {
                h1.mark_closing();
            }
            conn.closing_after_tx = true;
        } else if conn.h1_barrier_gen.is_some()
            && !has_remaining
            && let Some(h1) = conn.proto.h1_mut()
        {
            // Half-close after a complete barrier request with no pipelined bytes waiting:
            // let the in-flight response finish and close after TX flushes.
            h1.mark_closing();
        }
    }
}

pub(crate) fn h1_parse_to_legacy(err: &H1ParseError) -> crate::message::ParseError {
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
