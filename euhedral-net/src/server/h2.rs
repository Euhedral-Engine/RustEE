//! HTTP/2 stream dispatch, flow-control credit replenishment, and outbound encoding on
//! [`TcpConnSource`](super::conn::TcpConnSource).

use std::mem::take;
use std::num::{NonZeroU32, NonZeroUsize};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use euhedral_core::generics::{FrameSink, LatticeReceiver, LatticeSource};
use euhedral_hashing::hasher_api::mix_with_zero_check;

use crate::error::{ErrorReply, ServerErrorOrigin, StreamAbortReason};
use crate::frame::{
    CancelHandle, CommunicationMethod, HttpService, OutboundCmd, PeerEofHandle, RouteDecision,
    ServerInbound, ServerResponder, StreamCredit, StreamSourceHandle, StreamToken, StreamTxBudget,
};
use crate::message::{KnownHeader, RequestHead, ResponseHead, Version};
use crate::piece::{Piece, PieceChain};
use crate::proto::h2::H2Event;
use crate::proto::h2::frame::H2ErrorCode;

use super::conn::{
    ActiveStream, ConnProto, TcpConnSource, TcpConnState, clone_stream_dispatch, open_stream_slot,
};

impl<H: HttpService> TcpConnSource<H> {
    pub(crate) fn feed_h2_piece(&self, state: &mut TcpConnState<H>, piece: Piece) {
        let draining_first = state.draining_first_request();
        let (feed_res, events) = {
            let Some(conn) = state.conn.as_mut() else {
                return;
            };
            conn.h2_events_scratch.clear();
            let ConnProto::Http2(h2) = &mut conn.proto else {
                return;
            };
            if draining_first {
                h2.shutdown_after_next_request();
            }
            let res = h2.feed(piece, &mut conn.h2_events_scratch);
            let evs = take(&mut conn.h2_events_scratch);
            (res, evs)
        };

        for ev in events {
            self.handle_h2_event(state, ev);
        }

        if feed_res.is_err() {
            state.counters.inc_parse_errors();
            if let Some(conn) = state.conn.as_mut() {
                conn.closing_after_tx = true;
            }
        }

        if state.stop_policy.is_some()
            && state.conn.as_ref().is_some_and(|c| match &c.proto {
                ConnProto::Http2(h2) => h2.is_goaway_finalized(),
                _ => false,
            })
        {
            state.goaway_grace = None;
            self.notify_intake_done();
        }
    }

    fn handle_h2_event(&self, state: &mut TcpConnState<H>, ev: H2Event) {
        match ev {
            H2Event::RequestHeaders {
                stream_id,
                head,
                end_stream,
            } => {
                if state
                    .conn
                    .as_ref()
                    .is_some_and(|conn| conn.close_when_flushed)
                {
                    return;
                }
                state.record_request();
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
                        if let Some(conn) = state.conn.as_mut()
                            && let ConnProto::Http2(h2) = &mut conn.proto
                        {
                            let has_body = !body.is_empty();
                            if h2.send_response(stream_id, &resp_head, !has_body).is_ok() {
                                if has_body {
                                    let _ = h2.send_data(stream_id, body, true);
                                }
                                if !end_stream {
                                    h2.stop_recv_after_response(stream_id, H2ErrorCode::NoError);
                                }
                            }
                        }
                        if resp_head.close_connection {
                            if let Some(conn) = state.conn.as_mut()
                                && let ConnProto::Http2(h2) = &mut conn.proto
                            {
                                h2.close_after_responses(Some(stream_id));
                                conn.close_when_flushed = true;
                            }
                            self.finish_connection_close(state);
                        }
                    }
                    RouteDecision::Handle {
                        method,
                        ordered,
                        max_body_bytes,
                    } => {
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
                            self.send_h2_error_reply(state, stream_id, &reply);
                            if !end_stream
                                && let Some(conn) = state.conn.as_mut()
                                && let ConnProto::Http2(h2) = &mut conn.proto
                            {
                                h2.stop_recv_after_response(stream_id, H2ErrorCode::NoError);
                            }
                            return;
                        }
                        self.open_h2_stream(
                            state,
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
                    .conn
                    .as_ref()
                    .and_then(|c| c.h2_id_to_gen.get(&stream_id).copied())
                else {
                    return;
                };
                let data_len = data.len();
                let over_limit = {
                    let Some(conn) = state.conn.as_mut() else {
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
                        if !end_stream
                            && let Some(conn) = state.conn.as_mut()
                            && let ConnProto::Http2(h2) = &mut conn.proto
                        {
                            h2.stop_recv_after_response(stream_id, H2ErrorCode::NoError);
                        }
                    } else if already_sent {
                        if let Some(conn) = state.conn.as_mut()
                            && let ConnProto::Http2(h2) = &mut conn.proto
                        {
                            let _ = h2.reset_stream(stream_id, H2ErrorCode::EnhanceYourCalm);
                        }
                    } else {
                        let reply = self.format_error_reply(
                            state,
                            413,
                            ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                            Version::Http2,
                            req_head.as_ref(),
                        );
                        self.send_h2_error_reply(state, stream_id, &reply);
                        if !end_stream
                            && let Some(conn) = state.conn.as_mut()
                            && let ConnProto::Http2(h2) = &mut conn.proto
                        {
                            h2.stop_recv_after_response(stream_id, H2ErrorCode::NoError);
                        }
                    }
                    if let Some(conn) = state.conn.as_mut() {
                        conn.h2_id_to_gen.remove(&stream_id);
                        if let Some(s) = conn.streams.remove(&gen_id) {
                            s.close_tx_budget();
                            s.cancel_handle.cancel();
                            if let Some(src) = &s.subgraph_source {
                                src.complete();
                            }
                        }
                    }
                    return;
                }

                let is_streaming = state
                    .conn
                    .as_ref()
                    .and_then(|c| c.streams.get(&gen_id))
                    .is_some_and(|s| s.method.is_client_streaming());

                if is_streaming {
                    let dispatch = {
                        let Some(conn) = state.conn.as_mut() else {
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
                        && let Some(conn) = state.conn.as_mut()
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
                    // Credit the H2 stream window as bounded bytes arrive so buffered bodies
                    // larger than initial_stream_window_bytes never stall before end_stream.
                    let ready_unary = {
                        let Some(conn) = state.conn.as_mut() else {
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
                    .conn
                    .as_ref()
                    .and_then(|c| c.h2_id_to_gen.get(&stream_id).copied())
                else {
                    return;
                };
                let is_streaming = state
                    .conn
                    .as_ref()
                    .and_then(|c| c.streams.get(&gen_id))
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let dispatch = {
                        let Some(conn) = state.conn.as_mut() else {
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
                    if let Some(conn) = state.conn.as_mut()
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
                        let Some(conn) = state.conn.as_mut() else {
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
                    let Some(conn) = state.conn.as_mut() else {
                        return;
                    };
                    let Some(gen_id) = conn.h2_id_to_gen.remove(&stream_id) else {
                        return;
                    };
                    conn.streams.remove(&gen_id)
                };
                if let Some(stream) = removed {
                    self.end_stream(state, stream, StreamAbortReason::PeerReset(error));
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

    #[allow(clippy::too_many_arguments)]
    fn open_h2_stream(
        &self,
        state: &mut TcpConnState<H>,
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
        if state.conn.is_none() {
            return;
        }
        let gen_id = state.alloc_stream_gen();

        let token = StreamToken::new(self.conn_id(), gen_id);
        let stream_id_hash = mix_with_zero_check(
            token.as_u64() ^ (u64::from(stream_id) << 16) ^ u64::from(self.conn_id()),
        );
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
        let threshold = NonZeroU32::new(state.config.h2.stream_window_update_threshold.max(1))
            .expect("non-zero");
        let credit = Arc::new(StreamCredit::new(
            token,
            threshold,
            self.frame_control_tx(),
            Some(self.wake_handle()),
        ));
        let subgraph_source = subgraph_receiver.map(|rx| {
            let src = StreamSourceHandle::new(
                token,
                NonZeroUsize::new(64).unwrap(),
                Some(Arc::clone(&credit)),
                Some(self.wake_handle()),
            );
            Arc::clone(&src).add_downstream(rx);
            src
        });

        let stream_state = open_stream_slot(state.service.as_ref(), &head);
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
            close_after_response: false,
            h1_is_head: false,
            h1_version: Version::Http2,
            h1_keep_alive: true,
            h1_slot: None,
            h1_interim_heads: Vec::new(),
            kill_switch,
            cancel_handle,
            drain_handle,
            peer_eof_handle,
            tx_budget,
            responder_state: ServerResponder::new_shared_state(),
            credit: Some(Arc::clone(&credit)),
            subgraph_source,
            stream_state,
        };
        let dispatch = clone_stream_dispatch(&stream);

        if let Some(conn) = state.conn.as_mut() {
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

    pub(crate) fn on_h2_stream_credit(&self, state: &mut TcpConnState<H>, gen_id: u32) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        let Some(sid) = conn.streams.get(&gen_id).and_then(|s| s.h2_stream_id) else {
            return;
        };
        if let ConnProto::Http2(h2) = &mut conn.proto {
            let _ = h2.drain_stream_credit(sid);
        }
    }

    pub(crate) fn on_h2_fail_from_frame(
        &self,
        state: &mut TcpConnState<H>,
        gen_id: u32,
        sid: u32,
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
                conn.h2_id_to_gen.remove(&sid);
                if !request_ended && let ConnProto::Http2(h2) = &mut conn.proto {
                    h2.stop_recv_after_response(sid, H2ErrorCode::NoError);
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
                conn.h2_id_to_gen.remove(&sid);
                if let ConnProto::Http2(h2) = &mut conn.proto {
                    let _ = h2.reset_stream(sid, H2ErrorCode::InternalError);
                }
            }
            return;
        }

        let reply = self.format_error_reply(state, 500, origin, Version::Http2, req_head.as_ref());
        self.send_h2_error_reply(state, sid, &reply);
        if let Some(conn) = state.conn.as_mut() {
            conn.h2_id_to_gen.remove(&sid);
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
            if !request_ended && let ConnProto::Http2(h2) = &mut conn.proto {
                h2.stop_recv_after_response(sid, H2ErrorCode::NoError);
            }
        }
    }

    pub(crate) fn on_h2_outbound_cmd(
        &self,
        state: &mut TcpConnState<H>,
        gen_id: u32,
        cmd: OutboundCmd,
    ) {
        let Some(stream_id) = state
            .conn
            .as_ref()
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
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if let Some(s) = conn.streams.get_mut(&gen_id) {
                    s.response_head_sent = true;
                    s.response_done = end_stream;
                    s.close_after_response = end_stream && head.close_connection;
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
                let Some(conn) = state.conn.as_mut() else {
                    return;
                };
                if let Some(s) = conn.streams.get_mut(&gen_id) {
                    s.response_head_sent = true;
                    s.close_after_response = head.close_connection;
                }
                if let ConnProto::Http2(h2) = &mut conn.proto {
                    let _ = h2.send_response(stream_id, &head, false);
                }
            }
            OutboundCmd::SendPieces { pieces, .. } => {
                let n = pieces.len_bytes();
                if let Some(conn) = state.conn.as_mut() {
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
                if let Some(conn) = state.conn.as_mut()
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    let _ = h2.send_trailers(stream_id, &trailers);
                }
                finished = true;
            }
            OutboundCmd::Complete { .. } => {
                if let Some(conn) = state.conn.as_mut()
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    let _ = h2.send_data(stream_id, PieceChain::empty(), true);
                }
                finished = true;
            }
            OutboundCmd::Reset { error, .. } => {
                if let Some(conn) = state.conn.as_mut()
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    let _ = h2.reset_stream(stream_id, H2ErrorCode::from_protocol_error(error));
                }
                finished = true;
                force_remove = true;
                cancel_stream = true;
            }
            // Taken out before dispatch by the connection's `on_outbound_cmd`.
            OutboundCmd::CloseConnection { .. } | OutboundCmd::AbortConnection { .. } => {}
            OutboundCmd::SendError {
                status,
                headers,
                body,
                ..
            } => {
                let mut request_ended = true;
                if let Some(conn) = state.conn.as_mut()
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
                self.send_h2_error_reply(state, stream_id, &reply);
                if !request_ended
                    && let Some(conn) = state.conn.as_mut()
                    && let ConnProto::Http2(h2) = &mut conn.proto
                {
                    h2.stop_recv_after_response(stream_id, H2ErrorCode::NoError);
                }
                finished = true;
                force_remove = true;
                cancel_stream = !request_ended;
            }
        }

        if finished
            && state
                .conn
                .as_ref()
                .and_then(|c| c.streams.get(&gen_id))
                .is_some_and(|s| s.close_after_response)
        {
            self.on_close_conn(state, gen_id);
            return;
        }
        if finished && let Some(conn) = state.conn.as_mut() {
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

    pub(crate) fn send_h2_error_reply(
        &self,
        state: &mut TcpConnState<H>,
        stream_id: u32,
        reply: &ErrorReply,
    ) {
        let mut head = ResponseHead::new(reply.status).with_version(Version::Http2);
        head.headers = reply.headers.clone();
        self.maybe_inject_alt_svc(state, &mut head);
        if let Some(conn) = state.conn.as_mut()
            && let ConnProto::Http2(h2) = &mut conn.proto
        {
            let has_body = !reply.body.is_empty();
            if h2.send_response(stream_id, &head, !has_body).is_ok() && has_body {
                let _ = h2.send_data(stream_id, reply.body.clone(), true);
            }
        }
    }

    pub(crate) fn poll_h2_outbound(&self, state: &mut TcpConnState<H>) {
        if let Some(conn) = state.conn.as_mut()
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
            if h2.is_drained() || (conn.close_when_flushed && h2.responses_flushed()) {
                conn.closing_after_tx = true;
            }
        }
    }
}
