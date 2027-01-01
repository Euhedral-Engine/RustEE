//! Routes transport events and sends request frames to the service.

use super::super::conn::open_stream_slot;
use super::{
    H3ActiveStream, H3StreamDispatch, LiveConn, QuicEndpointSource, QuicState, clone_h3_dispatch,
};
use crate::error::{ServerErrorOrigin, StreamAbortReason};
use crate::frame::{
    CancelHandle, CommunicationMethod, DrainHandle, HttpFrameDispatch, HttpService, PeerEofHandle,
    RouteDecision, ServerInbound, ServerResponder, StreamCredit, StreamSourceHandle, StreamToken,
    StreamTxBudget, checkout_http_frame,
};
use crate::message::{KnownHeader, RequestHead};
use crate::piece::PieceChain;
use crate::proto::h3::frame::H3ErrorCode;
use crate::proto::h3::{H3EndpointEvent, H3Event};
use euhedral_core::generics::{FrameSink, LatticeReceiver, LatticeSource};
use euhedral_hashing::hasher_api::mix_with_zero_check;
use quinn_proto::ConnectionHandle;
use std::collections::{VecDeque, hash_map::Entry};
use std::mem::take;
use std::num::{NonZeroU32, NonZeroUsize};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

impl<H: HttpService> QuicEndpointSource<H> {
    // A 0-RTT request can arrive before Connected. Both paths claim the
    // same handle and ConnectionDrained returns its one reservation.
    fn admit_connection(state: &mut QuicState<H>, handle: ConnectionHandle) -> bool {
        let Entry::Vacant(slot) = state.live_conns.entry(handle.0) else {
            return true;
        };
        if !state.counters.try_reserve_quic_connection() {
            return false;
        }
        slot.insert(LiveConn {
            first_gen: state.next_stream_gen,
            closed: false,
        });
        state.counters.inc_accepted();
        true
    }

    pub(super) fn process_endpoint_events(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        events: &mut Vec<H3EndpointEvent>,
    ) {
        for ev in events.drain(..) {
            match ev {
                H3EndpointEvent::Connected { handle } => {
                    Self::admit_connection(state, handle);
                }
                H3EndpointEvent::ConnectionLost { handle, .. } => {
                    self.abort_connection_streams(state, handle, StreamAbortReason::PeerClosed);
                }
                H3EndpointEvent::ConnectionDrained { handle } => {
                    if state.live_conns.remove(&handle.0).is_some() {
                        state.counters.dec_quic_connection();
                    }
                    self.abort_connection_streams(state, handle, StreamAbortReason::PeerClosed);
                }
                H3EndpointEvent::H3 { handle, event } => {
                    self.handle_h3_event(state, handle, event);
                }
            }
        }
    }

    fn end_h3_stream(
        &self,
        state: &mut QuicState<H>,
        mut stream: H3ActiveStream,
        reason: StreamAbortReason,
    ) {
        stream.close_tx_budget();
        stream.cancel_handle.cancel();
        if stream.method.is_client_streaming() && !stream.request_ended {
            // The stream's own kill switch is set above, and a frame carrying it would be
            // dropped unrun: the notice rides a live switch of its own.
            let mut dispatch = clone_h3_dispatch(&stream);
            dispatch.kill_switch = Arc::new(AtomicBool::new(false));
            self.emit_h3_frame(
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

    pub(super) fn abort_connection_streams(
        &self,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        reason: StreamAbortReason,
    ) {
        let keys: Vec<(usize, u64)> = state
            .streams
            .keys()
            .copied()
            .filter(|(h, _)| *h == handle.0)
            .collect();
        for key in keys {
            if let Some(stream) = state.streams.remove(&key) {
                state.token_to_stream.remove(&stream.token);
                if matches!(reason, StreamAbortReason::PeerClosed) {
                    stream.peer_eof_handle.mark_peer_eof();
                }
                self.end_h3_stream(state, stream, reason);
            }
        }
    }

    pub(super) fn reconcile_tx_budgets(&self, state: &mut QuicState<H>) {
        if !state.has_pending_tx_credits {
            return;
        }
        let mut any_remaining = false;
        for stream in state.streams.values_mut() {
            if stream.pending_h3_credits.is_empty() {
                continue;
            }
            let consumed = state
                .core
                .stream_outbound_consumed(stream.handle, stream.stream_id);
            while let Some(&(watermark, bytes)) = stream.pending_h3_credits.front() {
                if consumed.is_none_or(|c| watermark <= c) {
                    let _ = stream.pending_h3_credits.pop_front();
                    if let Some(budget) = &stream.tx_budget {
                        budget.release(bytes);
                    }
                } else {
                    break;
                }
            }
            if !stream.pending_h3_credits.is_empty() {
                any_remaining = true;
            }
        }
        state.has_pending_tx_credits = any_remaining;
    }

    fn handle_h3_event(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        event: H3Event,
    ) {
        match event {
            H3Event::RequestHeaders { stream_id, head } => {
                if !Self::admit_connection(state, handle)
                    || state.live_conns.get(&handle.0).is_some_and(|c| c.closed)
                {
                    return;
                }
                state.counters.inc_requests();
                let Some(service) = state.service.as_ref() else {
                    return;
                };
                let decision = service.classify(&head);
                match decision {
                    RouteDecision::EarlyResponse {
                        head: resp_head,
                        body,
                    } => {
                        self.send_h3_response_and_body(
                            state, handle, stream_id, &resp_head, body, true,
                        );
                        self.stop_h3_recv(state, handle, stream_id);
                        if resp_head.close_connection {
                            self.drain_h3_responses(state, handle);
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
                                Some(&head),
                            );
                            self.send_h3_error_reply(state, handle, stream_id, &reply);
                            self.stop_h3_recv(state, handle, stream_id);
                            return;
                        }
                        self.open_h3_stream(
                            state,
                            handle,
                            stream_id,
                            head,
                            method,
                            ordered,
                            max_body_bytes,
                            None,
                        );
                    }
                    RouteDecision::AttachSubgraph {
                        method,
                        ordered,
                        receiver,
                    } => {
                        self.open_h3_stream(
                            state,
                            handle,
                            stream_id,
                            head,
                            method,
                            ordered,
                            None,
                            Some(receiver),
                        );
                    }
                }
            }
            H3Event::Data { stream_id, data } => {
                let key = (handle.0, stream_id);
                let data_len = data.len();
                let over_limit = match state.streams.get_mut(&key) {
                    None => return,
                    Some(stream) => {
                        stream.body_bytes_seen = stream.body_bytes_seen.saturating_add(data_len);
                        stream
                            .max_body_bytes
                            .is_some_and(|limit| stream.body_bytes_seen > limit)
                    }
                };
                if over_limit {
                    let Some((already_sent, response_done, req_head)) =
                        state.streams.get(&key).map(|s| {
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
                        self.stop_h3_recv(state, handle, stream_id);
                    } else if already_sent {
                        self.reset_h3_stream(state, handle, stream_id, H3ErrorCode::ExcessiveLoad);
                    } else {
                        let reply = self.format_error_reply(
                            state,
                            413,
                            ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                            req_head.as_ref(),
                        );
                        self.send_h3_error_reply(state, handle, stream_id, &reply);
                        self.stop_h3_recv(state, handle, stream_id);
                    }
                    if let Some(mut s) = state.streams.remove(&key) {
                        state.token_to_stream.remove(&s.token);
                        s.close_tx_budget();
                        s.cancel_handle.cancel();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                    return;
                }

                let is_streaming = state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let Some(dispatch) = state.streams.get(&key).map(clone_h3_dispatch) else {
                        return;
                    };
                    self.emit_h3_frame(
                        state,
                        &dispatch,
                        ServerInbound::StreamData {
                            pieces: if data.is_empty() {
                                PieceChain::empty()
                            } else {
                                PieceChain::single(data)
                            },
                            end_stream: false,
                        },
                        false,
                        data_len as u32,
                    );
                } else {
                    if let Some(stream) = state.streams.get_mut(&key)
                        && !data.is_empty()
                    {
                        stream.buffered_body.push(data);
                    }
                    // Replenish QUIC recv credit for buffered unary bodies so bodies larger than
                    // initial_stream_recv_credit_bytes never stall before StreamFinished.
                    if data_len > 0 {
                        let now = state.now();
                        let mut extra_ev = Vec::new();
                        let mut extra_tx = Vec::new();
                        state.core.credit_stream_recv(
                            handle,
                            now,
                            stream_id,
                            data_len,
                            &mut extra_ev,
                            &mut extra_tx,
                        );
                        self.flush_transmits(state, &mut extra_tx);
                        self.process_endpoint_events(state, &mut extra_ev);
                    }
                }
            }
            H3Event::Trailers {
                stream_id,
                trailers,
            } => {
                let key = (handle.0, stream_id);
                let is_streaming = state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let Some(dispatch) = state.streams.get_mut(&key).map(|s| {
                        s.request_ended = true;
                        clone_h3_dispatch(s)
                    }) else {
                        return;
                    };
                    self.emit_h3_frame(
                        state,
                        &dispatch,
                        ServerInbound::StreamTrailers { trailers },
                        true,
                        0,
                    );
                    if state
                        .streams
                        .get(&key)
                        .is_some_and(|s| s.request_ended && s.response_done)
                        && let Some(mut s) = state.streams.remove(&key)
                    {
                        state.token_to_stream.remove(&s.token);
                        s.close_tx_budget();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                } else if let Some(stream) = state.streams.get_mut(&key) {
                    stream.buffered_trailers = Some(trailers);
                }
            }
            H3Event::StreamFinished { stream_id } => {
                let key = (handle.0, stream_id);
                let is_streaming = state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let already_ended = state.streams.get(&key).is_none_or(|s| s.request_ended);
                    if !already_ended
                        && let Some(dispatch) = state.streams.get_mut(&key).map(|s| {
                            s.request_ended = true;
                            clone_h3_dispatch(s)
                        })
                    {
                        self.emit_h3_frame(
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
                    if state
                        .streams
                        .get(&key)
                        .is_some_and(|s| s.request_ended && s.response_done)
                        && let Some(mut s) = state.streams.remove(&key)
                    {
                        state.token_to_stream.remove(&s.token);
                        s.close_tx_budget();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                } else if let Some(stream) = state.streams.get_mut(&key) {
                    stream.request_ended = true;
                    let head = stream.request_head.clone().expect("unary head saved");
                    let body = take(&mut stream.buffered_body);
                    let trailers = stream.buffered_trailers.take();
                    let dispatch = clone_h3_dispatch(stream);
                    self.emit_h3_frame(
                        state,
                        &dispatch,
                        ServerInbound::Request {
                            head,
                            body,
                            trailers,
                        },
                        true,
                        0,
                    );
                }
            }
            H3Event::StreamReset {
                stream_id, error, ..
            } => {
                let key = (handle.0, stream_id);
                if let Some(stream) = state.streams.remove(&key) {
                    state.token_to_stream.remove(&stream.token);
                    self.end_h3_stream(state, stream, StreamAbortReason::PeerReset(error));
                }
            }
            H3Event::SendStopped { stream_id, .. } => {
                let key = (handle.0, stream_id);
                if let Some(stream) = state.streams.get_mut(&key) {
                    stream.close_tx_budget();
                    stream.cancel_handle.cancel();
                }
            }
            H3Event::ConnectionClosed { .. } => {
                self.abort_connection_streams(state, handle, StreamAbortReason::PeerClosed);
            }
            H3Event::RemoteSettings(_)
            | H3Event::InterimResponse { .. }
            | H3Event::ResponseHeaders { .. }
            | H3Event::GoAway { .. } => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn open_h3_stream(
        &self,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        head: RequestHead,
        method: CommunicationMethod,
        ordered: bool,
        max_body_bytes: Option<usize>,
        subgraph_receiver: Option<Arc<dyn LatticeReceiver>>,
    ) {
        if method.is_server_streaming() || method.is_client_streaming() {
            state.counters.inc_streams();
        }
        let gen_id = state.next_stream_gen;
        let next_gen = gen_id.wrapping_add(1);
        state.next_stream_gen = if next_gen == 0 { 1 } else { next_gen };
        let token = StreamToken::new(handle.0 as u32, gen_id);
        let stream_id_hash = mix_with_zero_check(token.as_u64() ^ (stream_id << 8) ^ 0x4833);
        let ready_sink: Arc<dyn FrameSink> = Arc::clone(&self.ready_sink);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let draining = Arc::new(AtomicBool::new(false));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            Some(self.frame_control_tx.clone()),
            Some(Arc::clone(&self.wake)),
            Some(Arc::clone(&ready_sink)),
        );
        let drain_handle = DrainHandle::new(Arc::clone(&draining), Some(Arc::clone(&ready_sink)));
        let peer_eof_handle = PeerEofHandle::new(Some(Arc::clone(&ready_sink)));
        let tx_budget = if method.is_server_streaming() {
            state.config.max_stream_tx_bytes.map(|cap| {
                let budget = Arc::new(StreamTxBudget::new(cap, Some(Arc::clone(&ready_sink))));
                cancel_handle.attach_tx_budget(&budget);
                budget
            })
        } else {
            None
        };
        let threshold_raw = (state.config.h3.initial_stream_recv_credit_bytes / 2).max(1);
        let threshold =
            NonZeroU32::new(u32::try_from(threshold_raw).unwrap_or(u32::MAX)).expect("non-zero");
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

        let stream_state = open_stream_slot(state.service.as_ref(), &head);
        let stream = H3ActiveStream {
            token,
            handle,
            stream_id,
            method,
            ordered,
            stream_id_hash,
            max_body_bytes,
            body_bytes_seen: 0,
            request_head: Some(head.clone()),
            buffered_body: PieceChain::empty(),
            buffered_trailers: None,
            request_ended: false,
            response_head_sent: false,
            response_done: false,
            close_after_response: false,
            kill_switch,
            cancel_handle,
            drain_handle,
            peer_eof_handle,
            tx_budget,
            pending_h3_credits: VecDeque::new(),
            responder_state: ServerResponder::new_shared_state(),
            credit: Some(credit),
            subgraph_source,
            stream_state,
        };
        let dispatch = clone_h3_dispatch(&stream);
        let key = (handle.0, stream_id);
        state.token_to_stream.insert(token, key);
        state.streams.insert(key, stream);

        if method.is_client_streaming() {
            self.emit_h3_frame(
                state,
                &dispatch,
                ServerInbound::StreamOpen { head },
                false,
                0,
            );
        }
    }

    pub(super) fn on_stream_credit(self: &Arc<Self>, state: &mut QuicState<H>, token: StreamToken) {
        let Some(&key) = state.token_to_stream.get(&token) else {
            return;
        };
        let Some((handle, stream_id, bytes)) = state.streams.get(&key).and_then(|s| {
            s.credit
                .as_ref()
                .map(|c| (s.handle, s.stream_id, c.take_recycled_bytes() as usize))
        }) else {
            return;
        };
        if bytes == 0 {
            return;
        }
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        state
            .core
            .credit_stream_recv(handle, now, stream_id, bytes, &mut events, &mut transmits);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    pub(super) fn on_fail_from_frame(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        token: StreamToken,
        origin: ServerErrorOrigin,
    ) {
        let Some(&key) = state.token_to_stream.get(&token) else {
            return;
        };
        let Some((handle, stream_id, already_sent, response_done, request_ended, req_head)) =
            state.streams.get(&key).map(|s| {
                (
                    s.handle,
                    s.stream_id,
                    s.response_head_sent,
                    s.response_done,
                    s.request_ended,
                    s.request_head.clone(),
                )
            })
        else {
            return;
        };

        if response_done {
            if !request_ended {
                self.stop_h3_recv(state, handle, stream_id);
            }
        } else if already_sent {
            self.reset_h3_stream(state, handle, stream_id, H3ErrorCode::InternalError);
        } else {
            let reply = self.format_error_reply(state, 500, origin, req_head.as_ref());
            self.send_h3_error_reply(state, handle, stream_id, &reply);
            if !request_ended {
                self.stop_h3_recv(state, handle, stream_id);
            }
        }

        if let Some(mut s) = state.streams.remove(&key) {
            state.token_to_stream.remove(&s.token);
            s.close_tx_budget();
            if (!response_done && already_sent) || !s.request_ended {
                s.cancel_handle.cancel();
            }
            if let Some(src) = &s.subgraph_source {
                src.complete();
            }
        }
    }
}

impl<H: HttpService> QuicEndpointSource<H> {
    fn emit_h3_frame(
        &self,
        state: &mut QuicState<H>,
        dispatch: &H3StreamDispatch,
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
        .with_stream_slot(dispatch.stream_state.clone());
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
}
