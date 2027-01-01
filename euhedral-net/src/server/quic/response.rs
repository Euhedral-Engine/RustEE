//! Applies outbound response commands and formats stream failures.

use super::{QuicEndpointSource, QuicState};
use crate::error::{ErrorReply, ErrorReplyContext, ServerErrorOrigin, invoke_error_formatter};
use crate::frame::{HttpService, OutboundCmd};
use crate::message::{RequestHead, ResponseHead, Version};
use crate::piece::PieceChain;
use crate::proto::h3::frame::H3ErrorCode;
use euhedral_core::generics::LatticeSource;
use quinn_proto::ConnectionHandle;
use std::sync::Arc;

impl<H: HttpService> QuicEndpointSource<H> {
    pub(super) fn on_outbound_cmd(self: &Arc<Self>, state: &mut QuicState<H>, cmd: OutboundCmd) {
        let token = match &cmd {
            OutboundCmd::Respond { token, .. }
            | OutboundCmd::OpenStream { token, .. }
            | OutboundCmd::SendPieces { token, .. }
            | OutboundCmd::SendTrailers { token, .. }
            | OutboundCmd::Complete { token }
            | OutboundCmd::Reset { token, .. }
            | OutboundCmd::CloseConnection { token }
            | OutboundCmd::AbortConnection { token }
            | OutboundCmd::SendError { token, .. } => *token,
        };
        if matches!(
            cmd,
            OutboundCmd::CloseConnection { .. } | OutboundCmd::AbortConnection { .. }
        ) {
            // Keyed on the connection, so it works after the stream has ended.
            let handle = ConnectionHandle(token.conn_slot() as usize);
            let Some(conn) = state.live_conns.get_mut(&handle.0) else {
                return;
            };
            // A token minted before this connection was accepted belongs to an earlier one.
            if token.stream_gen_id().wrapping_sub(conn.first_gen) > u32::MAX / 2 {
                return;
            }
            if matches!(cmd, OutboundCmd::AbortConnection { .. }) {
                conn.closed = true;
                self.abort_h3_connection(state, handle);
                return;
            }
            if conn.closed {
                return;
            }
            if let Some(&key) = state.token_to_stream.get(&token)
                && state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.response_head_sent && !s.response_done)
            {
                self.finish_h3_body(state, handle, key.1);
            }
            self.drain_h3_responses(state, handle);
            return;
        }
        let Some(&key) = state.token_to_stream.get(&token) else {
            return;
        };
        let Some((handle, stream_id)) = state.streams.get(&key).map(|s| (s.handle, s.stream_id))
        else {
            return;
        };

        let mut finished = false;
        let mut force_remove = false;
        let mut cancel_stream = false;
        match cmd {
            OutboundCmd::Respond {
                head,
                body,
                end_stream,
                ..
            } => {
                if let Some(s) = state.streams.get_mut(&key) {
                    s.response_head_sent = true;
                    s.response_done = end_stream;
                    s.close_after_response = end_stream && head.close_connection;
                }
                self.send_h3_response_and_body(state, handle, stream_id, &head, body, end_stream);
                finished = end_stream;
            }
            OutboundCmd::OpenStream { head, .. } => {
                if let Some(s) = state.streams.get_mut(&key) {
                    s.response_head_sent = true;
                    s.close_after_response = head.close_connection;
                }
                self.send_h3_response_and_body(
                    state,
                    handle,
                    stream_id,
                    &head,
                    PieceChain::empty(),
                    false,
                );
            }
            OutboundCmd::SendPieces { pieces, .. } => {
                let n = pieces.len_bytes();
                let now = state.now();
                let mut events = Vec::new();
                let mut transmits = Vec::new();
                let sent = state
                    .core
                    .send_data(
                        handle,
                        now,
                        stream_id,
                        pieces,
                        false,
                        &mut events,
                        &mut transmits,
                    )
                    .is_ok();
                if sent {
                    let end = state.core.stream_outbound_end(handle, stream_id);
                    let consumed = state.core.stream_outbound_consumed(handle, stream_id);
                    if let Some(stream) = state.streams.get_mut(&key)
                        && let Some(budget) = &stream.tx_budget
                        && n > 0
                    {
                        match (end, consumed) {
                            (Some(end), Some(consumed)) if consumed < end => {
                                stream.pending_h3_credits.push_back((end, n));
                                state.has_pending_tx_credits = true;
                            }
                            _ => {
                                budget.release(n);
                            }
                        }
                    }
                } else if let Some(stream) = state.streams.get(&key)
                    && let Some(budget) = &stream.tx_budget
                {
                    budget.release(n);
                }
                self.flush_transmits(state, &mut transmits);
                self.process_endpoint_events(state, &mut events);
            }
            OutboundCmd::SendTrailers { trailers, .. } => {
                let now = state.now();
                let mut events = Vec::new();
                let mut transmits = Vec::new();
                let _ = state.core.send_trailers(
                    handle,
                    now,
                    stream_id,
                    &trailers,
                    &mut events,
                    &mut transmits,
                );
                self.flush_transmits(state, &mut transmits);
                self.process_endpoint_events(state, &mut events);
                finished = true;
            }
            OutboundCmd::Complete { .. } => {
                self.finish_h3_body(state, handle, stream_id);
                finished = true;
            }
            OutboundCmd::Reset { error, .. } => {
                self.reset_h3_stream(
                    state,
                    handle,
                    stream_id,
                    H3ErrorCode::from_protocol_error(error),
                );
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
                if let Some(s) = state.streams.get_mut(&key) {
                    request_ended = s.request_ended;
                    s.response_head_sent = true;
                }
                let reply = ErrorReply {
                    status,
                    headers,
                    body,
                };
                self.send_h3_error_reply(state, handle, stream_id, &reply);
                if !request_ended {
                    self.stop_h3_recv(state, handle, stream_id);
                }
                finished = true;
                force_remove = true;
                cancel_stream = !request_ended;
            }
        }

        if finished
            && state
                .streams
                .get(&key)
                .is_some_and(|s| s.close_after_response)
        {
            self.drain_h3_responses(state, handle);
            return;
        }
        if finished {
            if let Some(s) = state.streams.get_mut(&key) {
                s.response_done = true;
                s.close_tx_budget();
            }
            let can_remove = force_remove
                || state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.request_ended || !s.method.is_client_streaming());
            if can_remove && let Some(s) = state.streams.remove(&key) {
                state.token_to_stream.remove(&s.token);
                if cancel_stream {
                    s.cancel_handle.cancel();
                }
                if let Some(src) = &s.subgraph_source {
                    src.complete();
                }
            }
        }
    }

    fn finish_h3_body(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let _ = state.core.send_data(
            handle,
            now,
            stream_id,
            PieceChain::empty(),
            true,
            &mut events,
            &mut transmits,
        );
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    pub(super) fn send_h3_response_and_body(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        head: &ResponseHead,
        body: PieceChain,
        end_stream: bool,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let has_body = !body.is_empty();
        if state
            .core
            .send_response(
                handle,
                now,
                stream_id,
                head,
                end_stream && !has_body,
                &mut events,
                &mut transmits,
            )
            .is_ok()
            && has_body
        {
            let _ = state.core.send_data(
                handle,
                now,
                stream_id,
                body,
                end_stream,
                &mut events,
                &mut transmits,
            );
        }
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    pub(super) fn send_h3_error_reply(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        reply: &ErrorReply,
    ) {
        let mut head = ResponseHead::new(reply.status).with_version(Version::Http3);
        head.headers = reply.headers.clone();
        self.send_h3_response_and_body(state, handle, stream_id, &head, reply.body.clone(), true);
    }

    pub(super) fn stop_h3_recv(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let _ = state.core.stop_recv(
            handle,
            now,
            stream_id,
            H3ErrorCode::NoError,
            &mut events,
            &mut transmits,
        );
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    pub(super) fn reset_h3_stream(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        code: H3ErrorCode,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let _ = state
            .core
            .reset_stream(handle, now, stream_id, code, &mut events, &mut transmits);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    pub(super) fn format_error_reply(
        &self,
        state: &QuicState<H>,
        status: u16,
        origin: ServerErrorOrigin,
        request_head: Option<&RequestHead>,
    ) -> ErrorReply {
        let ctx = ErrorReplyContext {
            status,
            origin,
            version: Version::Http3,
            request_head,
        };
        let formatted = invoke_error_formatter(state.config.error_formatter.as_ref(), &ctx);
        if formatted.fallback.is_some() {
            state.counters.inc_error_format_fallbacks();
        }
        formatted.reply
    }
}
