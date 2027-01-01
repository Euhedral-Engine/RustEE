//! Drains connections, reaps UDP operations, and acknowledges shutdown.

use super::super::StopPolicy;
use super::udp::raw_sock;
use super::{QuicEndpointSource, QuicState, QuicTimer};
use crate::error::StreamAbortReason;
use crate::frame::HttpService;
use crate::proto::h3::frame::H3ErrorCode;
use bytes::Bytes;
use euhedral_core::generics::LatticeSource;
use quinn_proto::ConnectionHandle;
use std::sync::{Arc, Weak};
use std::time::Duration;

impl<H: HttpService> QuicEndpointSource<H> {
    pub(super) fn on_drain_or_stop(self: &Arc<Self>, state: &mut QuicState<H>, policy: StopPolicy) {
        if state.stop_policy.is_some() {
            if policy.drain_limit == Some(Duration::ZERO) {
                self.on_escalate_now(state);
            }
            return;
        }
        state.stop_policy = Some(policy);

        // Phase 1 & 2: Refuse new QUIC handshakes + send Phase 1 H3 GOAWAY on all connections.
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        state
            .core
            .start_graceful_shutdown(now, &mut events, &mut transmits);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);

        if policy.signal_active_streams {
            for stream in state.streams.values() {
                stream.drain_handle.trigger_drain();
            }
        }

        if policy.goaway_rtt_grace.is_zero() {
            self.on_goaway_grace_expired(state);
        } else if state.core.active_connections() > 0 {
            state.goaway_grace = now
                .checked_add(policy.goaway_rtt_grace)
                .and_then(|at| state.timeouts.arm_reserved(at, QuicTimer::GoAwayGrace).ok())
                .map(|timer| timer.generation);
            if state.goaway_grace.is_none() {
                self.on_goaway_grace_expired(state);
            }
        } else {
            state.goaway_phase2_sent = true;
            self.notify_intake_done();
        }

        if let Some(limit) = policy.drain_limit {
            if limit.is_zero() {
                self.on_escalate_now(state);
            } else if state.core.active_connections() > 0 {
                state.drain_limit = now
                    .checked_add(limit)
                    .and_then(|at| state.timeouts.arm_reserved(at, QuicTimer::DrainLimit).ok())
                    .map(|timer| timer.generation);
                if state.drain_limit.is_none() {
                    self.on_escalate_now(state);
                }
            }
        }
    }

    pub(super) fn on_goaway_grace_expired(self: &Arc<Self>, state: &mut QuicState<H>) {
        state.goaway_phase2_sent = true;
        let now = state.now();
        let handles = state.core.active_handles();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        for handle in handles {
            let _ = state
                .core
                .finalize_graceful_shutdown(handle, now, &mut events, &mut transmits);
        }
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
        self.notify_intake_done();
    }

    pub(super) fn on_escalate_now(self: &Arc<Self>, state: &mut QuicState<H>) {
        if state.escalated {
            return;
        }
        state.escalated = true;
        state.drain_limit = None;
        state.goaway_grace = None;
        state.core.stop_accepting();
        for stream in state.streams.values_mut() {
            stream.close_tx_budget();
            stream.cancel_handle.cancel();
            if let Some(src) = &stream.subgraph_source {
                src.complete();
            }
        }
        state.streams.clear();
        state.token_to_stream.clear();
        state.has_pending_tx_credits = false;

        let now = state.now();
        let handles = state.core.active_handles();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        for handle in handles {
            state.core.close_connection(
                handle,
                now,
                H3ErrorCode::NoError,
                Bytes::from_static(b"shutdown"),
                &mut events,
                &mut transmits,
            );
        }
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);

        self.begin_udp_close(state, true);
        self.notify_intake_done();
    }

    /// End application streams while QUIC retains completed responses until acknowledged.
    pub(super) fn drain_h3_responses(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
    ) {
        let Some(conn) = state.live_conns.get_mut(&handle.0) else {
            return;
        };
        if conn.closed {
            return;
        }
        conn.closed = true;
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        state
            .core
            .close_after_responses(handle, now, &mut events, &mut transmits);
        self.abort_connection_streams(state, handle, StreamAbortReason::LocalCancel);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    /// Aborts the QUIC connection immediately.
    pub(super) fn abort_h3_connection(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        state.core.close_connection(
            handle,
            now,
            H3ErrorCode::NoError,
            Bytes::from_static(b"closed-by-service"),
            &mut events,
            &mut transmits,
        );
        self.abort_connection_streams(state, handle, StreamAbortReason::LocalCancel);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    fn begin_udp_close(&self, state: &mut QuicState<H>, cancel_sends: bool) {
        if !state.closing_udp {
            state.closing_udp = true;
            Self::cancel_endpoint_timer(state);
            if let Some(io) = state.io.upgrade()
                && let Some(op_id) = state.recv_op
            {
                io.cancel(op_id);
            }
        }
        if cancel_sends && let Some(io) = state.io.upgrade() {
            for pending in state.pending_sends.values() {
                io.cancel(pending.op_id);
            }
        }
    }

    pub(super) fn maybe_finish_stop(self: &Arc<Self>, state: &mut QuicState<H>) {
        if state.completed || state.stop_policy.is_none() {
            return;
        }
        if state.core.active_connections() == 0 {
            state.goaway_grace = None;
            state.goaway_phase2_sent = true;
            self.notify_intake_done();
        }
        // Once Phase 2 GOAWAY has been sent and all active HTTP/3 streams have completed,
        // gracefully close any idle QUIC connections with H3_NO_ERROR so shutdown does not wait
        // for the 30s QUIC idle timeout.
        if state.goaway_phase2_sent
            && state.streams.is_empty()
            && state.core.active_connections() > 0
            && !state.closing_udp
            && !state.core.draining_responses()
            && state.pending_sends.is_empty()
        {
            let now = state.now();
            let handles = state.core.active_handles();
            let mut events = Vec::new();
            let mut transmits = Vec::new();
            for handle in handles {
                state.core.close_connection(
                    handle,
                    now,
                    H3ErrorCode::NoError,
                    Bytes::from_static(b"graceful-shutdown"),
                    &mut events,
                    &mut transmits,
                );
            }
            self.flush_transmits(state, &mut transmits);
            self.process_endpoint_events(state, &mut events);
            self.begin_udp_close(state, false);
        }

        // Once stopping and either escalated or all QUIC connections/streams have drained, stop UDP.
        if (state.escalated || (state.streams.is_empty() && state.core.active_connections() == 0))
            && !state.closing_udp
            && state.pending_sends.is_empty()
        {
            self.begin_udp_close(state, false);
        }

        if !state.closing_udp || state.in_flight_ops() > 0 {
            return;
        }

        state.completed = true;
        for _ in std::mem::take(&mut state.live_conns) {
            state.counters.dec_quic_connection();
        }
        self.notify_intake_done();
        if let Some(sock) = state.udp_sock.take() {
            if let Some(sockets) = self.barrier.handoff() {
                #[cfg(unix)]
                if let Some(io) = state.io.upgrade() {
                    io.forget_socket(raw_sock(&sock));
                }
                sockets.save_udp((sock.into(), state.udp_caps));
            } else if let Some(io) = state.io.upgrade() {
                io.forget_socket(raw_sock(&sock));
            }
        }
        state.service = None;
        state.io = Weak::new();
        if self.ready.finish(&self.downstream) {
            self.notify_barrier_done();
        }
    }
}
