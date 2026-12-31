//! Cancels accepts, closes listener intake, and stops active connections.

use std::mem::take;
use std::sync::Weak;
use std::sync::atomic::{Ordering, fence};

use crate::frame::HttpService;

use super::super::StopPolicy;
use super::super::conn::ConnControl;
use super::{ListenerState, TcpListenerSource, raw_listener};

impl<H: HttpService> TcpListenerSource<H> {
    pub(in crate::server) fn stop_manual_connections(&self) {
        let state = self.state.enter();
        for conn in state.conns.iter().filter_map(Weak::upgrade) {
            conn.post_control(ConnControl::DrainOrStop(StopPolicy::immediate()));
            conn.post_control(ConnControl::EscalateNow);
        }
    }

    pub(super) fn finish_stop(&self, state: &mut ListenerState<H>) {
        if state.completed || state.accept_op.is_some() {
            return;
        }
        state.completed = true;
        state.backoff = None;
        let pending_client = state.pending_handoff.take();
        if let Some(listener) = state.listener.take() {
            if let Some(sockets) = state.barrier.handoff() {
                #[cfg(unix)]
                if let Some(io) = state.io.upgrade() {
                    io.forget_socket(raw_listener(&listener));
                }
                if let Some(client) = pending_client {
                    sockets.save_accepted_tcp(client);
                }
                sockets.save_tcp(listener);
            } else if let Some(io) = state.io.upgrade() {
                io.forget_socket(raw_listener(&listener));
            }
        }

        let policy = state.stop_policy.unwrap_or_else(StopPolicy::immediate);
        state.conns.retain(|w| w.strong_count() > 0);
        let conns = take(&mut state.conns);
        for weak_conn in &conns {
            if let Some(conn) = weak_conn.upgrade() {
                conn.post_control(ConnControl::DrainOrStop(policy));
            }
        }
        let _ = self.final_conns.set(conns);
        // Symmetric Dekker pair with `ServerControlImpl::escalate_now` (`escalated_flag.store`,
        // `fence(SeqCst)`, `final_conns.get()`).
        fence(Ordering::SeqCst);
        if (state.escalated || self.escalated_flag.load(Ordering::SeqCst))
            && let Some(frozen) = self.final_conns.get()
        {
            for weak_conn in frozen {
                if let Some(conn) = weak_conn.upgrade() {
                    conn.post_control(ConnControl::EscalateNow);
                }
            }
        }

        state.service = None;
        state.io = Weak::new();
        state.lattice = Weak::new();
        self.station.complete();
        state.barrier.intake_done();
        state.barrier.component_done();
    }
}
