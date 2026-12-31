//! Visits control, timeout, and outbound work under the endpoint key.

use super::endpoint::build_quinn_server_config;
use super::{QuicControl, QuicEndpointSource};
use crate::frame::{ControlEvent, HttpService};
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{LatticeReceiver, LatticeSource};
use euhedral_data_structures::queues::QueuedBatch;
use euhedral_data_structures::sync::Callback;
use std::mem::take;
use std::sync::Arc;
use std::sync::atomic::Ordering;

impl<H: HttpService> QuicEndpointSource<H> {
    pub(super) fn pump(self: &Arc<Self>) {
        let mut state = self.state.enter();
        if state.completed {
            return;
        }
        self.events_pending.swap(0, Ordering::AcqRel);

        // A visit takes the events queued when it starts and the timeouts due by then, so a stream of posts
        // cannot hold a timeout back. What is left waits for the next visit.
        let started = state.now();
        let mut control = QueuedBatch::of(&state.control_rx);
        let mut frame_control = QueuedBatch::of(&state.frame_control_rx);

        // 1. Drain non-refusable ControlInbox events first.
        while let Some(ev) = control.next(&mut state.control_rx) {
            match ev {
                QuicControl::Start => {
                    self.arm_udp_recv(&mut state, None);
                }
                QuicControl::ReloadTls(tls_cfg) => {
                    if let Ok(quinn_cfg) = build_quinn_server_config(&tls_cfg) {
                        state.core.set_server_config(Some(quinn_cfg));
                    } else {
                        state.counters.inc_tls_errors();
                    }
                }
                QuicControl::DrainOrStop(policy) => {
                    self.on_drain_or_stop(&mut state, policy);
                }
                QuicControl::EscalateNow => {
                    self.on_escalate_now(&mut state);
                }
                QuicControl::UdpRecvDone(done) => {
                    state.recv_op = None;
                    self.on_udp_recv_done(&mut state, done);
                }
                QuicControl::UdpSendDone { send_id, done } => {
                    self.on_udp_send_done(&mut state, send_id, done);
                }
            }
        }

        // 2. Drain non-refusable frame ControlEvents.
        while let Some(ev) = frame_control.next(&mut state.frame_control_rx) {
            match ev {
                ControlEvent::StreamCreditReplenished { token } => {
                    self.on_stream_credit(&mut state, token);
                }
                ControlEvent::FailFromFrame { token, origin } => {
                    self.on_fail_from_frame(&mut state, token, origin);
                }
                ControlEvent::StreamStateChanged { token } => {
                    if let Some(&key) = state.token_to_stream.get(&token)
                        && let Some(stream) = state.streams.get_mut(&key)
                        && stream.cancel_handle.is_canceled()
                    {
                        stream.close_tx_budget();
                        stream.stream_state = None;
                    }
                }
            }
        }

        // Timeouts run after the events queued before their deadline.
        self.fire_timeouts(&mut state, started);

        // 3. Drain bounded batch of OutboundCmd items.
        let batch_limit = state
            .config
            .outbound_drain_batch
            .saturating_mul(state.core.active_connections().max(1));
        for _ in 0..batch_limit {
            let Some(cmd) = state.outbound_rx.poll() else {
                break;
            };
            self.on_outbound_cmd(&mut state, cmd);
        }
        if !self.outbound_tx.is_empty() {
            self.events_pending.fetch_add(1, Ordering::Release);
        }

        // 4. Poll any remaining outbound QUIC transmits and sync the single shared endpoint timer.
        let now = state.now();
        let max_gso = if state.gso_disabled {
            1
        } else {
            usize::from(state.udp_caps.max_gso_segments).max(1)
        };
        let mut transmits = take(&mut state.transmits_scratch);
        transmits.clear();
        state.core.poll_transmits(now, max_gso, &mut transmits);
        self.flush_transmits(&mut state, &mut transmits);
        state.transmits_scratch = transmits;
        self.reconcile_tx_budgets(&mut state);

        self.sync_endpoint_timer(&mut state);
        self.timer_armed
            .store(state.timeouts.next_deadline().is_some(), Ordering::Release);

        // 5. Check Phase 4 shutdown barrier (ready frames drain via `pull()` / `request()`).
        self.maybe_finish_stop(&mut state);
    }
}

impl<H: HttpService> QuicEndpointSource<H> {
    /// Whether no event or outbound command is waiting for a pump.
    fn idle(&self) -> bool {
        self.events_pending.load(Ordering::Acquire) == 0
            && self.control_tx.is_empty()
            && self.frame_control_tx.is_empty()
            && self.outbound_tx.is_empty()
    }

    /// Whether a timeout is due. The caller holds the key, so no `pump` is inside the state.
    fn deadline_passed(&self) -> bool {
        let state = self.state.enter();
        state
            .timeouts
            .next_deadline()
            .is_some_and(|at| at <= state.now())
    }
}

impl<H: HttpService> LatticeSource for QuicEndpointSource<H> {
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
        if self.idle() && !self.timer_armed.load(Ordering::Acquire) {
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
        if self.idle() && !self.deadline_passed() {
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
