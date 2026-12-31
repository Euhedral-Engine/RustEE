//! Arms endpoint timeouts and dispatches expired timers.

use super::{QuicEndpointSource, QuicState, QuicTimer};
use crate::frame::HttpService;
use std::mem::take;
use std::sync::Arc;
use std::time::Instant;

impl<H: HttpService> QuicEndpointSource<H> {
    pub(super) fn sync_endpoint_timer(&self, state: &mut QuicState<H>) {
        if state.closing_udp {
            Self::cancel_endpoint_timer(state);
            return;
        }
        match (state.core.next_timeout(), state.quic_timer) {
            (None, _) => Self::cancel_endpoint_timer(state),
            (Some(deadline), Some((armed, _))) if deadline >= armed => {}
            (Some(deadline), _) => {
                Self::cancel_endpoint_timer(state);
                let timer = state.timeouts.arm_reserved(deadline, QuicTimer::Endpoint);
                debug_assert!(timer.is_ok(), "endpoint clock owns one reserved slot");
                state.quic_timer = timer.ok().map(|timer| (deadline, timer));
            }
        }
    }

    pub(super) fn cancel_endpoint_timer(state: &mut QuicState<H>) {
        if let Some((_, timer)) = state.quic_timer.take() {
            state.timeouts.cancel(timer);
        }
    }

    /// Runs the timeouts whose deadline has passed and whose generation the endpoint still holds.
    pub(super) fn fire_timeouts(self: &Arc<Self>, state: &mut QuicState<H>, now: Instant) {
        while let Some(timer) = state.timeouts.pop_due(now) {
            match timer {
                QuicTimer::Endpoint(generation)
                    if state
                        .quic_timer
                        .is_some_and(|(_, live)| live.generation == generation) =>
                {
                    state.quic_timer = None;
                    let mut events = take(&mut state.events_scratch);
                    let mut transmits = take(&mut state.transmits_scratch);
                    events.clear();
                    transmits.clear();
                    state
                        .core
                        .handle_timeouts(state.now(), &mut events, &mut transmits);
                    self.flush_transmits(state, &mut transmits);
                    self.process_endpoint_events(state, &mut events);
                    state.events_scratch = events;
                    state.transmits_scratch = transmits;
                }
                QuicTimer::GoAwayGrace(generation) if state.goaway_grace == Some(generation) => {
                    state.goaway_grace = None;
                    self.on_goaway_grace_expired(state);
                }
                QuicTimer::DrainLimit(generation) if state.drain_limit == Some(generation) => {
                    state.drain_limit = None;
                    self.on_escalate_now(state);
                }
                QuicTimer::Endpoint(_) | QuicTimer::GoAwayGrace(_) | QuicTimer::DrainLimit(_) => {}
            }
        }
    }
}
