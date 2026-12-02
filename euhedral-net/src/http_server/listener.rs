//! Non-blocking TCP listener `LatticeSource` for [`EuhedralHttpServer`](super::EuhedralHttpServer).
//!
//! Accepts connections via `AsyncIo::accept_frame_with`, applies `TCP_NODELAY`, enforces
//! `max_connections`, and distributes sockets round-robin to pre-attached `ConnGroupSource<H>`
//! shards (zero `add_upstream` locks under `PerWorker` / `Fixed`) or spawns isolated
//! single-connection sources under `PerConnection`.

use std::io;
use std::net::{SocketAddr, TcpListener};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Weak};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{FrameSink, LatticeReceiver, LatticeSource, SourceCell};
use euhedral_graph::{Completions, TimerHandle};
use euhedral_io::{AsyncIo, Cancelled, IoFrame, OpId, OpOptions, OwnedSock, RawSock};

use crate::frame::HttpService;
use crate::station::{Drive, Station};
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;

use super::conn::{ConnGroupSource, ShardControl};
use super::{ConnectionSharding, HttpServerConfig, HttpServerCounters, StopBarrier, StopPolicy};

#[cfg(unix)]
#[inline]
fn raw_listener(listener: &TcpListener) -> RawSock {
    listener.as_raw_fd()
}

#[cfg(windows)]
#[inline]
fn raw_listener(listener: &TcpListener) -> RawSock {
    listener.as_raw_socket()
}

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

struct AcceptIoFrame<H: HttpService> {
    owner: Arc<TcpListenerSource<H>>,
    outcome: Option<io::Result<OwnedSock>>,
    delivered: bool,
}

impl<H: HttpService> AcceptIoFrame<H> {
    fn new(owner: &Arc<TcpListenerSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_4143_4350);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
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
        let result = self.outcome.take().unwrap_or_else(|| {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "accept abandoned",
            ))
        });
        self.owner.station.post(ListenerEvent::Accepted(result));
    }
}

impl<H: HttpService> IoFrame<io::Result<OwnedSock>> for AcceptIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: io::Result<OwnedSock>) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for AcceptIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for AcceptIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

/// Timer frame for transient accept-error backoff; dropping on cancel does NOT post `Retry`.
struct BackoffTimerFrame<H: HttpService> {
    owner: Weak<TcpListenerSource<H>>,
}

impl<H: HttpService> BackoffTimerFrame<H> {
    fn into_box(owner: &Arc<TcpListenerSource<H>>) -> FrameBox {
        let mut header = FrameHeader::new(0x4854_5450_4241_434B);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        FrameBox::new(
            header,
            Self {
                owner: Arc::downgrade(owner),
            },
        )
    }
}

impl<H: HttpService> Frame for BackoffTimerFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(owner) = self.owner.upgrade() {
            owner.station.post(ListenerEvent::BackoffElapsed);
        }
        Ok(())
    }
}

pub(crate) enum ListenerEvent {
    Start,
    Accepted(io::Result<OwnedSock>),
    BackoffElapsed,
    #[cfg(feature = "tls")]
    ReloadTls(Arc<TlsServerConfig>),
    Stop(StopPolicy),
    EscalateNow,
}

struct ListenerState<H: HttpService> {
    listener: Option<TcpListener>,
    config: Arc<HttpServerConfig>,
    #[cfg(feature = "tls")]
    current_tls: Option<Arc<TlsServerConfig>>,
    service: Option<H>,
    lattice: Weak<ControlPlaneLattice>,
    io: Weak<AsyncIo>,
    timers: Option<Arc<Completions>>,
    notify_sink: Arc<dyn FrameSink>,
    counters: Arc<HttpServerCounters>,
    barrier: Arc<StopBarrier>,
    shards: Vec<Arc<ConnGroupSource<H>>>,
    per_conn_shards: Vec<Weak<ConnGroupSource<H>>>,
    next_shard: usize,
    next_per_conn_id: u32,
    accept_op: Option<OpId>,
    backoff_timer: Option<TimerHandle>,
    stop_policy: Option<StopPolicy>,
    escalated: bool,
    completed: bool,
}

pub(crate) struct TcpListenerSource<H: HttpService> {
    frame_seed: AtomicU64,
    state: SourceCell<ListenerState<H>>,
    station: Station<Self>,
}

impl<H: HttpService> TcpListenerSource<H> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn bind_and_start(
        bind_addr: SocketAddr,
        config: Arc<HttpServerConfig>,
        service: H,
        lattice: Weak<ControlPlaneLattice>,
        io: Weak<AsyncIo>,
        timers: Arc<Completions>,
        notify_sink: Arc<dyn FrameSink>,
        counters: Arc<HttpServerCounters>,
        barrier: Arc<StopBarrier>,
        shards: Vec<Arc<ConnGroupSource<H>>>,
    ) -> io::Result<(Arc<Self>, SocketAddr)> {
        let listener = TcpListener::bind(bind_addr)?;
        let local_addr = listener.local_addr()?;
        #[cfg(feature = "tls")]
        let current_tls = config.tls.clone();

        let source = Arc::new_cyclic(|me: &Weak<Self>| Self {
            frame_seed: AtomicU64::new(1),
            state: SourceCell::new(ListenerState {
                listener: Some(listener),
                config,
                #[cfg(feature = "tls")]
                current_tls,
                service: Some(service),
                lattice,
                io,
                timers: Some(timers),
                notify_sink,
                counters,
                barrier,
                shards,
                per_conn_shards: Vec::new(),
                next_shard: 0,
                next_per_conn_id: 1,
                accept_op: None,
                backoff_timer: None,
                stop_policy: None,
                escalated: false,
                completed: false,
            }),
            station: Station::new(me.clone()),
        });

        Ok((source, local_addr))
    }

    pub(crate) fn kick_start(&self) {
        self.station.post(ListenerEvent::Start);
    }

    #[cfg(feature = "tls")]
    pub(crate) fn reload_tls(&self, config: Arc<TlsServerConfig>) {
        self.station.post(ListenerEvent::ReloadTls(config));
    }

    pub(crate) fn stop_with(&self, policy: StopPolicy) {
        self.station.post(ListenerEvent::Stop(policy));
    }

    pub(crate) fn escalate_now(&self) {
        self.station.post(ListenerEvent::EscalateNow);
    }

    fn arm_accept(self: &Arc<Self>, state: &mut ListenerState<H>) {
        if state.stop_policy.is_some() || state.accept_op.is_some() || state.backoff_timer.is_some()
        {
            return;
        }
        let Some(listener) = state.listener.as_ref() else {
            return;
        };
        let Some(io) = state.io.upgrade() else {
            self.finish_stop(state);
            return;
        };

        let frame = AcceptIoFrame::new(self);
        match io.accept_frame_with(raw_listener(listener), OpOptions { limit: None }, frame) {
            Ok(op_id) => {
                state.accept_op = Some(op_id);
            }
            Err(mut refused) => {
                refused.then.disarm();
                self.schedule_backoff(state);
            }
        }
    }

    fn schedule_backoff(self: &Arc<Self>, state: &mut ListenerState<H>) {
        if state.stop_policy.is_some() {
            return;
        }
        if let Some(timers) = state.timers.as_ref() {
            let when = timers.now() + state.config.accept_backoff;
            state.backoff_timer = Some(timers.at(when, BackoffTimerFrame::into_box(self)));
        }
    }

    fn on_accepted(self: &Arc<Self>, state: &mut ListenerState<H>, result: io::Result<OwnedSock>) {
        state.accept_op = None;
        if state.stop_policy.is_some() {
            if let Ok(sock) = result
                && let Some(io) = state.io.upgrade()
            {
                io.forget_socket(raw_sock(&sock));
            }
            self.finish_stop(state);
            return;
        }

        match result {
            Ok(sock) => {
                if !state
                    .counters
                    .try_reserve_tcp_connection(state.config.max_connections)
                {
                    state.counters.inc_rejected_at_cap();
                    if let Some(io) = state.io.upgrade() {
                        io.forget_socket(raw_sock(&sock));
                    }
                    drop(sock);
                } else {
                    state.counters.inc_accepted();
                    if state.config.tcp_nodelay
                        && let Some(io) = state.io.upgrade()
                    {
                        let _ = io.set_tcp_nodelay(raw_sock(&sock), true);
                    }
                    self.dispatch_socket(state, sock);
                }
                self.arm_accept(state);
            }
            Err(err) if Cancelled::is(&err) => {
                self.finish_stop(state);
            }
            Err(_) => {
                self.schedule_backoff(state);
            }
        }
    }

    fn dispatch_socket(&self, state: &mut ListenerState<H>, sock: OwnedSock) {
        match state.config.sharding {
            ConnectionSharding::PerWorker | ConnectionSharding::Fixed(_) => {
                if state.shards.is_empty() {
                    if let Some(io) = state.io.upgrade() {
                        io.forget_socket(raw_sock(&sock));
                    }
                    state.counters.release_tcp_connection();
                    return;
                }
                let idx = state.next_shard % state.shards.len();
                state.next_shard = state.next_shard.wrapping_add(1);
                state.shards[idx].post_control(ShardControl::AcceptSocket(sock));
            }
            ConnectionSharding::PerConnection => {
                // Prune dead weak handles first.
                state.per_conn_shards.retain(|w| w.strong_count() > 0);
                let (Some(lattice), Some(timers), Some(service)) = (
                    state.lattice.upgrade(),
                    state.timers.as_ref().cloned(),
                    state.service.clone(),
                ) else {
                    if let Some(io) = state.io.upgrade() {
                        io.forget_socket(raw_sock(&sock));
                    }
                    state.counters.release_tcp_connection();
                    return;
                };

                let shard_id = state.next_per_conn_id;
                state.next_per_conn_id = state.next_per_conn_id.wrapping_add(1);
                state.barrier.add_component();

                let shard = ConnGroupSource::new(
                    shard_id,
                    true,
                    Arc::clone(&state.config),
                    service,
                    state.io.clone(),
                    timers,
                    Arc::clone(&state.notify_sink),
                    Arc::clone(&state.counters),
                    Arc::clone(&state.barrier),
                );
                #[cfg(feature = "tls")]
                if let Some(tls_cfg) = &state.current_tls {
                    shard.post_control(ShardControl::ReloadTls(Arc::clone(tls_cfg)));
                }
                if lattice.add_upstream(shard.clone()).is_err() {
                    if let Some(io) = state.io.upgrade() {
                        io.forget_socket(raw_sock(&sock));
                    }
                    state.counters.release_tcp_connection();
                    state.barrier.component_done();
                    return;
                }
                shard.post_control(ShardControl::AcceptSocket(sock));
                state.per_conn_shards.push(Arc::downgrade(&shard));
            }
        }
    }

    fn finish_stop(&self, state: &mut ListenerState<H>) {
        if state.completed || state.accept_op.is_some() {
            return;
        }
        state.completed = true;
        if let Some(timer) = state.backoff_timer.take() {
            timer.cancel();
        }
        if let Some(listener) = state.listener.take() {
            if let Some(io) = state.io.upgrade() {
                io.forget_socket(raw_listener(&listener));
            }
            drop(listener);
        }

        let policy = state.stop_policy.unwrap_or_else(StopPolicy::immediate);
        for shard in &state.shards {
            shard.post_control(ShardControl::DrainOrStop(policy));
            if state.escalated {
                shard.post_control(ShardControl::EscalateNow);
            }
        }
        for weak_shard in state.per_conn_shards.drain(..) {
            if let Some(shard) = weak_shard.upgrade() {
                shard.post_control(ShardControl::DrainOrStop(policy));
                if state.escalated {
                    shard.post_control(ShardControl::EscalateNow);
                }
            }
        }

        state.shards.clear();
        state.service = None;
        state.timers = None;
        state.io = Weak::new();
        state.lattice = Weak::new();
        self.station.complete();
        state.barrier.component_done();
    }
}

impl<H: HttpService> Drive for TcpListenerSource<H> {
    type Event = ListenerEvent;

    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: Self::Event) {
        let mut state = self.state.enter();
        match event {
            ListenerEvent::Start => self.arm_accept(&mut state),
            ListenerEvent::Accepted(result) => self.on_accepted(&mut state, result),
            ListenerEvent::BackoffElapsed => {
                state.backoff_timer = None;
                self.arm_accept(&mut state);
            }
            #[cfg(feature = "tls")]
            ListenerEvent::ReloadTls(tls_cfg) => {
                state.current_tls = Some(Arc::clone(&tls_cfg));
                state.per_conn_shards.retain(|w| w.strong_count() > 0);
                for weak_shard in &state.per_conn_shards {
                    if let Some(shard) = weak_shard.upgrade() {
                        shard.post_control(ShardControl::ReloadTls(Arc::clone(&tls_cfg)));
                    }
                }
            }
            ListenerEvent::Stop(policy) => {
                if state.stop_policy.is_none() {
                    state.stop_policy = Some(policy);
                }
                if let Some(timer) = state.backoff_timer.take() {
                    timer.cancel();
                }
                if let Some(op_id) = state.accept_op {
                    if let Some(io) = state.io.upgrade() {
                        io.cancel(op_id);
                    }
                } else {
                    self.finish_stop(&mut state);
                }
            }
            ListenerEvent::EscalateNow => {
                state.escalated = true;
                for weak_shard in &state.per_conn_shards {
                    if let Some(shard) = weak_shard.upgrade() {
                        shard.post_control(ShardControl::EscalateNow);
                    }
                }
            }
        }
    }
}

impl<H: HttpService> LatticeSource for TcpListenerSource<H> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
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
        self.station.request(demand);
    }

    fn complete(&self) {
        self.station.complete();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }
}
