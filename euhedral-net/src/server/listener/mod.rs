//! Non-blocking TCP listener `LatticeSource` for [`EuhedralHttpServer`](super::EuhedralHttpServer).
//!
//! Accepts connections via `AsyncIo::accept_frame_with`, applies `TCP_NODELAY`, and enforces
//! `max_connections`. Registers each [`TcpConnSource`] with the server's driver or lattice.

use euhedral_data_structures::sync::Callback;
use std::io;
use std::net::{SocketAddr, TcpListener, TcpStream};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU64};
use std::sync::{Arc, OnceLock, Weak};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{LatticeReceiver, LatticeSource, SourceCell};
use euhedral_graph::clock::Clock;
use euhedral_io::{AsyncIo, Cancelled, OpId, OpOptions, OwnedSock, RawSock};

use crate::frame::HttpService;
use crate::station::{Drive, Station};
use crate::timeouts::Timeouts;
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;

mod accept_frame;
mod admission;
mod shutdown;
use accept_frame::AcceptIoFrame;

use super::conn::{ConnControl, TcpConnSource};
use super::manual::ServerDriver;
use super::tls_io::raw_sock;
use super::{HttpServerConfig, HttpServerCounters, StopBarrier, StopPolicy};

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

pub(crate) enum ListenerEvent {
    Start,
    Accepted(io::Result<OwnedSock>),
    BackoffElapsed(u64),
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
    driver: Weak<ServerDriver>,
    io: Weak<AsyncIo>,
    clock: Clock,
    counters: Arc<HttpServerCounters>,
    barrier: Arc<StopBarrier>,
    conns: Vec<Weak<TcpConnSource<H>>>,
    next_conn_id: u32,
    accept_op: Option<OpId>,
    pending_handoff: Option<TcpStream>,
    /// The generation of the armed back-off.
    backoff: Option<u64>,
    stop_policy: Option<StopPolicy>,
    escalated: bool,
    completed: bool,
}

pub(crate) struct TcpListenerSource<H: HttpService> {
    frame_seed: AtomicU64,
    final_conns: Arc<OnceLock<Vec<Weak<TcpConnSource<H>>>>>,
    escalated_flag: Arc<AtomicBool>,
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
        driver: Weak<ServerDriver>,
        io: Weak<AsyncIo>,
        clock: Clock,
        counters: Arc<HttpServerCounters>,
        barrier: Arc<StopBarrier>,
        final_conns: Arc<OnceLock<Vec<Weak<TcpConnSource<H>>>>>,
        escalated_flag: Arc<AtomicBool>,
    ) -> io::Result<(Arc<Self>, SocketAddr)> {
        let mut listener = Some(TcpListener::bind(bind_addr)?);
        Self::from_listener(
            &mut listener,
            &mut None,
            config,
            service,
            lattice,
            driver,
            io,
            clock,
            counters,
            barrier,
            final_conns,
            escalated_flag,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn from_listener(
        listener: &mut Option<TcpListener>,
        accepted_tcp: &mut Option<TcpStream>,
        config: Arc<HttpServerConfig>,
        service: H,
        lattice: Weak<ControlPlaneLattice>,
        driver: Weak<ServerDriver>,
        io: Weak<AsyncIo>,
        clock: Clock,
        counters: Arc<HttpServerCounters>,
        barrier: Arc<StopBarrier>,
        final_conns: Arc<OnceLock<Vec<Weak<TcpConnSource<H>>>>>,
        escalated_flag: Arc<AtomicBool>,
    ) -> io::Result<(Arc<Self>, SocketAddr)> {
        let local_addr = listener
            .as_ref()
            .ok_or(io::ErrorKind::InvalidInput)?
            .local_addr()?;
        let timeouts = Timeouts::with_capacity(1).map_err(io::Error::other)?;
        let bound_listener = listener.take();
        #[cfg(feature = "tls")]
        let current_tls = config.tls.clone();

        let source = Arc::new_cyclic(|me: &Weak<Self>| Self {
            frame_seed: AtomicU64::new(1),
            final_conns,
            escalated_flag,
            state: SourceCell::new(ListenerState {
                listener: bound_listener,
                config,
                #[cfg(feature = "tls")]
                current_tls,
                service: Some(service),
                lattice,
                driver,
                io,
                clock: clock.clone(),
                counters,
                barrier,
                conns: Vec::new(),
                next_conn_id: 1,
                accept_op: None,
                pending_handoff: None,
                backoff: None,
                stop_policy: None,
                escalated: false,
                completed: false,
            }),
            station: Station::with_timeouts(me.clone(), clock, timeouts),
        });

        // Restart admits the saved client before intake starts. On refusal the
        // caller keeps both sockets and can retry with the same driver.
        if let Some(client) = accepted_tcp.take()
            && let Err((error, client)) = source.adopt_tcp(client)
        {
            *accepted_tcp = Some(client);
            *listener = source.state.enter().listener.take();
            return Err(error);
        }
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
        if state.barrier.detaching()
            || state.stop_policy.is_some()
            || state.pending_handoff.is_some()
            || state.accept_op.is_some()
            || state.backoff.is_some()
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
        state.backoff = self
            .station
            .now()
            .checked_add(state.config.accept_backoff)
            .and_then(|at| {
                self.station
                    .arm_reserved(at, ListenerEvent::BackoffElapsed)
                    .ok()
            })
            .map(|timer| timer.generation);
        if state.backoff.is_none() {
            self.finish_stop(state);
        }
    }

    fn on_accepted(self: &Arc<Self>, state: &mut ListenerState<H>, result: io::Result<OwnedSock>) {
        state.accept_op = None;
        // Detach claims intake before it posts Stop. A completion already queued
        // at that point also belongs to the next owner. Wait for Stop's policy
        // before draining any previously admitted connections.
        if state.barrier.detaching() {
            if let Ok(sock) = result
                && let Some(sockets) = state.barrier.handoff()
            {
                sockets.save_accepted_tcp(sock.into());
            }
            if state.stop_policy.is_some() {
                self.finish_stop(state);
            }
            return;
        }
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
                if let Err(kind) = state
                    .counters
                    .try_reserve_tcp_connection(state.config.max_connections)
                {
                    if kind == io::ErrorKind::NotConnected {
                        // try_detach closed admission before publishing the handoff.
                        // Stop will tell us whether to transfer or close this client.
                        state.pending_handoff = Some(sock.into());
                        return;
                    }
                    state.counters.inc_rejected_at_cap();
                    if let Some(io) = state.io.upgrade() {
                        io.forget_socket(raw_sock(&sock));
                    }
                    drop(sock);
                } else {
                    if let Err((_, sock)) = self.dispatch_socket(state, sock)
                        && let Some(io) = state.io.upgrade()
                    {
                        io.forget_socket(raw_sock(&sock));
                    }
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
            ListenerEvent::BackoffElapsed(generation) => {
                if state.backoff == Some(generation) {
                    state.backoff = None;
                    self.arm_accept(&mut state);
                }
            }
            #[cfg(feature = "tls")]
            ListenerEvent::ReloadTls(tls_cfg) => {
                state.current_tls = Some(Arc::clone(&tls_cfg));
                state.conns.retain(|w| w.strong_count() > 0);
                for weak_conn in &state.conns {
                    if let Some(conn) = weak_conn.upgrade() {
                        conn.post_control(ConnControl::ReloadTls(Arc::clone(&tls_cfg)));
                    }
                }
            }
            ListenerEvent::Stop(policy) => {
                if state.stop_policy.is_none() {
                    state.stop_policy = Some(policy);
                }
                state.backoff = None;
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
                state.conns.retain(|w| w.strong_count() > 0);
                for weak_conn in &state.conns {
                    if let Some(conn) = weak_conn.upgrade() {
                        conn.post_control(ConnControl::EscalateNow);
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
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.station.pull(consumer, stop, demand)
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

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.station.on_complete(callback)
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/server/listener.rs"]
mod tests;
