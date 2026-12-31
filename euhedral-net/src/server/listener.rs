//! Non-blocking TCP listener `LatticeSource` for [`EuhedralHttpServer`](super::EuhedralHttpServer).
//!
//! Accepts connections via `AsyncIo::accept_frame_with`, applies `TCP_NODELAY`, enforces
//! `max_connections`, and spawns + attaches one per-connection [`TcpConnSource`] directly to
//! `ControlPlaneLattice`.

use euhedral_data_structures::sync::Callback;
use std::io;
use std::mem::take;
use std::net::{SocketAddr, TcpListener, TcpStream};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, SourceCell};
use euhedral_graph::clock::Clock;
use euhedral_io::{AsyncIo, Cancelled, IoFrame, OpId, OpOptions, OwnedSock, RawSock};

use crate::frame::HttpService;
use crate::station::{Drive, Station};
use crate::timeouts::Timeouts;
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;

use super::conn::{ConnControl, TcpConnSource};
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
    driver: Weak<super::ServerDriver>,
    io: Weak<AsyncIo>,
    clock: Clock,
    counters: Arc<HttpServerCounters>,
    barrier: Arc<StopBarrier>,
    conns: Vec<Weak<TcpConnSource<H>>>,
    next_conn_id: u32,
    accept_op: Option<OpId>,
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
        driver: Weak<super::ServerDriver>,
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
        config: Arc<HttpServerConfig>,
        service: H,
        lattice: Weak<ControlPlaneLattice>,
        driver: Weak<super::ServerDriver>,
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
        let listener = listener.take();
        #[cfg(feature = "tls")]
        let current_tls = config.tls.clone();

        let source = Arc::new_cyclic(|me: &Weak<Self>| Self {
            frame_seed: AtomicU64::new(1),
            final_conns,
            escalated_flag,
            state: SourceCell::new(ListenerState {
                listener,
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
                backoff: None,
                stop_policy: None,
                escalated: false,
                completed: false,
            }),
            station: Station::with_timeouts(me.clone(), clock, timeouts),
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
        if state.stop_policy.is_some() || state.accept_op.is_some() || state.backoff.is_some() {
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

    pub(super) fn stop_manual_connections(&self) {
        let state = self.state.enter();
        for conn in state.conns.iter().filter_map(Weak::upgrade) {
            conn.post_control(ConnControl::DrainOrStop(StopPolicy::immediate()));
            conn.post_control(ConnControl::EscalateNow);
        }
    }

    pub(super) fn adopt_tcp(&self, stream: TcpStream) -> Result<(), (io::Error, TcpStream)> {
        let Some(mut state) = self.state.try_enter() else {
            return Err((io::Error::from(io::ErrorKind::WouldBlock), stream));
        };
        if state.barrier.stop_started() || state.completed {
            return Err((io::Error::from(io::ErrorKind::NotConnected), stream));
        }
        if !state
            .counters
            .try_reserve_tcp_connection(state.config.max_connections)
        {
            state.counters.inc_rejected_at_cap();
            return Err((io::Error::from(io::ErrorKind::WouldBlock), stream));
        }
        let result = self.prepare_connection(&mut state).and_then(|conn| {
            stream.set_nonblocking(true)?;
            Ok(conn)
        });
        let conn = match result {
            Ok(conn) => conn,
            Err(error) => {
                state.counters.release_tcp_connection();
                return Err((error, stream));
            }
        };
        self.dispatch_connection(&mut state, conn, stream.into())
            .map_err(|(error, owned)| (error, TcpStream::from(owned)))
    }

    fn dispatch_socket(
        &self,
        state: &mut ListenerState<H>,
        sock: OwnedSock,
    ) -> Result<(), (io::Error, OwnedSock)> {
        let conn = match self.prepare_connection(state) {
            Ok(conn) => conn,
            Err(error) => {
                state.counters.release_tcp_connection();
                return Err((error, sock));
            }
        };
        self.dispatch_connection(state, conn, sock)
    }

    fn prepare_connection(
        &self,
        state: &mut ListenerState<H>,
    ) -> io::Result<Arc<TcpConnSource<H>>> {
        state.conns.retain(|w| w.strong_count() > 0);
        let service = state.service.clone().ok_or(io::ErrorKind::NotConnected)?;
        TcpConnSource::new(
            state.next_conn_id,
            Arc::clone(&state.config),
            #[cfg(feature = "tls")]
            state.current_tls.clone(),
            service,
            state.io.clone(),
            state.clock.clone(),
            Arc::clone(&state.counters),
            Arc::clone(&state.barrier),
        )
        .map_err(io::Error::other)
    }

    fn dispatch_connection(
        &self,
        state: &mut ListenerState<H>,
        conn: Arc<TcpConnSource<H>>,
        sock: OwnedSock,
    ) -> Result<(), (io::Error, OwnedSock)> {
        state.next_conn_id = state.next_conn_id.wrapping_add(1);
        state.barrier.add_intake();
        state.barrier.add_component();
        let attached = if let Some(driver) = state.driver.upgrade() {
            driver.add(conn.clone());
            true
        } else {
            state
                .lattice
                .upgrade()
                .is_some_and(|lattice| lattice.add_upstream(conn.clone()).is_ok())
        };
        if !attached {
            state.counters.release_tcp_connection();
            return Self::refuse_connection(&conn, sock);
        }

        if state.config.tcp_nodelay
            && let Some(io) = state.io.upgrade()
        {
            let _ = io.set_tcp_nodelay(raw_sock(&sock), true);
        }
        state.counters.inc_accepted();
        conn.post_control(ConnControl::AcceptSocket(sock));
        state.conns.push(Arc::downgrade(&conn));
        Ok(())
    }

    fn refuse_connection(
        conn: &TcpConnSource<H>,
        sock: OwnedSock,
    ) -> Result<(), (io::Error, OwnedSock)> {
        // The lattice may have already completed the refused source.
        conn.complete();
        Err((io::Error::from(io::ErrorKind::NotConnected), sock))
    }

    fn finish_stop(&self, state: &mut ListenerState<H>) {
        if state.completed || state.accept_op.is_some() {
            return;
        }
        state.completed = true;
        state.backoff = None;
        if let Some(listener) = state.listener.take() {
            if let Some(sockets) = state.barrier.handoff() {
                #[cfg(unix)]
                if let Some(io) = state.io.upgrade() {
                    io.forget_socket(raw_listener(&listener));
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
#[path = "../../tests/unit/server_listener.rs"]
mod tests;
