//! The HTTP/1.1 server: [`serve`] takes a listener, limits and a [`Handler`] and answers every request it
//! accepts exactly once.
//!
//! The server owns no thread and no timer, and nothing in it waits. Sockets go through `AsyncIo` (whose
//! operations carry the time limits and can be cancelled); the handler's frames run as frames offered to a
//! `QueueIngestSink`. The listener and every connection are each a source of the lattice with an inbox (see
//! [`station`](crate::station)): the listener is attached by [`serve`], a connection when it is accepted, and a
//! connection is detached when it ends. The listener's own state (the pending accept, the registry of
//! connections, the stop) is plain state that only the listener's key frame touches, and a connection's state is
//! the same for its key frame, so different connections are served at once and nothing waits on a cell.
//!
//! A failed accept is tried again after `accept_backoff`, through a timer of the lattice's own
//! (`euhedral_graph::Completions`), so the server keeps no timer and no thread of its own.
//!
//! # Allocation
//!
//! Per connection: its `Conn` (an `Arc`), the parser (a buffer for one head within `max_header_bytes`, and a body
//! within `max_body_bytes`), one receive buffer of `read_chunk` bytes, a slot of the registry and the socket. Per
//! request: the `Request` the parser builds, one `Responder` with its cancel flag, the bytes of the reply, the
//! handler's own frame, and, for each operation of the connection (a `recv`, a `send`), the frame that does nothing
//! which its continuation returns, plus the buffers and boxes `AsyncIo` keeps for each operation.

use std::fmt;
use std::io;
use std::mem::take;
use std::net::{TcpListener, TcpStream};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, SourceCell};
use euhedral_core::ingest::QueueIngestSink;
use euhedral_data_structures::atomics::CachePadded;
use euhedral_graph::Completions;
use euhedral_io::{AsyncIo, Cancelled, OpId, OpOptions, OwnedSock, RawSock};

use crate::connection::{Conn, Event, Responder};
use crate::message::Request;
use crate::parse::Limits;
use crate::station::{Drive, Post, Station};

/// The limits and sizes of a server. Every field is a setting: none is tied to a machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerConfig {
    /// The most connections open at once. At the cap no accept is pending and the kernel's backlog holds the
    /// rest; an accept is armed again when a connection ends. Zero accepts nothing.
    pub max_connections: usize,
    /// The most bytes of a request's header lines (more is 431).
    pub max_header_bytes: usize,
    /// The longest request body (a `Content-Length` over it is 413 as soon as the head is read, before the
    /// body is read and before any `100 Continue`).
    pub max_body_bytes: usize,
    /// How long a whole request may take to arrive, from its first byte seen. `None` is no limit. A request
    /// still incomplete at the limit is answered `408` with `Connection: close`.
    pub read_limit: Option<Duration>,
    /// How long a connection may wait for the first byte of a request (also the wait of a new connection). The
    /// connection is closed without an answer when it passes. `None` is no limit.
    pub idle_limit: Option<Duration>,
    /// How long one reply (or the `100 Continue`) may take to go out. The connection is closed when it passes.
    /// `None` is no limit.
    pub write_limit: Option<Duration>,
    /// How long each write of a streamed reply may take: its head, each piece and its end (a piece the peer does
    /// not read in that time ends the stream with `StreamError::TimedOut` and closes the connection). There is no
    /// limit on the gap between two pieces: the producer sets that pace. `None` is no limit.
    pub piece_limit: Option<Duration>,
    /// How long, from its start, the whole close of a connection after its last reply may take: the server shuts
    /// its writing side and reads and drops what the peer still sends until the peer closes or this passes. It is
    /// always a bound (a peer that sends a little at a time, or never closes, cannot hold the connection).
    pub linger_limit: Duration,
    /// The bound of that close when the server is stopping, if it is shorter than `linger_limit`; a close
    /// already in progress is cut to it when the stop comes.
    pub stop_linger_limit: Duration,
    /// How long the server waits after a failed accept before it accepts again.
    pub accept_backoff: Duration,
    /// The size of the buffer of each `recv`. It also bounds the bytes kept for a pipelined request while the
    /// one before it is handled.
    pub read_chunk: usize,
}

impl Default for ServerConfig {
    fn default() -> ServerConfig {
        ServerConfig {
            max_connections: 256,
            max_header_bytes: 16 * 1024,
            max_body_bytes: 1024 * 1024,
            read_limit: Some(Duration::from_secs(30)),
            idle_limit: Some(Duration::from_secs(60)),
            write_limit: Some(Duration::from_secs(30)),
            piece_limit: Some(Duration::from_secs(30)),
            linger_limit: Duration::from_secs(5),
            stop_linger_limit: Duration::from_secs(1),
            accept_backoff: Duration::from_millis(100),
            read_chunk: 16 * 1024,
        }
    }
}

/// What answers the requests of a server.
///
/// `handle` runs inside the frame of the connection's order, so it must return promptly and must not block: it
/// does the work that decides what to do, and returns the frame that does the rest, which the server offers to
/// the sink. The reply may be sent from `handle` itself, from the returned frame or from any later frame on any
/// worker; `reply` is not tied to the call. A closure of the same shape is a `Handler`.
pub trait Handler: Send + Sync + 'static {
    /// Takes a request and the right to answer it.
    fn handle(&self, request: Request, reply: Responder) -> Box<dyn Frame>;
}

impl<F> Handler for F
where
    F: Fn(Request, Responder) -> Box<dyn Frame> + Send + Sync + 'static,
{
    fn handle(&self, request: Request, reply: Responder) -> Box<dyn Frame> {
        self(request, reply)
    }
}

/// A frame that does nothing: what a handler returns when it has answered at once.
pub fn no_work() -> Box<dyn Frame> {
    Box::new(NoWork(FrameHeader::new(0)))
}

struct NoWork(FrameHeader);

impl Frame for NoWork {
    fn header(&self) -> &FrameHeader {
        &self.0
    }

    fn header_mut(&mut self) -> &mut FrameHeader {
        &mut self.0
    }
}

/// What a program can read about a running server, each a count since it started (`open` is the number now).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counters {
    /// Connections accepted.
    pub accepted: u64,
    /// Connections open now: accepted and not yet ended.
    pub open: u64,
    /// Requests handed to the handler.
    pub requests: u64,
    /// Final replies by class (sent or attempted; a reply that could not be written counts as the `500` it became).
    pub replies_2xx: u64,
    pub replies_3xx: u64,
    pub replies_4xx: u64,
    pub replies_5xx: u64,
    /// Replies started as a stream (`Responder::stream` with a head that was written; each is also counted in the
    /// class of its head's status).
    pub streams: u64,
    /// Requests refused by the parser (each answered with its status, including `413`).
    pub parse_errors: u64,
    /// Operations that ended at their limit.
    pub limits_passed: u64,
    /// Requests whose peer went while they were handled (their cancel flag was set).
    pub cancelled: u64,
    /// Streams that ended without their last chunk or before their end: the handler dropped the `ReplyStream`, or a
    /// write failed or passed `piece_limit`, or the peer left.
    pub streams_cut: u64,
    /// Replies discarded because their request's connection had ended (a reply, or the head of a stream, given
    /// after the connection ended).
    pub discarded: u64,
    /// Accepts that failed (other than the server's own cancel on stop).
    pub accept_errors: u64,
}

/// The counters of every connection's request, written by every frame that handles one.
#[derive(Debug, Default)]
pub(crate) struct RequestCells {
    pub requests: AtomicU64,
    pub streams: AtomicU64,
    pub replies: [AtomicU64; 4],
}

/// The counters of the connections themselves, written by the listener's order.
#[derive(Debug, Default)]
pub(crate) struct ConnectionCells {
    pub accepted: AtomicU64,
    pub open: AtomicU64,
    pub accept_errors: AtomicU64,
}

/// The counters of what rarely happens.
#[derive(Debug, Default)]
pub(crate) struct RareCells {
    pub parse_errors: AtomicU64,
    pub limits_passed: AtomicU64,
    pub cancelled: AtomicU64,
    pub streams_cut: AtomicU64,
    pub discarded: AtomicU64,
}

/// The cells behind [`Counters`], shared by every frame of the server and read from outside. They are grouped by how
/// often they are written and each group has its own cache line, so the counters every request writes do not share
/// a line with those of the listener or with those that rarely change.
#[derive(Debug, Default)]
pub(crate) struct CounterCells {
    pub request: CachePadded<RequestCells>,
    pub connection: CachePadded<ConnectionCells>,
    pub rare: CachePadded<RareCells>,
}

impl CounterCells {
    fn snapshot(&self) -> Counters {
        let get = |cell: &AtomicU64| cell.load(Ordering::Relaxed);
        Counters {
            accepted: get(&self.connection.accepted),
            open: get(&self.connection.open),
            requests: get(&self.request.requests),
            streams: get(&self.request.streams),
            replies_2xx: get(&self.request.replies[0]),
            replies_3xx: get(&self.request.replies[1]),
            replies_4xx: get(&self.request.replies[2]),
            replies_5xx: get(&self.request.replies[3]),
            parse_errors: get(&self.rare.parse_errors),
            limits_passed: get(&self.rare.limits_passed),
            cancelled: get(&self.rare.cancelled),
            streams_cut: get(&self.rare.streams_cut),
            discarded: get(&self.rare.discarded),
            accept_errors: get(&self.connection.accept_errors),
        }
    }
}

/// What reaches the listener's state.
pub(crate) enum ListenerEvent {
    /// The server started: arm the accept.
    Start,
    /// An accept ended.
    Accepted(io::Result<OwnedSock>),
    /// The connection in registry slot `usize` ended.
    Closed(usize),
    /// Stop; the frame is offered when the server is stopped.
    Stop(Box<dyn Frame>),
    /// The back-off after a failed accept is over.
    Retry,
    /// The last [`ServerHandle`] is gone: nothing can ask for a stop any more.
    Released,
}

/// What the caller owns and the server uses: the sockets' engine, the sink and the handler. Each connection and the
/// listener hold one `Arc` of it and let go of it when they end, so that when the stop is reported nothing of the
/// caller's is held by the server any more (but the sink, which reports it; see [`ServerHandle::stop`]).
pub(crate) struct Ctx {
    /// Weak: pending operations hold the connections, which hold this, so a strong reference would make a cycle
    /// through the engine that a server dropped without a stop would leak. The caller keeps the engine alive.
    pub io: Weak<AsyncIo>,
    pub sink: Arc<QueueIngestSink>,
    pub handler: Arc<dyn Handler>,
}

/// The plain state of the listener: only its key frame touches it.
struct ListenerState {
    listener: Option<TcpListener>,
    /// The caller's things, until the server is finished.
    ctx: Option<Arc<Ctx>>,
    /// The sink, kept to report a stop (also one asked for after the server finished) until the listener ends.
    sink: Option<Arc<QueueIngestSink>>,
    /// The lattice's own timers, for the back-off after a failed accept, until the server is finished.
    timers: Option<Arc<Completions>>,
    /// The lattice the connections attach to. Weak: the lattice holds this source, so a strong one would be a
    /// cycle, and the server must not keep the caller's lattice alive.
    lattice: Weak<ControlPlaneLattice>,
    /// The accept in flight.
    accepting: Option<OpId>,
    /// The registry of open connections, by slot. Weak: the lattice (while the connection is attached) and the
    /// connection's own operations hold it, and a strong reference here would be a cycle with the server.
    conns: Vec<Option<Weak<Conn>>>,
    free: Vec<usize>,
    open: usize,
    stopping: bool,
    finished: bool,
    /// A retry of the accept is waiting on the timer.
    retrying: bool,
    /// The last handle is gone.
    released: bool,
    /// The listener's source has ended.
    completed: bool,
    /// The frames to offer when the server is stopped.
    stops: Vec<Box<dyn Frame>>,
}

/// What a server's frames share. Nothing in it belongs to the caller.
pub(crate) struct Shared {
    pub config: ServerConfig,
    pub limits: Limits,
    pub counters: CounterCells,
    /// A stop was asked for; set by `ServerHandle::stop` before its event is posted, so a reply given after the
    /// call returns already finds it. Read by every connection's frames, which run in parallel with the listener.
    pub stop_requested: AtomicBool,
    /// The listener's state, entered by its key frame only.
    listener: SourceCell<ListenerState>,
    station: Station<Shared>,
}

#[cfg(unix)]
fn raw_listener(listener: &TcpListener) -> RawSock {
    listener.as_raw_fd()
}

#[cfg(windows)]
fn raw_listener(listener: &TcpListener) -> RawSock {
    listener.as_raw_socket()
}

impl Shared {
    /// Counts a final reply of `status`.
    pub(crate) fn count_reply(&self, status: u16) {
        let class = usize::from(status / 100).clamp(2, 5) - 2;
        self.counters.request.replies[class].fetch_add(1, Ordering::Relaxed);
    }

    /// Pushes `event` into the listener's inbox.
    pub(crate) fn post_listener(&self, event: ListenerEvent) {
        self.station.post(event);
    }

    fn run_event(self: &Arc<Self>, event: ListenerEvent) {
        // Only the listener's key frame runs events, one at a time: the entry cannot find the cell taken.
        let mut guard = self.listener.enter();
        let ls: &mut ListenerState = &mut guard;
        match event {
            ListenerEvent::Start => self.arm_accept(ls),
            ListenerEvent::Accepted(result) => {
                ls.accepting = None;
                match result {
                    Ok(socket) => self.accepted(ls, socket),
                    Err(error) => {
                        if !Cancelled::is(&error) {
                            self.accept_failed(ls);
                        }
                    }
                }
            }
            ListenerEvent::Closed(slot) => {
                if let Some(entry) = ls.conns.get_mut(slot)
                    && entry.take().is_some()
                {
                    ls.free.push(slot);
                    ls.open -= 1;
                    self.counters
                        .connection
                        .open
                        .store(ls.open as u64, Ordering::Relaxed);
                }
                self.arm_accept(ls);
            }
            ListenerEvent::Retry => {
                ls.retrying = false;
                self.arm_accept(ls);
            }
            ListenerEvent::Stop(frame) => {
                if let (true, Some(sink)) = (ls.finished, &ls.sink) {
                    // Already stopped: reported at once.
                    let _ = sink.offer(frame);
                } else {
                    ls.stops.push(frame);
                    self.begin_stop(ls);
                }
            }
            ListenerEvent::Released => ls.released = true,
        }
        self.close_listener(ls);
        self.check_finished(ls);
    }

    /// Stops accepting and tells every connection.
    fn begin_stop(self: &Arc<Self>, ls: &mut ListenerState) {
        if ls.stopping {
            return;
        }
        ls.stopping = true;
        if let (Some(id), Some(io)) = (
            ls.accepting,
            ls.ctx.as_ref().and_then(|ctx| ctx.io.upgrade()),
        ) {
            io.cancel(id);
        }
        for conn in ls.conns.iter().flatten().filter_map(Weak::upgrade) {
            conn.post(Event::Stop);
        }
    }

    /// Arms the accept unless one is pending, the server is stopping or the cap is reached.
    fn arm_accept(self: &Arc<Self>, ls: &mut ListenerState) {
        if ls.stopping
            || ls.accepting.is_some()
            || ls.retrying
            || ls.open >= self.config.max_connections
        {
            return;
        }
        let (Some(listener), Some(ctx)) = (&ls.listener, &ls.ctx) else {
            return;
        };
        let shared = self.clone();
        let started = match ctx.io.upgrade() {
            Some(io) => io.accept_with(
                raw_listener(listener),
                OpOptions::default(),
                Box::new(move |result| Post::new(shared, ListenerEvent::Accepted(result))),
            ),
            None => Err(io::Error::from(io::ErrorKind::NotConnected)),
        };
        match started {
            Ok(id) => ls.accepting = Some(id),
            Err(_) => self.accept_failed(ls),
        }
    }

    /// An accept failed (it ended in an error, or could not start): counted, and tried again after the back-off, so
    /// that neither a persistent error spins nor the server is left without an accept.
    fn accept_failed(self: &Arc<Self>, ls: &mut ListenerState) {
        self.counters
            .connection
            .accept_errors
            .fetch_add(1, Ordering::Relaxed);
        if ls.stopping || ls.retrying {
            return;
        }
        let Some(timers) = ls.timers.as_ref() else {
            return;
        };
        if timers.is_complete() {
            // Timers completed before the stop run no frame, and a cancelled retry frame still posts its event, which
            // would fail the accept and arm the retry again without end. No retry can come, so the server ends as
            // a stop does: the socket closes, a later stop is reported at once, and no later event arms an accept.
            self.begin_stop(ls);
            return;
        }
        ls.retrying = true;
        let frame = Post::new(self.clone(), ListenerEvent::Retry);
        timers.at(Instant::now() + self.config.accept_backoff, frame);
    }

    /// Takes in an accepted socket: registers its connection and has it start reading. A lattice that is gone or
    /// closed refuses the connection (the socket is dropped) and ends the server as a stop does: nothing would
    /// run its frames.
    fn accepted(self: &Arc<Self>, ls: &mut ListenerState, socket: OwnedSock) {
        let Some(ctx) = ls.ctx.clone().filter(|_| !ls.stopping) else {
            // Dropped: the peer sees the connection close.
            return;
        };
        let stream = TcpStream::from(socket);
        let slot = match ls.free.pop() {
            Some(slot) => slot,
            None => {
                ls.conns.push(None);
                ls.conns.len() - 1
            }
        };
        let conn = Conn::new(self.clone(), ctx, stream, slot);
        // Attaching a source is cold work, and the lattice says so itself. The strong reference lives for this call
        // only.
        let attached = ls
            .lattice
            .upgrade()
            .is_some_and(|lattice| lattice.add_upstream(conn.clone()).is_ok());
        if !attached {
            ls.free.push(slot);
            self.begin_stop(ls);
            return;
        }
        ls.conns[slot] = Some(Arc::downgrade(&conn));
        ls.open += 1;
        self.counters
            .connection
            .accepted
            .fetch_add(1, Ordering::Relaxed);
        self.counters
            .connection
            .open
            .store(ls.open as u64, Ordering::Relaxed);
        conn.post(Event::Start);
        self.arm_accept(ls);
    }

    /// Closes the listening socket once the server is stopping and no accept is in flight on it: a new
    /// connection is refused, while the open connections drain. The accept in flight is
    /// cancelled by the stop and ends first (a socket it accepted meanwhile is dropped), so the close never
    /// lands under an operation.
    fn close_listener(&self, ls: &mut ListenerState) {
        if !ls.stopping || ls.accepting.is_some() {
            return;
        }
        if let (Some(listener), Some(io)) = (
            &ls.listener,
            ls.ctx.as_ref().and_then(|ctx| ctx.io.upgrade()),
        ) {
            io.forget_socket(raw_listener(listener));
        }
        ls.listener = None;
    }

    /// When the server is stopping and nothing is left, lets go of everything of the caller's but the sink, and
    /// then offers the stop frames: the last thing the server does. The listener's source ends when the last
    /// handle is gone too.
    fn check_finished(self: &Arc<Self>, ls: &mut ListenerState) {
        if ls.stopping && !ls.finished && ls.open == 0 && ls.accepting.is_none() && !ls.retrying {
            ls.finished = true;
            ls.timers = None;
            ls.ctx = None;
            if let Some(sink) = &ls.sink {
                for frame in take(&mut ls.stops) {
                    let _ = sink.offer(frame);
                }
            }
        }
        if ls.finished && ls.released && !ls.completed {
            ls.completed = true;
            ls.sink = None;
            // The listener's source ends: the lattice lets go of it. Its key is running this, and goes home.
            self.station.complete();
        }
    }
}

/// What the handles of a server share: the last of them going away tells the listener.
struct HandleCore {
    shared: Arc<Shared>,
}

impl Drop for HandleCore {
    fn drop(&mut self) {
        self.shared.post_listener(ListenerEvent::Released);
    }
}

/// A running server: reads its counters and stops it. Cloning gives another handle to the same server;
/// dropping a handle does not stop the server. The server's listener stays attached to the lattice until its last
/// handle is dropped after a stop, so that a stop asked for at any time is heard.
#[derive(Clone)]
pub struct ServerHandle {
    core: Arc<HandleCore>,
}

impl fmt::Debug for ServerHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ServerHandle")
            .field("counters", &self.counters())
            .finish_non_exhaustive()
    }
}

impl ServerHandle {
    /// The counters now. Each is read on its own, so a snapshot taken while the server works need not be one
    /// instant.
    pub fn counters(&self) -> Counters {
        self.core.shared.counters.snapshot()
    }

    /// Stops the server and returns at once. The accept in flight is cancelled, the listening socket is closed
    /// as soon as that accept has ended (a new connection is refused, not left in the backlog) and no more
    /// connections are taken; connections that wait for a request (idle, or part-way through reading one, or
    /// lingering after their last reply) are closed; a request being handled is answered, with `Connection:
    /// close`, and its connection closes after the reply. When the last connection is gone and the accept has
    /// ended, `stopped` is offered to the sink, once. A second `stop` adds another frame, offered at the same
    /// time (or at once if the server is already stopped).
    ///
    /// The notification is the last thing the server does. Before it, every operation the server issued has ended
    /// and its frame has been handed out by the `AsyncIo`, so `AsyncIo::pending` counts none of the server's
    /// (an operation's end reaches the server through the frame its continuation returns, which the lattice runs
    /// after the hand-out). Also before it: every connection is gone and its source
    /// has ended, no accept or retry is pending, every `Responder` handed to a handler has been used or dropped
    /// and its reply has been through its connection's order (sent, or discarded and counted), and the server
    /// has let go of the handler, the `AsyncIo`, the timers and the lattice. So a handler
    /// that never answers (and keeps its `Responder`) keeps the server from finishing, even when its peer is
    /// gone. What can still run afterwards is only the server's own bookkeeping, which touches nothing of the
    /// caller's, and the frames the handler returned (which are the handler's). A reply after the stop started
    /// is sent if its connection is open (the request is answered with `Connection: close`) and discarded
    /// otherwise. A lingering close is cut to `stop_linger_limit`. The sink is the one thing the server keeps: it
    /// reports the stop, and one asked for later, until the last handle is dropped; it must live that long.
    pub fn stop(&self, stopped: Box<dyn Frame>) {
        let shared = &self.core.shared;
        shared.stop_requested.store(true, Ordering::Release);
        shared.post_listener(ListenerEvent::Stop(stopped));
    }
}

/// Starts serving: takes `listener` (a bound, listening socket), accepts connections on `io` and answers
/// their requests with `handler`. Work runs as frames offered to `sink`, which `lattice` drains; `io` must be
/// attached to the lattice too (its continuations are frames), and so must `timers`, a [`Completions`] the server
/// uses for the back-off after a failed accept (the lattice's own timer: the server keeps none).
/// Complete `timers` only after the server's stop: timers that are complete while the server runs end it at the
/// next failed accept, as a stop does.
///
/// The listener, and each connection when it is accepted, becomes a source of `lattice`. The server holds the
/// lattice and `io` weakly: the caller keeps them alive while the server runs, and stops the server before it drops
/// either (a server dropped without a stop does not leak through a reference cycle, but nothing then runs its
/// frames, so its listening socket is closed only when the lattice lets go of the server). If the lattice is gone
/// or closed when a connection is accepted, the connection is refused and the server ends as if stopped.
///
/// Returns an error if the lattice refuses the listener's source (it is closed). The server then does nothing.
///
/// A connection that the server refuses to read on (`max_connections`) waits in the kernel's backlog.
pub fn serve(
    lattice: Arc<ControlPlaneLattice>,
    io: Arc<AsyncIo>,
    sink: Arc<QueueIngestSink>,
    listener: TcpListener,
    config: ServerConfig,
    handler: Arc<dyn Handler>,
    timers: Arc<Completions>,
) -> io::Result<ServerHandle> {
    let shared = new_shared(
        Arc::downgrade(&lattice),
        &io,
        sink,
        listener,
        config,
        handler,
        timers,
    );
    lattice
        .add_upstream(shared.clone())
        .map_err(|error| io::Error::other(error.to_string()))?;
    shared.post_listener(ListenerEvent::Start);
    Ok(ServerHandle {
        core: Arc::new(HandleCore { shared }),
    })
}

/// The listener's state and its source, not yet attached to a lattice.
fn new_shared(
    lattice: Weak<ControlPlaneLattice>,
    io: &Arc<AsyncIo>,
    sink: Arc<QueueIngestSink>,
    listener: TcpListener,
    config: ServerConfig,
    handler: Arc<dyn Handler>,
    timers: Arc<Completions>,
) -> Arc<Shared> {
    let limits = Limits {
        max_header_bytes: config.max_header_bytes,
        max_body: config.max_body_bytes,
        ..Limits::default()
    };
    let state = ListenerState {
        listener: Some(listener),
        ctx: Some(Arc::new(Ctx {
            io: Arc::downgrade(io),
            sink: sink.clone(),
            handler,
        })),
        sink: Some(sink),
        timers: Some(timers),
        lattice,
        accepting: None,
        conns: Vec::new(),
        free: Vec::new(),
        open: 0,
        stopping: false,
        finished: false,
        retrying: false,
        released: false,
        completed: false,
        stops: Vec::new(),
    };
    Arc::new_cyclic(|me| Shared {
        config,
        limits,
        counters: CounterCells::default(),
        stop_requested: AtomicBool::new(false),
        listener: SourceCell::new(state),
        station: Station::new(me.clone()),
    })
}

impl Drive for Shared {
    type Event = ListenerEvent;

    fn station(&self) -> &Station<Shared> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: ListenerEvent) {
        self.run_event(event);
    }
}

impl LatticeSource for Shared {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let me: Arc<dyn LatticeSource> = self.clone();
        self.station.add_downstream(me, downstream);
    }

    /// Hands out nothing: the listener's work is its key frame, which only `request` pushes.
    fn pull(
        &self,
        _consumer: &mut dyn FnMut(Box<dyn Frame>),
        _stop: &mut dyn FnMut(&dyn Frame) -> bool,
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

#[cfg(test)]
mod tests {
    use std::io::{ErrorKind, Read, Write};
    use std::net::SocketAddr;
    #[allow(
        clippy::disallowed_types,
        reason = "test fixture: one-shot channel for stop notification in unit tests"
    )]
    use std::sync::mpsc::{Receiver, Sender, channel};
    use std::thread::yield_now;

    use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
    use euhedral_core::frames::FrameError;
    use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
    use euhedral_core::ingest::IngestSink;
    use euhedral_hardware_utils::affinity;

    use super::*;
    use crate::message::Response;
    use crate::parse::{Progress, ResponseParser};

    /// Generous hang guard only: decides nothing except a hung test.
    const HANG_GUARD: Duration = Duration::from_secs(30);

    /// A listener driven by hand: no lattice, the `AsyncIo` reaped and pulled by the test, the listener's events
    /// run by the test in the order its inbox holds them.
    struct Hand {
        io: Arc<AsyncIo>,
        shared: Arc<Shared>,
    }

    impl Hand {
        fn start() -> Hand {
            let io = AsyncIo::open().unwrap();
            let shared = new_shared(
                Weak::new(),
                &io,
                Arc::new(QueueIngestSink::new()),
                TcpListener::bind("127.0.0.1:0").unwrap(),
                ServerConfig::default(),
                Arc::new(|_: Request, _: Responder| no_work()),
                Completions::without_lanes(),
            );
            let hand = Hand { io, shared };
            hand.post(ListenerEvent::Start);
            hand.run_inbox();
            assert_eq!(hand.io.pending(), 1, "the accept is in flight");
            hand
        }

        fn post(&self, event: ListenerEvent) {
            self.shared.post_listener(event);
        }

        fn run_inbox(&self) {
            while let Some(event) = self.shared.station.take_event() {
                self.shared.run_event(event);
            }
        }

        /// Stops the server, which cancels the accept, and reaps and pulls until the accept's frame comes out.
        fn stop_and_hand_out(&self) -> Vec<Box<dyn Frame>> {
            self.post(ListenerEvent::Stop(no_work()));
            self.run_inbox();
            let mut frames = Vec::new();
            // A hang guard only: it decides nothing but a hang.
            let deadline = Instant::now() + Duration::from_secs(30);
            while frames.is_empty() {
                assert!(
                    Instant::now() < deadline,
                    "the accept's frame was never handed out"
                );
                self.io.reap();
                self.io
                    .pull(&mut |frame| frames.push(frame), &mut |_| false, u64::MAX);
            }
            frames
        }

        fn finished(&self) -> bool {
            self.shared.listener.enter().finished
        }
    }

    /// The end of the accept reaches the listener when the frame its continuation returned runs, and not when the
    /// continuation ran: until then the listener has heard nothing, the stop is not reported, and the
    /// `AsyncIo` has stopped counting the operation.
    #[test]
    fn the_accepts_end_reaches_the_listener_when_its_frame_runs() {
        let hand = Hand::start();
        let frames = hand.stop_and_hand_out();
        assert_eq!(hand.io.pending(), 0, "the frame was handed out");
        assert!(
            !hand.shared.station.has_event(),
            "the continuation posted the end of the accept itself"
        );
        assert!(!hand.finished());
        for mut frame in frames {
            frame.execute().unwrap();
        }
        assert!(hand.shared.station.has_event());
        hand.run_inbox();
        assert!(hand.finished(), "the stop is reported after the frame ran");
    }

    /// A frame dropped without having run (a lattice that discarded it) still delivers the end of the accept, so
    /// the stop is reported.
    #[test]
    fn a_dropped_frame_still_delivers_the_accepts_end() {
        let hand = Hand::start();
        drop(hand.stop_and_hand_out());
        hand.run_inbox();
        assert!(hand.finished(), "the stop is reported after the drop");
    }

    /// Timers completed with no stop sent end the listener at the first failed accept: its socket is closed, a
    /// later stop is reported at once, and a later event arms no accept.
    #[test]
    fn timers_completed_early_end_the_listener_at_a_failed_accept() {
        let io = AsyncIo::open().unwrap();
        let timers = Completions::without_lanes();
        let shared = new_shared(
            Weak::new(),
            &io,
            Arc::new(QueueIngestSink::new()),
            TcpListener::bind("127.0.0.1:0").unwrap(),
            ServerConfig::default(),
            Arc::new(|_: Request, _: Responder| no_work()),
            timers.clone(),
        );
        // The accept cannot start: the `AsyncIo` is gone.
        drop(io);
        timers.complete();
        shared.post_listener(ListenerEvent::Start);
        let mut run = 0;
        while let Some(event) = shared.station.take_event() {
            run += 1;
            assert!(run <= 100, "the listener kept re-arming the retry");
            shared.run_event(event);
        }
        {
            let ls = shared.listener.enter();
            assert!(ls.finished, "the failed accept did not end the listener");
            assert!(ls.listener.is_none(), "the socket was left open");
        }
        shared.post_listener(ListenerEvent::Closed(0));
        while let Some(event) = shared.station.take_event() {
            shared.run_event(event);
        }
        let ls = shared.listener.enter();
        assert!(ls.accepting.is_none(), "a later event armed an accept");
        assert!(!ls.retrying, "a later event armed a retry");
    }

    /// A frame that signals the test thread once it runs.
    struct NotifyFrame {
        header: FrameHeader,
        #[allow(
            clippy::disallowed_types,
            reason = "test fixture: signals the test thread when the stop notification runs"
        )]
        tx: Sender<()>,
    }

    impl Frame for NotifyFrame {
        fn header(&self) -> &FrameHeader {
            &self.header
        }

        fn header_mut(&mut self) -> &mut FrameHeader {
            &mut self.header
        }

        fn execute(&mut self) -> Result<(), FrameError> {
            let _ = self.tx.send(());
            Ok(())
        }
    }

    #[allow(
        clippy::disallowed_types,
        reason = "test fixture: creates a one-shot channel for the stop notification"
    )]
    fn stop_signal() -> (Box<dyn Frame>, Receiver<()>) {
        let (tx, rx) = channel();
        (
            Box::new(NotifyFrame {
                header: FrameHeader::new(7),
                tx,
            }),
            rx,
        )
    }

    fn test_lattice() -> Arc<ControlPlaneLattice> {
        let allowed = affinity::base_mask();
        let cpus: Vec<usize> = allowed.iter().take(2).collect();
        assert!(!cpus.is_empty(), "this process must be allowed on a CPU");
        let park = Duration::from_micros(100);
        let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
            .unwrap()
            .with_unproductive_park(park);
        let fragment = FragmentConfig::default().with_idle_policy(idle);
        let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
            fragment,
            DefaultExecutor::new(),
        )));
        config.name = "net-cap-unit-test".into();
        config.shard_name = "net-cap-unit-test".into();
        config.allowed_cpus = cpus.into_iter().collect();
        config.shutdown_timeout = Duration::from_secs(5);
        config.startup_timeout = Duration::from_secs(10);
        let lattice = ControlPlaneLattice::new(config).unwrap();
        lattice.start().unwrap();
        lattice
    }

    /// A loopback peer for unit tests of the server's connection cap.
    struct TestPeer {
        stream: TcpStream,
        buf: Vec<u8>,
    }

    impl TestPeer {
        fn connect(addr: SocketAddr) -> TestPeer {
            let stream = TcpStream::connect(addr).unwrap();
            stream.set_read_timeout(Some(HANG_GUARD)).unwrap();
            TestPeer {
                stream,
                buf: Vec::new(),
            }
        }

        fn send(&mut self, bytes: &[u8]) {
            self.stream.write_all(bytes).unwrap();
        }

        fn read_response(&mut self) -> Response {
            let mut parser = ResponseParser::new(Limits::default());
            let mut chunk = [0u8; 4096];
            loop {
                if !self.buf.is_empty() {
                    let (used, progress) = parser.feed(&self.buf).expect("valid HTTP response");
                    self.buf.drain(..used);
                    match progress {
                        Progress::Complete(response) => return response,
                        Progress::HeadComplete { .. } => continue,
                        Progress::NeedMore => {}
                    }
                }
                let n = read_on(&mut self.stream, &mut chunk).expect("peer read response");
                assert!(n > 0, "peer closed before completing response");
                self.buf.extend_from_slice(&chunk[..n]);
            }
        }

        fn expect_closed(&mut self) {
            assert!(self.buf.is_empty(), "bytes the test did not expect");
            let mut chunk = [0u8; 64];
            match read_on(&mut self.stream, &mut chunk) {
                Ok(0) => {}
                Ok(n) => panic!("{n} unexpected bytes before the end"),
                // A reset is the connection gone too.
                Err(error) if error.kind() == ErrorKind::ConnectionReset => {}
                Err(error) => panic!("no end of stream: {error}"),
            }
        }
    }

    fn read_on(stream: &mut TcpStream, buf: &mut [u8]) -> io::Result<usize> {
        loop {
            match stream.read(buf) {
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                other => return other,
            }
        }
    }

    /// Drives the listener (`Shared`) synchronously on the test thread while accepted connections and `AsyncIo`
    /// run on a real lattice. Because `Shared` is never attached to the lattice, no worker enters `Shared::listener`,
    /// so every transition of `ls.open` and `ls.accepting` is observed immediately after `run_event` with zero races.
    struct CapHarness {
        lattice: Arc<ControlPlaneLattice>,
        io: Arc<AsyncIo>,
        sink: Arc<QueueIngestSink>,
        shared: Arc<Shared>,
        addr: SocketAddr,
        closed: bool,
    }

    impl CapHarness {
        fn start(max_connections: usize) -> CapHarness {
            let lattice = test_lattice();
            let io = AsyncIo::open().unwrap();
            let sink = Arc::new(QueueIngestSink::new());
            let timers = Completions::without_lanes();
            lattice.add_upstream(io.clone()).unwrap();
            lattice.add_upstream(sink.delegate()).unwrap();
            lattice.add_upstream(timers.clone()).unwrap();
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let config = ServerConfig {
                max_connections,
                read_limit: None,
                idle_limit: None,
                write_limit: None,
                ..ServerConfig::default()
            };
            let handler = Arc::new(|request: Request, reply: Responder| {
                reply.send(Response::with_status(200).with_body(request.target.into_bytes()));
                no_work()
            });
            let shared = new_shared(
                Arc::downgrade(&lattice),
                &io,
                sink.clone(),
                listener,
                config,
                handler,
                timers,
            );
            let harness = CapHarness {
                lattice,
                io,
                sink,
                shared,
                addr,
                closed: false,
            };
            harness.shared.post_listener(ListenerEvent::Start);
            harness.run_inbox();
            harness
        }

        fn connect(&self) -> TestPeer {
            TestPeer::connect(self.addr)
        }

        fn run_inbox(&self) {
            while let Some(event) = self.shared.station.take_event() {
                self.shared.run_event(event);
            }
        }

        #[allow(
            clippy::disallowed_methods,
            reason = "test fixture: waits for AsyncIo or a connection on the lattice to post the next listener event"
        )]
        fn next_event(&self, what: &str) -> ListenerEvent {
            let deadline = Instant::now() + HANG_GUARD;
            loop {
                if let Some(event) = self.shared.station.take_event() {
                    return event;
                }
                assert!(
                    Instant::now() < deadline,
                    "timed out waiting for listener event: {what}"
                );
                yield_now();
            }
        }

        fn step_accepted(&self) {
            let event = self.next_event("accepted connection");
            assert!(
                matches!(event, ListenerEvent::Accepted(Ok(_))),
                "expected ListenerEvent::Accepted(Ok(_))"
            );
            self.shared.run_event(event);
        }

        fn step_closed(&self) {
            let event = self.next_event("connection closed");
            assert!(
                matches!(event, ListenerEvent::Closed(_)),
                "expected ListenerEvent::Closed(_)"
            );
            self.shared.run_event(event);
        }

        fn open(&self) -> usize {
            self.shared.listener.enter().open
        }

        fn accepting_op_id(&self) -> Option<OpId> {
            self.shared.listener.enter().accepting
        }

        fn is_accepting(&self) -> bool {
            self.accepting_op_id().is_some()
        }

        fn has_pending_event(&self) -> bool {
            self.shared.station.has_event()
        }

        fn counters(&self) -> Counters {
            self.shared.counters.snapshot()
        }

        fn finished(&self) -> bool {
            let ls = self.shared.listener.enter();
            ls.finished && ls.completed
        }

        fn finish(mut self) {
            let (frame, stopped) = stop_signal();
            self.shared.stop_requested.store(true, Ordering::Release);
            self.shared.post_listener(ListenerEvent::Stop(frame));
            self.shared.post_listener(ListenerEvent::Released);
            self.run_inbox();
            while !self.finished() {
                let event = self.next_event("listener stop completion");
                self.shared.run_event(event);
            }
            stopped
                .recv_timeout(HANG_GUARD)
                .expect("the server did not report that it stopped");
            assert_eq!(self.counters().open, 0, "a connection is still counted");
            assert_eq!(self.io.pending(), 0, "an operation is still pending");
            self.shutdown_lattice();
        }

        fn shutdown_lattice(&mut self) {
            if !self.closed {
                self.closed = true;
                self.sink.complete_gracefully();
                self.lattice.close();
            }
        }
    }

    impl Drop for CapHarness {
        fn drop(&mut self) {
            self.shutdown_lattice();
        }
    }

    /// With `max_connections == 0`, `arm_accept` never arms an accept on start, retry, or spurious close.
    #[test]
    fn max_connections_zero_never_arms_accept() {
        let harness = CapHarness::start(0);
        assert_eq!(harness.open(), 0);
        assert!(
            !harness.is_accepting(),
            "accept must not be armed when max_connections is 0"
        );
        assert_eq!(harness.io.pending(), 0);

        harness.shared.post_listener(ListenerEvent::Retry);
        harness.shared.post_listener(ListenerEvent::Closed(0));
        harness.run_inbox();
        assert!(
            !harness.is_accepting(),
            "retry or close must not arm accept when max_connections is 0"
        );
        assert_eq!(harness.io.pending(), 0);

        harness.finish();
    }

    /// With `max_connections == 1`, accept is armed while `open == 0`, withheld as soon as `open == 1` (leaving a
    /// waiting peer in the kernel backlog), re-armed immediately on `ListenerEvent::Closed`, and accepts and serves
    /// the waiting peer cleanly.
    #[test]
    fn max_connections_one_withholds_accept_at_cap_and_rearms_on_close() {
        let harness = CapHarness::start(1);
        assert_eq!(harness.open(), 0);
        assert!(
            harness.is_accepting(),
            "accept must be armed while open (0) < max_connections (1)"
        );

        let mut first = harness.connect();
        harness.step_accepted();
        assert_eq!(harness.open(), 1);
        assert!(
            !harness.is_accepting(),
            "accept must be withheld once open (1) == max_connections (1)"
        );
        assert_eq!(harness.counters().accepted, 1);
        assert_eq!(harness.counters().open, 1);

        // Queue a waiting peer in the kernel backlog while the first connection holds the cap.
        let mut waiting = harness.connect();
        waiting.send(b"GET /waiting HTTP/1.1\r\nHost: t\r\nConnection: close\r\n\r\n");

        // Serve a keep-alive request on the open connection to confirm the lattice and AsyncIo are running while
        // the waiting connection remains unaccepted in the backlog.
        first.send(b"GET /first HTTP/1.1\r\nHost: t\r\n\r\n");
        let reply = first.read_response();
        assert_eq!(reply.status, 200);
        assert_eq!(reply.body, b"/first");
        assert_eq!(harness.open(), 1);
        assert!(!harness.is_accepting());
        assert!(
            !harness.has_pending_event(),
            "no accept completion may arrive while accept is withheld at the cap"
        );
        assert_eq!(harness.counters().accepted, 1);

        // A retry event at the cap must not arm accept either.
        harness.shared.post_listener(ListenerEvent::Retry);
        harness.run_inbox();
        assert!(
            !harness.is_accepting(),
            "retry must not arm accept while at max_connections"
        );

        // Closing the open connection drops open below the cap and immediately re-arms accept.
        drop(first);
        harness.step_closed();
        assert_eq!(harness.open(), 0);
        assert!(
            harness.is_accepting(),
            "accept must re-arm as soon as an open connection closes"
        );
        assert_eq!(harness.counters().open, 0);

        // The waiting connection is accepted from the kernel backlog, re-engages the cap, and is served cleanly.
        harness.step_accepted();
        assert_eq!(harness.open(), 1);
        assert!(
            !harness.is_accepting(),
            "accept must be withheld again once the waiting connection fills the cap"
        );
        assert_eq!(harness.counters().accepted, 2);

        let reply = waiting.read_response();
        assert_eq!(reply.status, 200);
        assert_eq!(reply.body, b"/waiting");
        waiting.expect_closed();
        drop(waiting);

        harness.step_closed();
        assert_eq!(harness.open(), 0);
        assert!(
            harness.is_accepting(),
            "accept must re-arm after the waiting connection closes"
        );

        harness.finish();
    }

    /// With `max_connections == 2`, accept stays armed while `open < 2`, is withheld at `open == 2`, re-arms when
    /// one connection closes so a third waiting peer is served, and does not arm a duplicate accept on a second close.
    #[test]
    fn max_connections_two_keeps_accept_armed_below_cap_then_withholds_and_rearms_on_close() {
        let harness = CapHarness::start(2);
        assert_eq!(harness.open(), 0);
        assert!(
            harness.is_accepting(),
            "accept must be armed while open (0) < max_connections (2)"
        );

        let mut first = harness.connect();
        harness.step_accepted();
        assert_eq!(harness.open(), 1);
        assert!(
            harness.is_accepting(),
            "accept must stay armed while open (1) < max_connections (2)"
        );

        let mut second = harness.connect();
        harness.step_accepted();
        assert_eq!(harness.open(), 2);
        assert!(
            !harness.is_accepting(),
            "accept must be withheld once open (2) == max_connections (2)"
        );
        assert_eq!(harness.counters().accepted, 2);
        assert_eq!(harness.counters().open, 2);

        // Queue a third connection while both open connections remain active.
        let mut third = harness.connect();
        third.send(b"GET /third HTTP/1.1\r\nHost: t\r\nConnection: close\r\n\r\n");

        first.send(b"GET /first HTTP/1.1\r\nHost: t\r\n\r\n");
        let first_reply = first.read_response();
        assert_eq!(first_reply.status, 200);
        assert_eq!(first_reply.body, b"/first");

        second.send(b"GET /second HTTP/1.1\r\nHost: t\r\n\r\n");
        let second_reply = second.read_response();
        assert_eq!(second_reply.status, 200);
        assert_eq!(second_reply.body, b"/second");

        assert_eq!(harness.open(), 2);
        assert!(!harness.is_accepting());
        assert!(!harness.has_pending_event());
        assert_eq!(harness.counters().accepted, 2);

        // Closing the first connection drops open to 1 and immediately re-arms accept.
        drop(first);
        harness.step_closed();
        assert_eq!(harness.open(), 1);
        assert!(
            harness.is_accepting(),
            "accept must re-arm when open drops from 2 to 1"
        );

        // The third connection is accepted from the backlog and fills the cap again.
        harness.step_accepted();
        assert_eq!(harness.open(), 2);
        assert!(
            !harness.is_accepting(),
            "accept must be withheld again once open returns to 2"
        );
        assert_eq!(harness.counters().accepted, 3);

        let third_reply = third.read_response();
        assert_eq!(third_reply.status, 200);
        assert_eq!(third_reply.body, b"/third");
        third.expect_closed();
        drop(third);

        // Closing the third connection re-arms accept; closing the second keeps the same pending accept.
        harness.step_closed();
        assert_eq!(harness.open(), 1);
        let armed_id = harness
            .accepting_op_id()
            .expect("accept must re-arm when open drops from 2 to 1");

        drop(second);
        harness.step_closed();
        assert_eq!(harness.open(), 0);
        assert_eq!(
            harness.accepting_op_id(),
            Some(armed_id),
            "a second close while accept is already armed must keep the existing accept"
        );

        harness.finish();
    }
}
