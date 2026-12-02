//! Keep-alive HTTP/1.1 and multiplexed HTTP/2 / HTTP/3 client connection pool.
//!
//! Plain single-owner state machine (`&mut self`): zero locks, zero atomics on hot paths, and zero
//! hidden policy. Every connection cap, idle cap, stream cap, timeout, and pending-waiter bound is
//! configured explicitly through [`PoolConfig`] and validated at construction (`ES-5`, `ES-11`).
//!
//! Structural safety guarantees:
//! - **Origin isolation ([`PoolKey`]):** Connections are bucketed strictly by
//!   `(Scheme, lowercase host, effective port, TlsProfileId, AlpnPreference)`. Two distinct
//!   authorities, ports, schemes, TLS profiles, or ALPN preferences never coalesce.
//! - **Move-only HTTP/1.1 cleanliness ([`CleanH1Conn`]):** [`ConnectionPool::release_h1`] accepts
//!   only [`CleanH1Conn`], whose sole constructor is [`H1ActiveConn::into_clean_idle`]. Any
//!   incomplete request body, incomplete response, non-keep-alive framing, read-to-close response,
//!   or unread trailing bytes in the read buffer produces [`DirtyH1Close`] instead, making
//!   accidental pooling of a tainted HTTP/1.1 socket a compile error.
//! - **Per-origin LIFO + global LRU idle eviction:** Idle HTTP/1.1 sockets live in a single
//!   [`Slab`] linked into both a per-origin LIFO stack and a global LRU [`ListHead`], keeping
//!   checkout, release, and eviction `O(1)` with zero steady-state allocation.
//! - **Least-loaded HTTP/2 and HTTP/3 multiplexing:** Each origin maintains an [`IndexedHeap`]
//!   keyed by `active_streams` so acquiring a stream picks the least-loaded healthy connection in
//!   `O(log K)` and updates heap priority in place on acquire, release, peer-limit update, and
//!   `GOAWAY` retirement.

use std::collections::{HashMap, VecDeque};
use std::error::Error;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use euhedral_data_structures::collections::{IndexedHeap, ListHead, ListLink, Slab};

use crate::message::{Authority, AuthorityError, Scheme};
use crate::piece::Piece;

/// Monotonic source of unique pool instance identities so tokens from one pool cannot be released
/// into a different pool.
static NEXT_POOL_ID: AtomicU64 = AtomicU64::new(1);

fn next_pool_id() -> u64 {
    // Relaxed: pool IDs only need uniqueness across instances, not inter-thread synchronization.
    let id = NEXT_POOL_ID.fetch_add(1, Ordering::Relaxed);
    assert!(id != 0, "ConnectionPool identity counter exhausted");
    id
}

/// Caller-assigned identity for a TLS configuration profile (trust store, client certificate,
/// ALPN, and version settings) used to isolate pooled connections across distinct TLS contexts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TlsProfileId(pub u64);

impl TlsProfileId {
    /// Creates a new TLS profile identifier.
    #[inline]
    pub const fn new(id: u64) -> Self {
        Self(id)
    }

    /// Returns the underlying `u64` identifier.
    #[inline]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

impl From<u64> for TlsProfileId {
    #[inline]
    fn from(id: u64) -> Self {
        Self(id)
    }
}

/// Protocol/ALPN preference included in [`PoolKey`] so connections negotiated under different
/// protocol preferences never share a pool bucket.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AlpnPreference {
    /// Use HTTP/1.1 only (cleartext or TLS ALPN `http/1.1`).
    Http1Only = 0,
    /// Prefer HTTP/2 over TLS ALPN, falling back to HTTP/1.1.
    #[default]
    Http2OrHttp1 = 1,
    /// Require HTTP/2 only (prior-knowledge `h2c` or TLS ALPN `h2`).
    Http2Only = 2,
    /// Require HTTP/3 over QUIC (`h3`).
    Http3Only = 3,
    /// Prefer HTTP/3 over QUIC with fallback to HTTP/2 or HTTP/1.1.
    Http3OrLower = 4,
}

impl AlpnPreference {
    /// Total number of [`AlpnPreference`] variants.
    pub const COUNT: usize = 5;

    /// Decodes an [`AlpnPreference`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Http1Only),
            1 => Some(Self::Http2OrHttp1),
            2 => Some(Self::Http2Only),
            3 => Some(Self::Http3Only),
            4 => Some(Self::Http3OrLower),
            _ => None,
        }
    }
}

/// Multiplexed transport protocol tracked in an origin's [`IndexedHeap`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MuxProtocol {
    /// HTTP/2 over TCP or TLS.
    Http2 = 0,
    /// HTTP/3 over QUIC.
    Http3 = 1,
}

impl MuxProtocol {
    /// Total number of [`MuxProtocol`] variants.
    pub const COUNT: usize = 2;

    /// Decodes a [`MuxProtocol`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Http2),
            1 => Some(Self::Http3),
            _ => None,
        }
    }
}

/// Why a [`PoolKey`] could not be constructed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolKeyError {
    /// Host was empty or contained invalid host bytes.
    InvalidHost(AuthorityError),
}

impl fmt::Display for PoolKeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidHost(err) => write!(f, "invalid pool key host: {err}"),
        }
    }
}

impl Error for PoolKeyError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidHost(err) => Some(err),
        }
    }
}

/// Strict origin isolation key for [`ConnectionPool`].
///
/// Keyed by `(scheme, host_lowercase, effective port, tls_profile, alpn_pref)`. Connections are
/// never coalesced across distinct hostnames, ports, schemes, TLS profiles, or ALPN preferences.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PoolKey {
    scheme: Scheme,
    host_lowercase: Piece,
    port: u16,
    tls_profile: TlsProfileId,
    alpn_pref: AlpnPreference,
}

impl PoolKey {
    /// Validates `host`, normalizes ASCII uppercase letters to lowercase, resolves `port` to
    /// `scheme.default_port()` when `None`, and constructs a [`PoolKey`].
    pub fn new(
        scheme: Scheme,
        host: &str,
        port: Option<u16>,
        tls_profile: TlsProfileId,
        alpn_pref: AlpnPreference,
    ) -> Result<Self, PoolKeyError> {
        // Validate host through Authority so brackets/IPv6/reg-name rules stay consistent.
        let auth = Authority::parse_bytes(host.as_bytes()).map_err(PoolKeyError::InvalidHost)?;
        if auth.port().is_some() {
            return Err(PoolKeyError::InvalidHost(AuthorityError::InvalidHost));
        }
        let effective_port = port.unwrap_or_else(|| scheme.default_port());
        Ok(Self {
            scheme,
            host_lowercase: lowercase_piece(auth.host().as_bytes()),
            port: effective_port,
            tls_profile,
            alpn_pref,
        })
    }

    /// Constructs a [`PoolKey`] directly from a validated [`Authority`] and [`Scheme`].
    pub fn from_authority(
        scheme: Scheme,
        authority: &Authority,
        tls_profile: TlsProfileId,
        alpn_pref: AlpnPreference,
    ) -> Self {
        Self {
            scheme,
            host_lowercase: lowercase_piece(authority.host().as_bytes()),
            port: authority.effective_port(scheme),
            tls_profile,
            alpn_pref,
        }
    }

    /// Returns the URI scheme.
    #[inline]
    pub const fn scheme(&self) -> Scheme {
        self.scheme
    }

    /// Returns the ASCII-lowercased host [`Piece`].
    #[inline]
    pub fn host_lowercase(&self) -> &Piece {
        &self.host_lowercase
    }

    /// Returns the ASCII-lowercased host as a `&str`.
    #[inline]
    pub fn host(&self) -> &str {
        std::str::from_utf8(self.host_lowercase.as_slice())
            .expect("PoolKey host bytes are validated ASCII")
    }

    /// Returns the effective TCP/UDP port (`80`/`443` when omitted at construction).
    #[inline]
    pub const fn port(&self) -> u16 {
        self.port
    }

    /// Returns the TLS profile identifier.
    #[inline]
    pub const fn tls_profile(&self) -> TlsProfileId {
        self.tls_profile
    }

    /// Returns the ALPN protocol preference.
    #[inline]
    pub const fn alpn_pref(&self) -> AlpnPreference {
        self.alpn_pref
    }
}

fn lowercase_piece(bytes: &[u8]) -> Piece {
    let mut lower = Vec::with_capacity(bytes.len());
    for &b in bytes {
        lower.push(b.to_ascii_lowercase());
    }
    Piece::from(lower)
}

/// Configuration for [`ConnectionPool`], validated at construction via [`PoolConfig::validate`].
///
/// Setting `max_idle_per_origin == 0` or `max_total_idle == 0` disables idle connection retention.
/// Setting `max_connections_per_origin == 0` or `max_total_connections == 0` refuses all new
/// connections cleanly without panicking. Setting `max_pending_acquires_per_origin == 0` refuses
/// waiters immediately when an origin is saturated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolConfig {
    /// Maximum idle connections retained per origin (`0` disables idle pooling).
    pub max_idle_per_origin: usize,
    /// Global cap on idle connections across all origins (`LRU` eviction on overflow; `0` disables
    /// idle pooling).
    pub max_total_idle: usize,
    /// Maximum total (active + connecting + idle) connections per origin (`0` refuses all).
    pub max_connections_per_origin: usize,
    /// Global cap on total (active + connecting + idle) connections across all origins (`0` refuses
    /// all), preventing file-descriptor exhaustion across many distinct origins.
    pub max_total_connections: usize,
    /// Maximum concurrent streams per active HTTP/2 connection (clamped to peer `SETTINGS`).
    pub max_h2_streams_per_conn: u32,
    /// Maximum concurrent streams per active HTTP/3 connection (clamped to QUIC peer credits).
    pub max_h3_streams_per_conn: u32,
    /// Idle eviction timeout. `None` keeps idle sockets until peer closes or LRU evicts.
    pub idle_timeout: Option<Duration>,
    /// Optional maximum lifetime of any pooled connection before graceful retirement.
    pub max_connection_age: Option<Duration>,
    /// Maximum queued acquire waiters per origin when saturated (`0` refuses immediately).
    pub max_pending_acquires_per_origin: usize,
}

impl Default for PoolConfig {
    fn default() -> Self {
        Self {
            max_idle_per_origin: 8,
            max_total_idle: 64,
            max_connections_per_origin: 16,
            max_total_connections: 128,
            max_h2_streams_per_conn: 100,
            max_h3_streams_per_conn: 100,
            idle_timeout: Some(Duration::from_secs(90)),
            max_connection_age: None,
            max_pending_acquires_per_origin: 64,
        }
    }
}

/// Validation failure returned by [`PoolConfig::validate`] and [`ConnectionPool::new`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolConfigError {
    /// `max_h2_streams_per_conn` must be at least `1`.
    ZeroMaxH2Streams,
    /// `max_h3_streams_per_conn` must be at least `1`.
    ZeroMaxH3Streams,
    /// `idle_timeout` was `Some(Duration::ZERO)`; set `max_idle_per_origin = 0` to disable idle
    /// pooling.
    ZeroIdleTimeout,
    /// `max_connection_age` was `Some(Duration::ZERO)`.
    ZeroMaxConnectionAge,
    /// `max_connections_per_origin` exceeded a non-zero `max_total_connections`.
    PerOriginExceedsTotalConnections { per_origin: usize, total: usize },
    /// `max_idle_per_origin` exceeded a non-zero `max_total_idle`.
    PerOriginExceedsTotalIdle { per_origin: usize, total: usize },
    /// `max_idle_per_origin` exceeded a non-zero `max_connections_per_origin`.
    IdleExceedsPerOriginConnections {
        max_idle: usize,
        max_connections: usize,
    },
    /// `max_total_idle` exceeded a non-zero `max_total_connections`.
    TotalIdleExceedsTotalConnections {
        max_total_idle: usize,
        max_total_connections: usize,
    },
}

impl fmt::Display for PoolConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ZeroMaxH2Streams => {
                f.write_str("PoolConfig.max_h2_streams_per_conn must be >= 1, got 0")
            }
            Self::ZeroMaxH3Streams => {
                f.write_str("PoolConfig.max_h3_streams_per_conn must be >= 1, got 0")
            }
            Self::ZeroIdleTimeout => {
                f.write_str("PoolConfig.idle_timeout must be non-zero when set, got 0s")
            }
            Self::ZeroMaxConnectionAge => {
                f.write_str("PoolConfig.max_connection_age must be non-zero when set, got 0s")
            }
            Self::PerOriginExceedsTotalConnections { per_origin, total } => write!(
                f,
                "PoolConfig.max_connections_per_origin ({per_origin}) exceeds max_total_connections ({total})"
            ),
            Self::PerOriginExceedsTotalIdle { per_origin, total } => write!(
                f,
                "PoolConfig.max_idle_per_origin ({per_origin}) exceeds max_total_idle ({total})"
            ),
            Self::IdleExceedsPerOriginConnections {
                max_idle,
                max_connections,
            } => write!(
                f,
                "PoolConfig.max_idle_per_origin ({max_idle}) exceeds max_connections_per_origin ({max_connections})"
            ),
            Self::TotalIdleExceedsTotalConnections {
                max_total_idle,
                max_total_connections,
            } => write!(
                f,
                "PoolConfig.max_total_idle ({max_total_idle}) exceeds max_total_connections ({max_total_connections})"
            ),
        }
    }
}

impl Error for PoolConfigError {}

impl PoolConfig {
    /// Validates all pool configuration fields and cross-field invariants.
    pub fn validate(&self) -> Result<(), PoolConfigError> {
        if self.max_h2_streams_per_conn == 0 {
            return Err(PoolConfigError::ZeroMaxH2Streams);
        }
        if self.max_h3_streams_per_conn == 0 {
            return Err(PoolConfigError::ZeroMaxH3Streams);
        }
        if self.idle_timeout == Some(Duration::ZERO) {
            return Err(PoolConfigError::ZeroIdleTimeout);
        }
        if self.max_connection_age == Some(Duration::ZERO) {
            return Err(PoolConfigError::ZeroMaxConnectionAge);
        }
        if self.max_total_connections > 0
            && self.max_connections_per_origin > self.max_total_connections
        {
            return Err(PoolConfigError::PerOriginExceedsTotalConnections {
                per_origin: self.max_connections_per_origin,
                total: self.max_total_connections,
            });
        }
        if self.max_total_idle > 0 && self.max_idle_per_origin > self.max_total_idle {
            return Err(PoolConfigError::PerOriginExceedsTotalIdle {
                per_origin: self.max_idle_per_origin,
                total: self.max_total_idle,
            });
        }
        if self.max_connections_per_origin > 0
            && self.max_idle_per_origin > self.max_connections_per_origin
        {
            return Err(PoolConfigError::IdleExceedsPerOriginConnections {
                max_idle: self.max_idle_per_origin,
                max_connections: self.max_connections_per_origin,
            });
        }
        if self.max_total_connections > 0 && self.max_total_idle > self.max_total_connections {
            return Err(PoolConfigError::TotalIdleExceedsTotalConnections {
                max_total_idle: self.max_total_idle,
                max_total_connections: self.max_total_connections,
            });
        }
        Ok(())
    }

    #[inline]
    const fn idle_pooling_disabled(&self) -> bool {
        self.max_idle_per_origin == 0 || self.max_total_idle == 0
    }

    #[inline]
    const fn connections_disabled(&self) -> bool {
        self.max_connections_per_origin == 0 || self.max_total_connections == 0
    }

    #[inline]
    const fn mux_stream_cap(&self, protocol: MuxProtocol) -> u32 {
        match protocol {
            MuxProtocol::Http2 => self.max_h2_streams_per_conn,
            MuxProtocol::Http3 => self.max_h3_streams_per_conn,
        }
    }
}

/// Reservation token representing one in-progress outbound connect slot in [`ConnectionPool`].
///
/// Consumed either by [`ConnectionPool::activate_h1`], [`ConnectionPool::activate_mux`], or
/// [`ConnectionPool::abort_connect`].
#[derive(Debug)]
pub struct ConnectPermit {
    pool_id: u64,
    origin_id: usize,
    origin_gen: u64,
}

/// Why an HTTP/1.1 connection could not be returned to the idle pool and must be closed.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DirtyH1Reason {
    /// Request body did not finish writing cleanly.
    IncompleteRequestBody = 0,
    /// Response framing did not reach exact completion (truncated or aborted).
    IncompleteResponse = 1,
    /// Response or request did not negotiate keep-alive (`Connection: close` or HTTP/1.0).
    NotKeepAlive = 2,
    /// Unexpected trailing bytes remained in the connection read buffer after response completion.
    UnreadTrailingBytes = 3,
    /// Response used read-to-close framing, which cannot be reused on a persistent socket.
    ReadToClose = 4,
    /// Transport I/O or protocol error occurred during the exchange.
    IoOrProtocolError = 5,
    /// Call was canceled before completion.
    Canceled = 6,
}

impl DirtyH1Reason {
    /// Total number of [`DirtyH1Reason`] variants.
    pub const COUNT: usize = 7;

    /// Decodes a [`DirtyH1Reason`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::IncompleteRequestBody),
            1 => Some(Self::IncompleteResponse),
            2 => Some(Self::NotKeepAlive),
            3 => Some(Self::UnreadTrailingBytes),
            4 => Some(Self::ReadToClose),
            5 => Some(Self::IoOrProtocolError),
            6 => Some(Self::Canceled),
            _ => None,
        }
    }
}

/// Exclusive active lease on an HTTP/1.1 connection.
///
/// Move-only (`!Clone`, `!Copy`). Cannot be passed directly to [`ConnectionPool::release_h1`];
/// the caller must prove exact protocol cleanliness via [`H1ActiveConn::into_clean_idle`] to
/// produce a [`CleanH1Conn`], or retire it through [`H1ActiveConn::into_dirty_close`] and
/// [`ConnectionPool::close_dirty_h1`].
#[derive(Debug)]
pub struct H1ActiveConn<T> {
    pool_id: u64,
    origin_id: usize,
    origin_gen: u64,
    created_at: Instant,
    conn: T,
}

impl<T> H1ActiveConn<T> {
    /// Borrows the underlying transport `T`.
    #[inline]
    pub fn conn(&self) -> &T {
        &self.conn
    }

    /// Mutably borrows the underlying transport `T`.
    #[inline]
    pub fn conn_mut(&mut self) -> &mut T {
        &mut self.conn
    }

    /// Returns the timestamp when this connection was first established.
    #[inline]
    pub const fn created_at(&self) -> Instant {
        self.created_at
    }

    /// Consumes this active HTTP/1.1 connection and produces a [`CleanH1Conn`] **if and only if**
    /// all four cleanliness invariants hold:
    /// 1. `req_body_done`: the request body finished writing cleanly.
    /// 2. `resp_complete`: response framing reached exact completion (`Content-Length` remaining
    ///    bytes == 0 or chunked `0\r\n\r\n` terminator consumed).
    /// 3. `keep_alive`: the exchange negotiated keep-alive.
    /// 4. `unread_buf_empty`: zero unexpected trailing bytes remain in the read buffer.
    ///
    /// If any condition is `false`, returns `Err(DirtyH1Close)` so the caller closes the socket via
    /// [`ConnectionPool::close_dirty_h1`].
    ///
    /// ```
    /// use std::time::Instant;
    /// use euhedral_net::client_engines::pool::{
    ///     AlpnPreference, ConnectionPool, H1AcquireOutcome, PoolConfig, PoolKey, TlsProfileId,
    /// };
    /// use euhedral_net::message::Scheme;
    ///
    /// let mut pool: ConnectionPool<u32> = ConnectionPool::new(PoolConfig::default()).unwrap();
    /// let key = PoolKey::new(
    ///     Scheme::Http,
    ///     "example.com",
    ///     None,
    ///     TlsProfileId::new(0),
    ///     AlpnPreference::Http1Only,
    /// )
    /// .unwrap();
    /// let now = Instant::now();
    /// let permit = match pool.acquire_h1(&key, now, |_| false, |_| {}) {
    ///     H1AcquireOutcome::ConnectNew(p) => p,
    ///     _ => unreachable!(),
    /// };
    /// let active = pool.activate_h1(permit, 7u32, now);
    /// let clean = active.into_clean_idle(true, true, true, true).unwrap();
    /// assert_eq!(pool.release_h1(clean, now), None);
    /// ```
    #[inline]
    pub fn into_clean_idle(
        self,
        req_body_done: bool,
        resp_complete: bool,
        keep_alive: bool,
        unread_buf_empty: bool,
    ) -> Result<CleanH1Conn<T>, DirtyH1Close<T>> {
        if !req_body_done {
            return Err(self.into_dirty_close(DirtyH1Reason::IncompleteRequestBody));
        }
        if !resp_complete {
            return Err(self.into_dirty_close(DirtyH1Reason::IncompleteResponse));
        }
        if !keep_alive {
            return Err(self.into_dirty_close(DirtyH1Reason::NotKeepAlive));
        }
        if !unread_buf_empty {
            return Err(self.into_dirty_close(DirtyH1Reason::UnreadTrailingBytes));
        }
        Ok(CleanH1Conn {
            pool_id: self.pool_id,
            origin_id: self.origin_id,
            origin_gen: self.origin_gen,
            created_at: self.created_at,
            conn: self.conn,
        })
    }

    /// Consumes this active HTTP/1.1 connection and marks it dirty for immediate closure through
    /// [`ConnectionPool::close_dirty_h1`].
    #[inline]
    pub fn into_dirty_close(self, reason: DirtyH1Reason) -> DirtyH1Close<T> {
        DirtyH1Close {
            pool_id: self.pool_id,
            origin_id: self.origin_id,
            origin_gen: self.origin_gen,
            reason,
            conn: self.conn,
        }
    }
}

/// Move-only proof token certifying that an HTTP/1.1 connection completed cleanly and may be
/// returned to [`ConnectionPool::release_h1`].
///
/// All fields are private and there is no public constructor outside
/// [`H1ActiveConn::into_clean_idle`].
#[derive(Debug)]
pub struct CleanH1Conn<T> {
    pool_id: u64,
    origin_id: usize,
    origin_gen: u64,
    created_at: Instant,
    conn: T,
}

impl<T> CleanH1Conn<T> {
    /// Borrows the underlying transport `T`.
    #[inline]
    pub fn conn(&self) -> &T {
        &self.conn
    }

    /// Returns the timestamp when this connection was first established.
    #[inline]
    pub const fn created_at(&self) -> Instant {
        self.created_at
    }
}

/// Move-only handle for a tainted HTTP/1.1 connection that cannot be pooled and must be retired via
/// [`ConnectionPool::close_dirty_h1`].
#[derive(Debug)]
pub struct DirtyH1Close<T> {
    pool_id: u64,
    origin_id: usize,
    origin_gen: u64,
    reason: DirtyH1Reason,
    conn: T,
}

impl<T> DirtyH1Close<T> {
    /// Returns why the connection could not be returned to the idle pool.
    #[inline]
    pub const fn reason(&self) -> DirtyH1Reason {
        self.reason
    }

    /// Borrows the underlying transport `T`.
    #[inline]
    pub fn conn(&self) -> &T {
        &self.conn
    }
}

/// Outcome of [`ConnectionPool::acquire_h1`].
#[derive(Debug)]
pub enum H1AcquireOutcome<T> {
    /// Reused a verified, non-expired, non-stale idle HTTP/1.1 connection (LIFO order).
    Reused(H1ActiveConn<T>),
    /// No idle HTTP/1.1 connection was available; a connect permit was granted within pool caps.
    ConnectNew(ConnectPermit),
    /// Per-origin or global connection cap is currently saturated by active/connecting sockets.
    AtCapacity,
    /// Pool configuration refuses connections (`max_connections_per_origin == 0` or
    /// `max_total_connections == 0`).
    Refused,
}

/// Stable identifier of a multiplexed HTTP/2 or HTTP/3 connection registered in [`ConnectionPool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MuxConnId {
    pool_id: u64,
    origin_id: usize,
    origin_gen: u64,
    slot: usize,
    conn_gen: u64,
}

/// Move-only stream lease acquired from a multiplexed HTTP/2 or HTTP/3 connection in
/// [`ConnectionPool`].
#[derive(Debug)]
pub struct MuxStreamLease {
    conn_id: MuxConnId,
}

impl MuxStreamLease {
    /// Returns the multiplexed connection identifier owning this stream slot.
    #[inline]
    pub const fn conn_id(&self) -> MuxConnId {
        self.conn_id
    }
}

/// Outcome of [`ConnectionPool::acquire_mux_stream`].
#[derive(Debug)]
pub enum MuxAcquireOutcome {
    /// Acquired a stream slot on the least-loaded healthy multiplexed connection in `O(log K)`.
    Stream(MuxStreamLease),
    /// No healthy multiplexed connection had spare stream capacity; a connect permit was granted.
    ConnectNew(ConnectPermit),
    /// Connection caps are saturated and no existing multiplexed connection has spare stream slots.
    AtCapacity,
    /// Pool configuration refuses connections (`max_connections_per_origin == 0` or
    /// `max_total_connections == 0`).
    Refused,
}

/// Token identifying a queued acquire waiter for an origin, usable with
/// [`ConnectionPool::cancel_waiter`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WaiterId {
    origin_id: usize,
    origin_gen: u64,
    seq: u64,
}

/// Error returned when an origin's pending acquire queue is full, returning the caller's `waiter`
/// untouched with zero side effects.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaiterRefused<W> {
    pub waiter: W,
}

impl<W> WaiterRefused<W> {
    /// Extracts the untouched caller waiter.
    #[inline]
    pub fn into_waiter(self) -> W {
        self.waiter
    }
}

impl<W> fmt::Display for WaiterRefused<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("origin pending acquire waiter queue is full")
    }
}

impl<W: fmt::Debug> Error for WaiterRefused<W> {}

#[derive(Debug)]
struct IdleH1Entry<T> {
    origin_id: usize,
    conn: T,
    created_at: Instant,
    idle_since: Instant,
    origin_link: ListLink,
    global_lru_link: ListLink,
}

#[derive(Debug)]
struct MuxEntry<T> {
    conn_gen: u64,
    protocol: MuxProtocol,
    conn: T,
    created_at: Instant,
    last_activity_at: Instant,
    active_streams: u32,
    peer_max_streams: u32,
    retiring: bool,
}

impl<T> MuxEntry<T> {
    #[inline]
    fn effective_cap(&self, config: &PoolConfig) -> u32 {
        config
            .mux_stream_cap(self.protocol)
            .min(self.peer_max_streams)
    }

    #[inline]
    fn is_age_expired(&self, now: Instant, max_age: Option<Duration>) -> bool {
        max_age.is_some_and(|limit| now.saturating_duration_since(self.created_at) >= limit)
    }

    #[inline]
    fn is_idle_expired(&self, now: Instant, idle_timeout: Option<Duration>) -> bool {
        self.active_streams == 0
            && idle_timeout
                .is_some_and(|limit| now.saturating_duration_since(self.last_activity_at) >= limit)
    }
}

#[derive(Debug)]
struct OriginState<T, W> {
    key: PoolKey,
    generation: u64,
    /// Per-origin LIFO stack of idle H1 sockets (indices into `ConnectionPool::idle_slab`).
    idle_h1: ListHead,
    /// Per-origin slab of multiplexed H2/H3 connections.
    mux_slab: Slab<MuxEntry<T>>,
    /// Min-heap of eligible (non-retiring, under stream cap) mux slots keyed by `active_streams`.
    mux_heap: IndexedHeap<u32>,
    /// Bounded FIFO of pending acquire waiters.
    waiters: VecDeque<(u64, W)>,
    active_h1_conns: usize,
    connecting_conns: usize,
    /// `idle_h1.len() + active_h1_conns + mux_slab.len() + connecting_conns`.
    total_conns: usize,
}

impl<T, W> OriginState<T, W> {
    fn new(key: PoolKey, generation: u64) -> Self {
        Self {
            key,
            generation,
            idle_h1: ListHead::new(),
            mux_slab: Slab::new(),
            mux_heap: IndexedHeap::new(),
            waiters: VecDeque::new(),
            active_h1_conns: 0,
            connecting_conns: 0,
            total_conns: 0,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.total_conns == 0 && self.waiters.is_empty()
    }
}

/// Single-owner HTTP/1.1, HTTP/2, and HTTP/3 client connection pool.
///
/// Generic over transport handle `T` and optional pending-waiter payload `W` (defaulting to `()`).
#[derive(Debug)]
pub struct ConnectionPool<T, W = ()> {
    pool_id: u64,
    config: PoolConfig,
    origin_index: HashMap<PoolKey, usize>,
    origins: Slab<OriginState<T, W>>,
    idle_slab: Slab<IdleH1Entry<T>>,
    /// Global LRU list of all idle H1 entries across origins (front = oldest/LRU, back = newest).
    global_lru: ListHead,
    total_conns: usize,
    next_gen: u64,
}

impl<T, W> ConnectionPool<T, W> {
    /// Validates `config` and constructs a new empty [`ConnectionPool`].
    pub fn new(config: PoolConfig) -> Result<Self, PoolConfigError> {
        config.validate()?;
        let idle_cap = if config.idle_pooling_disabled() {
            0
        } else {
            config.max_total_idle
        };
        Ok(Self {
            pool_id: next_pool_id(),
            config,
            origin_index: HashMap::new(),
            origins: Slab::new(),
            idle_slab: Slab::with_capacity(idle_cap),
            global_lru: ListHead::new(),
            total_conns: 0,
            next_gen: 1,
        })
    }

    /// Returns the immutable pool configuration.
    #[inline]
    pub const fn config(&self) -> &PoolConfig {
        &self.config
    }

    /// Returns the total number of tracked connections across all origins (active + connecting +
    /// idle H1 + multiplexed H2/H3).
    #[inline]
    pub const fn total_connections(&self) -> usize {
        self.total_conns
    }

    /// Returns the total number of idle HTTP/1.1 connections across all origins.
    #[inline]
    pub const fn total_idle_h1(&self) -> usize {
        self.global_lru.len()
    }

    /// Returns the total number of connections tracked for `key`.
    #[inline]
    pub fn origin_connections(&self, key: &PoolKey) -> usize {
        self.origin_index
            .get(key)
            .and_then(|&id| self.origins.get(id))
            .map_or(0, |o| o.total_conns)
    }

    /// Returns the number of idle HTTP/1.1 connections retained for `key`.
    #[inline]
    pub fn origin_idle_h1(&self, key: &PoolKey) -> usize {
        self.origin_index
            .get(key)
            .and_then(|&id| self.origins.get(id))
            .map_or(0, |o| o.idle_h1.len())
    }

    /// Returns the number of live (active or retiring) multiplexed H2/H3 connections for `key`.
    #[inline]
    pub fn origin_mux_connections(&self, key: &PoolKey) -> usize {
        self.origin_index
            .get(key)
            .and_then(|&id| self.origins.get(id))
            .map_or(0, |o| o.mux_slab.len())
    }

    /// Returns the number of currently queued pending acquire waiters for `key`.
    #[inline]
    pub fn pending_waiters(&self, key: &PoolKey) -> usize {
        self.origin_index
            .get(key)
            .and_then(|&id| self.origins.get(id))
            .map_or(0, |o| o.waiters.len())
    }

    /// Acquires an HTTP/1.1 connection for `key` (LIFO idle reuse) or grants a [`ConnectPermit`]
    /// to establish a fresh connection.
    ///
    /// Expired idle sockets (`idle_timeout` or `max_connection_age`) and sockets where `is_stale`
    /// returns `true` are evicted and handed to `on_evict` for closure without consuming a caller
    /// retry attempt.
    pub fn acquire_h1(
        &mut self,
        key: &PoolKey,
        now: Instant,
        mut is_stale: impl FnMut(&T) -> bool,
        mut on_evict: impl FnMut(T),
    ) -> H1AcquireOutcome<T> {
        if self.config.connections_disabled() {
            return H1AcquireOutcome::Refused;
        }

        if let Some(&origin_id) = self.origin_index.get(key) {
            loop {
                let slot = self.origins[origin_id]
                    .idle_h1
                    .pop_front(&mut self.idle_slab, |e| &mut e.origin_link);
                let Some(slot) = slot else {
                    break;
                };
                let unlinked = self
                    .global_lru
                    .unlink(&mut self.idle_slab, slot, |e| &mut e.global_lru_link);
                debug_assert!(unlinked, "idle H1 entry must be linked in global_lru");
                let entry = self
                    .idle_slab
                    .remove(slot)
                    .expect("idle H1 slot must exist in slab");

                let idle_expired = self
                    .config
                    .idle_timeout
                    .is_some_and(|limit| now.saturating_duration_since(entry.idle_since) >= limit);
                let age_expired = self
                    .config
                    .max_connection_age
                    .is_some_and(|limit| now.saturating_duration_since(entry.created_at) >= limit);
                if idle_expired || age_expired || is_stale(&entry.conn) {
                    self.origins[origin_id].total_conns -= 1;
                    self.total_conns -= 1;
                    on_evict(entry.conn);
                    continue;
                }

                let origin = &mut self.origins[origin_id];
                origin.active_h1_conns += 1;
                return H1AcquireOutcome::Reused(H1ActiveConn {
                    pool_id: self.pool_id,
                    origin_id,
                    origin_gen: origin.generation,
                    created_at: entry.created_at,
                    conn: entry.conn,
                });
            }
            self.cleanup_origin_if_empty(origin_id);
        }

        match self.try_reserve_connect(key, &mut on_evict) {
            Some(permit) => H1AcquireOutcome::ConnectNew(permit),
            None => H1AcquireOutcome::AtCapacity,
        }
    }

    /// Converts a [`ConnectPermit`] into an exclusive [`H1ActiveConn`] once the transport handshake
    /// completes.
    ///
    /// # Panics
    ///
    /// Panics if `permit` was not issued by this pool or refers to a stale origin generation.
    pub fn activate_h1(&mut self, permit: ConnectPermit, conn: T, now: Instant) -> H1ActiveConn<T> {
        self.assert_valid_permit(&permit);
        let origin = &mut self.origins[permit.origin_id];
        debug_assert!(origin.connecting_conns > 0);
        origin.connecting_conns -= 1;
        origin.active_h1_conns += 1;
        H1ActiveConn {
            pool_id: self.pool_id,
            origin_id: permit.origin_id,
            origin_gen: permit.origin_gen,
            created_at: now,
            conn,
        }
    }

    /// Releases a [`ConnectPermit`] back to the pool when an outbound connect fails or is canceled.
    ///
    /// # Panics
    ///
    /// Panics if `permit` was not issued by this pool or refers to a stale origin generation.
    pub fn abort_connect(&mut self, permit: ConnectPermit) {
        self.assert_valid_permit(&permit);
        let origin = &mut self.origins[permit.origin_id];
        debug_assert!(origin.connecting_conns > 0);
        origin.connecting_conns -= 1;
        origin.total_conns -= 1;
        self.total_conns -= 1;
        self.cleanup_origin_if_empty(permit.origin_id);
    }

    /// Returns a verified [`CleanH1Conn`] to the idle pool (per-origin LIFO stack + global LRU).
    ///
    /// Accepts **only** [`CleanH1Conn`], preventing tainted HTTP/1.1 sockets from entering the pool
    /// at compile time:
    ///
    /// ```compile_fail
    /// use std::time::Instant;
    /// use euhedral_net::client_engines::pool::{
    ///     AlpnPreference, ConnectionPool, H1AcquireOutcome, PoolConfig, PoolKey, TlsProfileId,
    /// };
    /// use euhedral_net::message::Scheme;
    ///
    /// let mut pool: ConnectionPool<u32> = ConnectionPool::new(PoolConfig::default()).unwrap();
    /// let key = PoolKey::new(
    ///     Scheme::Http,
    ///     "example.com",
    ///     None,
    ///     TlsProfileId::new(0),
    ///     AlpnPreference::Http1Only,
    /// )
    /// .unwrap();
    /// let now = Instant::now();
    /// let permit = match pool.acquire_h1(&key, now, |_| false, |_| {}) {
    ///     H1AcquireOutcome::ConnectNew(p) => p,
    ///     _ => unreachable!(),
    /// };
    /// let active = pool.activate_h1(permit, 7u32, now);
    /// // Compile error: `release_h1` requires `CleanH1Conn<T>`, not `H1ActiveConn<T>`.
    /// let _ = pool.release_h1(active, now);
    /// ```
    ///
    /// Returns `Some(evicted_conn)` if either the returned socket itself could not be pooled (idle
    /// pooling disabled or `max_connection_age` reached) or an older idle socket was evicted to
    /// enforce `max_idle_per_origin` or `max_total_idle`.
    ///
    /// # Panics
    ///
    /// Panics if `conn` did not originate from this pool.
    pub fn release_h1(&mut self, conn: CleanH1Conn<T>, now: Instant) -> Option<T> {
        assert_eq!(
            conn.pool_id, self.pool_id,
            "CleanH1Conn released into a different ConnectionPool"
        );
        let origin_id = conn.origin_id;
        {
            let origin = self
                .origins
                .get_mut(origin_id)
                .expect("origin must remain live while CleanH1Conn is held");
            assert_eq!(origin.generation, conn.origin_gen, "stale CleanH1Conn");
            debug_assert!(origin.active_h1_conns > 0);
            origin.active_h1_conns -= 1;
        }

        let age_expired = self
            .config
            .max_connection_age
            .is_some_and(|limit| now.saturating_duration_since(conn.created_at) >= limit);
        if self.config.idle_pooling_disabled() || age_expired {
            self.origins[origin_id].total_conns -= 1;
            self.total_conns -= 1;
            self.cleanup_origin_if_empty(origin_id);
            return Some(conn.conn);
        }

        let evicted = if self.origins[origin_id].idle_h1.len() >= self.config.max_idle_per_origin {
            // Evict the oldest idle socket of this origin (LIFO tail) to keep the fresher socket.
            let old_slot = self.origins[origin_id]
                .idle_h1
                .pop_back(&mut self.idle_slab, |e| &mut e.origin_link)
                .expect("non-empty origin idle_h1 must have a back slot");
            let unlinked = self
                .global_lru
                .unlink(&mut self.idle_slab, old_slot, |e| &mut e.global_lru_link);
            debug_assert!(unlinked, "origin idle slot must be in global_lru");
            let removed = self
                .idle_slab
                .remove(old_slot)
                .expect("evicted idle slot must exist");
            self.origins[origin_id].total_conns -= 1;
            self.total_conns -= 1;
            Some(removed.conn)
        } else if self.global_lru.len() >= self.config.max_total_idle {
            // Evict the global least-recently-used idle socket across all origins.
            self.evict_one_global_lru_h1()
        } else {
            None
        };

        let slot = self.idle_slab.insert(IdleH1Entry {
            origin_id,
            conn: conn.conn,
            created_at: conn.created_at,
            idle_since: now,
            origin_link: ListLink::new(),
            global_lru_link: ListLink::new(),
        });
        let pushed_origin =
            self.origins[origin_id]
                .idle_h1
                .push_front(&mut self.idle_slab, slot, |e| &mut e.origin_link);
        debug_assert!(pushed_origin, "fresh idle slot must push to origin LIFO");
        let pushed_global = self
            .global_lru
            .push_back(&mut self.idle_slab, slot, |e| &mut e.global_lru_link);
        debug_assert!(pushed_global, "fresh idle slot must push to global LRU");

        evicted
    }

    /// Retires a dirty HTTP/1.1 connection without returning it to the idle pool, decrementing pool
    /// counts and returning the underlying transport `T` so the caller can close it cleanly.
    ///
    /// # Panics
    ///
    /// Panics if `dirty` did not originate from this pool.
    pub fn close_dirty_h1(&mut self, dirty: DirtyH1Close<T>) -> T {
        assert_eq!(
            dirty.pool_id, self.pool_id,
            "DirtyH1Close retired into a different ConnectionPool"
        );
        let origin_id = dirty.origin_id;
        let origin = self
            .origins
            .get_mut(origin_id)
            .expect("origin must remain live while DirtyH1Close is held");
        assert_eq!(origin.generation, dirty.origin_gen, "stale DirtyH1Close");
        debug_assert!(origin.active_h1_conns > 0);
        origin.active_h1_conns -= 1;
        origin.total_conns -= 1;
        self.total_conns -= 1;
        self.cleanup_origin_if_empty(origin_id);
        dirty.conn
    }

    /// Explicitly scans and evicts stale idle HTTP/1.1 sockets for `key`, passing each evicted
    /// socket to `on_evict` and returning the count evicted.
    pub fn evict_stale_h1(
        &mut self,
        key: &PoolKey,
        mut is_stale: impl FnMut(&T) -> bool,
        mut on_evict: impl FnMut(T),
    ) -> usize {
        let Some(&origin_id) = self.origin_index.get(key) else {
            return 0;
        };
        let mut evicted = 0usize;
        let mut cursor = self.origins[origin_id].idle_h1.front();
        while let Some(slot) = cursor {
            let next = self.idle_slab[slot].origin_link.next();
            if is_stale(&self.idle_slab[slot].conn) {
                let removed = self.remove_idle_h1_slot(slot);
                on_evict(removed);
                evicted += 1;
            }
            cursor = next;
        }
        self.cleanup_origin_if_empty(origin_id);
        evicted
    }

    /// Acquires a stream slot on the least-loaded healthy multiplexed (HTTP/2 or HTTP/3) connection
    /// for `key` in `O(log K)`, or grants a [`ConnectPermit`] to open a new connection.
    ///
    /// Connections that exceeded `idle_timeout` (when idle) or `max_connection_age` are retired or
    /// evicted via `on_evict` before selecting a healthy connection.
    pub fn acquire_mux_stream(
        &mut self,
        key: &PoolKey,
        now: Instant,
        mut on_evict: impl FnMut(T),
    ) -> MuxAcquireOutcome {
        if self.config.connections_disabled() {
            return MuxAcquireOutcome::Refused;
        }

        if let Some(&origin_id) = self.origin_index.get(key) {
            let max_age = self.config.max_connection_age;
            let idle_timeout = self.config.idle_timeout;
            while let Some((slot, _)) = self.origins[origin_id].mux_heap.peek() {
                let (age_expired, idle_expired, active_streams, effective_cap, conn_gen) = {
                    let entry = &self.origins[origin_id].mux_slab[slot];
                    (
                        entry.is_age_expired(now, max_age),
                        entry.is_idle_expired(now, idle_timeout),
                        entry.active_streams,
                        entry.effective_cap(&self.config),
                        entry.conn_gen,
                    )
                };

                if age_expired || idle_expired {
                    let origin = &mut self.origins[origin_id];
                    let _ = origin.mux_heap.remove(slot);
                    origin.mux_slab[slot].retiring = true;
                    if active_streams == 0 {
                        let entry = origin
                            .mux_slab
                            .remove(slot)
                            .expect("expired mux slot must exist");
                        origin.total_conns -= 1;
                        self.total_conns -= 1;
                        on_evict(entry.conn);
                    }
                    continue;
                }

                let origin = &mut self.origins[origin_id];
                let entry = &mut origin.mux_slab[slot];
                let next_streams = entry.active_streams.saturating_add(1);
                entry.active_streams = next_streams;
                entry.last_activity_at = now;
                if next_streams < effective_cap {
                    let updated = origin.mux_heap.update(slot, next_streams);
                    debug_assert!(updated.is_ok(), "peeked mux slot must exist in heap");
                } else {
                    let _ = origin.mux_heap.remove(slot);
                }

                return MuxAcquireOutcome::Stream(MuxStreamLease {
                    conn_id: MuxConnId {
                        pool_id: self.pool_id,
                        origin_id,
                        origin_gen: origin.generation,
                        slot,
                        conn_gen,
                    },
                });
            }
            self.cleanup_origin_if_empty(origin_id);
        }

        match self.try_reserve_connect(key, &mut on_evict) {
            Some(permit) => MuxAcquireOutcome::ConnectNew(permit),
            None => MuxAcquireOutcome::AtCapacity,
        }
    }

    /// Converts a [`ConnectPermit`] into an active multiplexed HTTP/2 or HTTP/3 connection in the
    /// origin's [`IndexedHeap`], returning its [`MuxConnId`].
    ///
    /// # Panics
    ///
    /// Panics if `permit` was not issued by this pool or refers to a stale origin generation.
    pub fn activate_mux(
        &mut self,
        permit: ConnectPermit,
        protocol: MuxProtocol,
        conn: T,
        peer_max_streams: u32,
        now: Instant,
    ) -> MuxConnId {
        self.assert_valid_permit(&permit);
        let conn_gen = self.alloc_gen();
        let origin = &mut self.origins[permit.origin_id];
        debug_assert!(origin.connecting_conns > 0);
        origin.connecting_conns -= 1;

        let entry = MuxEntry {
            conn_gen,
            protocol,
            conn,
            created_at: now,
            last_activity_at: now,
            active_streams: 0,
            peer_max_streams,
            retiring: false,
        };
        let effective_cap = entry.effective_cap(&self.config);
        let slot = origin.mux_slab.insert(entry);
        if effective_cap > 0 {
            let pushed = origin.mux_heap.push(slot, 0);
            debug_assert!(pushed.is_ok(), "fresh mux slot must not already be in heap");
        }

        MuxConnId {
            pool_id: self.pool_id,
            origin_id: permit.origin_id,
            origin_gen: permit.origin_gen,
            slot,
            conn_gen,
        }
    }

    /// Releases a [`MuxStreamLease`] after its HTTP/2 or HTTP/3 stream finishes, updating heap
    /// priority in place.
    ///
    /// Returns `Some(conn)` if the connection is retiring (e.g. `GOAWAY` or `max_connection_age`)
    /// or idle pooling is disabled and this was its last active stream.
    ///
    /// # Panics
    ///
    /// Panics if `lease` did not originate from this pool or refers to an unknown connection.
    pub fn release_mux_stream(&mut self, lease: MuxStreamLease, now: Instant) -> Option<T> {
        let id = lease.conn_id;
        assert_eq!(
            id.pool_id, self.pool_id,
            "MuxStreamLease released into a different ConnectionPool"
        );
        let max_age = self.config.max_connection_age;
        let idle_disabled = self.config.idle_pooling_disabled();
        let config = self.config;

        let origin = self
            .origins
            .get_mut(id.origin_id)
            .expect("origin must remain live while MuxStreamLease is held");
        assert_eq!(origin.generation, id.origin_gen, "stale MuxStreamLease");
        let entry = origin
            .mux_slab
            .get_mut(id.slot)
            .expect("mux connection must remain live while MuxStreamLease is held");
        assert_eq!(entry.conn_gen, id.conn_gen, "stale MuxStreamLease");
        debug_assert!(entry.active_streams > 0);
        entry.active_streams -= 1;
        entry.last_activity_at = now;

        if entry.is_age_expired(now, max_age) {
            entry.retiring = true;
            let _ = origin.mux_heap.remove(id.slot);
        }

        let should_close = (entry.retiring && entry.active_streams == 0)
            || (idle_disabled && entry.active_streams == 0);
        if should_close {
            let _ = origin.mux_heap.remove(id.slot);
            let removed = origin
                .mux_slab
                .remove(id.slot)
                .expect("validated mux slot must exist");
            origin.total_conns -= 1;
            self.total_conns -= 1;
            self.cleanup_origin_if_empty(id.origin_id);
            return Some(removed.conn);
        }

        if !entry.retiring {
            let effective_cap = entry.effective_cap(&config);
            if entry.active_streams < effective_cap {
                let _ = origin.mux_heap.set(id.slot, entry.active_streams);
            } else {
                let _ = origin.mux_heap.remove(id.slot);
            }
        }
        None
    }

    /// Marks a multiplexed connection as retiring (for example upon receiving HTTP/2 or HTTP/3
    /// `GOAWAY`), immediately removing it from the acquisition heap so no new streams select it.
    ///
    /// If zero streams are active on the connection, it is removed and returned immediately for
    /// closure; otherwise it stays tracked until its last active stream calls
    /// [`ConnectionPool::release_mux_stream`].
    pub fn retire_mux(&mut self, conn_id: MuxConnId) -> Option<T> {
        if conn_id.pool_id != self.pool_id {
            return None;
        }
        let origin = self.origins.get_mut(conn_id.origin_id)?;
        if origin.generation != conn_id.origin_gen {
            return None;
        }
        let entry = origin.mux_slab.get_mut(conn_id.slot)?;
        if entry.conn_gen != conn_id.conn_gen {
            return None;
        }

        entry.retiring = true;
        let _ = origin.mux_heap.remove(conn_id.slot);
        if entry.active_streams == 0 {
            let removed = origin
                .mux_slab
                .remove(conn_id.slot)
                .expect("validated mux slot must exist");
            origin.total_conns -= 1;
            self.total_conns -= 1;
            self.cleanup_origin_if_empty(conn_id.origin_id);
            return Some(removed.conn);
        }
        None
    }

    /// Updates the peer-advertised concurrent stream limit (HTTP/2 `SETTINGS_MAX_CONCURRENT_STREAMS`
    /// or QUIC stream credits) for `conn_id`, adjusting heap membership in place.
    ///
    /// Returns `true` if `conn_id` is live, `false` if stale or already closed.
    pub fn update_mux_peer_max_streams(
        &mut self,
        conn_id: MuxConnId,
        peer_max_streams: u32,
    ) -> bool {
        if conn_id.pool_id != self.pool_id {
            return false;
        }
        let config = self.config;
        let Some(origin) = self.origins.get_mut(conn_id.origin_id) else {
            return false;
        };
        if origin.generation != conn_id.origin_gen {
            return false;
        }
        let Some(entry) = origin.mux_slab.get_mut(conn_id.slot) else {
            return false;
        };
        if entry.conn_gen != conn_id.conn_gen {
            return false;
        }

        entry.peer_max_streams = peer_max_streams;
        if !entry.retiring {
            let effective_cap = entry.effective_cap(&config);
            if entry.active_streams < effective_cap {
                let _ = origin.mux_heap.set(conn_id.slot, entry.active_streams);
            } else {
                let _ = origin.mux_heap.remove(conn_id.slot);
            }
        }
        true
    }

    /// Borrows the transport handle for a live multiplexed connection.
    #[inline]
    pub fn mux_conn(&self, conn_id: MuxConnId) -> Option<&T> {
        self.get_mux_entry(conn_id).map(|e| &e.conn)
    }

    /// Mutably borrows the transport handle for a live multiplexed connection.
    #[inline]
    pub fn mux_conn_mut(&mut self, conn_id: MuxConnId) -> Option<&mut T> {
        self.get_mux_entry_mut(conn_id).map(|e| &mut e.conn)
    }

    /// Returns the active stream count on `conn_id`, or `None` if closed/stale.
    #[inline]
    pub fn mux_active_streams(&self, conn_id: MuxConnId) -> Option<u32> {
        self.get_mux_entry(conn_id).map(|e| e.active_streams)
    }

    /// Returns whether `conn_id` is marked retiring, or `None` if closed/stale.
    #[inline]
    pub fn mux_is_retiring(&self, conn_id: MuxConnId) -> Option<bool> {
        self.get_mux_entry(conn_id).map(|e| e.retiring)
    }

    /// Sweeps idle and max-age expirations across all origins at virtual timestamp `now`, passing
    /// every evicted transport handle to `on_evict` and returning the number of closed connections.
    ///
    /// Active multiplexed connections that exceed `max_connection_age` are marked retiring (removed
    /// from the acquisition heap) and closed once their in-flight streams finish.
    pub fn evict_expired(&mut self, now: Instant, mut on_evict: impl FnMut(T)) -> usize {
        let idle_timeout = self.config.idle_timeout;
        let max_age = self.config.max_connection_age;
        if idle_timeout.is_none() && max_age.is_none() {
            return 0;
        }

        let mut evicted = 0usize;

        // 1. Sweep global idle H1 list.
        let mut cursor = self.global_lru.front();
        while let Some(slot) = cursor {
            let next = self.idle_slab[slot].global_lru_link.next();
            let entry = &self.idle_slab[slot];
            let idle_expired = idle_timeout
                .is_some_and(|limit| now.saturating_duration_since(entry.idle_since) >= limit);
            let age_expired = max_age
                .is_some_and(|limit| now.saturating_duration_since(entry.created_at) >= limit);
            if idle_expired || age_expired {
                let origin_id = entry.origin_id;
                let conn = self.remove_idle_h1_slot(slot);
                on_evict(conn);
                evicted += 1;
                self.cleanup_origin_if_empty(origin_id);
            }
            cursor = next;
        }

        // 2. Sweep multiplexed H2/H3 connections across origins.
        let origin_ids: Vec<usize> = self.origins.iter().map(|(id, _)| id).collect();
        for origin_id in origin_ids {
            if !self.origins.contains(origin_id) {
                continue;
            }
            let expired_slots: Vec<(usize, bool)> = self.origins[origin_id]
                .mux_slab
                .iter()
                .filter_map(|(slot, entry)| {
                    let age_expired = entry.is_age_expired(now, max_age);
                    let idle_expired = entry.is_idle_expired(now, idle_timeout);
                    if age_expired || idle_expired {
                        Some((slot, entry.active_streams == 0))
                    } else {
                        None
                    }
                })
                .collect();

            for (slot, can_close_now) in expired_slots {
                let origin = &mut self.origins[origin_id];
                let _ = origin.mux_heap.remove(slot);
                if can_close_now {
                    if let Some(removed) = origin.mux_slab.remove(slot) {
                        origin.total_conns -= 1;
                        self.total_conns -= 1;
                        on_evict(removed.conn);
                        evicted += 1;
                    }
                } else if let Some(entry) = origin.mux_slab.get_mut(slot) {
                    entry.retiring = true;
                }
            }
            self.cleanup_origin_if_empty(origin_id);
        }

        evicted
    }

    /// Enqueues a pending acquire waiter for `key` within `max_pending_acquires_per_origin`.
    ///
    /// Refuses with `Err(WaiterRefused { waiter })` (returning `waiter` untouched with zero side
    /// effects) if `max_pending_acquires_per_origin == 0` or the origin's queue is full.
    pub fn enqueue_waiter(
        &mut self,
        key: &PoolKey,
        waiter: W,
    ) -> Result<WaiterId, WaiterRefused<W>> {
        if self.config.max_pending_acquires_per_origin == 0 {
            return Err(WaiterRefused { waiter });
        }
        if let Some(&origin_id) = self.origin_index.get(key)
            && self.origins[origin_id].waiters.len() >= self.config.max_pending_acquires_per_origin
        {
            return Err(WaiterRefused { waiter });
        }

        let origin_id = self.get_or_create_origin(key);
        let seq = self.alloc_gen();
        let origin = &mut self.origins[origin_id];
        origin.waiters.push_back((seq, waiter));
        Ok(WaiterId {
            origin_id,
            origin_gen: origin.generation,
            seq,
        })
    }

    /// Pops the next queued acquire waiter for `key` in FIFO order, or returns `None` if empty.
    pub fn pop_next_waiter(&mut self, key: &PoolKey) -> Option<W> {
        let &origin_id = self.origin_index.get(key)?;
        let popped = self.origins[origin_id].waiters.pop_front().map(|(_, w)| w);
        self.cleanup_origin_if_empty(origin_id);
        popped
    }

    /// Removes and returns a specific queued waiter identified by `waiter_id`, or `None` if already
    /// popped or canceled.
    pub fn cancel_waiter(&mut self, waiter_id: WaiterId) -> Option<W> {
        let origin = self.origins.get_mut(waiter_id.origin_id)?;
        if origin.generation != waiter_id.origin_gen {
            return None;
        }
        let pos = origin
            .waiters
            .iter()
            .position(|(seq, _)| *seq == waiter_id.seq)?;
        let (_, waiter) = origin.waiters.remove(pos)?;
        self.cleanup_origin_if_empty(waiter_id.origin_id);
        Some(waiter)
    }

    fn try_reserve_connect(
        &mut self,
        key: &PoolKey,
        on_evict: &mut impl FnMut(T),
    ) -> Option<ConnectPermit> {
        if let Some(&origin_id) = self.origin_index.get(key)
            && self.origins[origin_id].total_conns >= self.config.max_connections_per_origin
        {
            // Try freeing an idle H1 socket, then an idle mux connection on this origin.
            if let Some(evicted) = self.evict_one_origin_idle_h1(origin_id) {
                on_evict(evicted);
            } else {
                let evicted = self.evict_one_origin_idle_mux(origin_id)?;
                on_evict(evicted);
            }
        }

        if self.total_conns >= self.config.max_total_connections {
            if let Some(evicted) = self.evict_one_global_lru_h1() {
                on_evict(evicted);
            } else {
                let evicted = self.evict_one_idle_mux_conn()?;
                on_evict(evicted);
            }
        }

        let origin_id = self.get_or_create_origin(key);
        let origin = &mut self.origins[origin_id];
        if origin.total_conns >= self.config.max_connections_per_origin {
            self.cleanup_origin_if_empty(origin_id);
            return None;
        }
        origin.connecting_conns += 1;
        origin.total_conns += 1;
        self.total_conns += 1;
        Some(ConnectPermit {
            pool_id: self.pool_id,
            origin_id,
            origin_gen: origin.generation,
        })
    }

    fn get_or_create_origin(&mut self, key: &PoolKey) -> usize {
        if let Some(&origin_id) = self.origin_index.get(key) {
            return origin_id;
        }
        let generation = self.alloc_gen();
        let origin_id = self
            .origins
            .insert(OriginState::new(key.clone(), generation));
        self.origin_index.insert(key.clone(), origin_id);
        origin_id
    }

    fn cleanup_origin_if_empty(&mut self, origin_id: usize) {
        let should_remove = self
            .origins
            .get(origin_id)
            .is_some_and(OriginState::is_empty);
        if should_remove && let Some(removed) = self.origins.remove(origin_id) {
            let _ = self.origin_index.remove(&removed.key);
        }
    }

    fn remove_idle_h1_slot(&mut self, slot: usize) -> T {
        let origin_id = self.idle_slab[slot].origin_id;
        let unlinked_origin =
            self.origins[origin_id]
                .idle_h1
                .unlink(&mut self.idle_slab, slot, |e| &mut e.origin_link);
        debug_assert!(unlinked_origin, "idle slot must unlink from origin list");
        let unlinked_global = self
            .global_lru
            .unlink(&mut self.idle_slab, slot, |e| &mut e.global_lru_link);
        debug_assert!(unlinked_global, "idle slot must unlink from global LRU");
        let removed = self
            .idle_slab
            .remove(slot)
            .expect("idle slot must exist in slab");
        self.origins[origin_id].total_conns -= 1;
        self.total_conns -= 1;
        removed.conn
    }

    fn evict_one_global_lru_h1(&mut self) -> Option<T> {
        let slot = self.global_lru.front()?;
        let origin_id = self.idle_slab[slot].origin_id;
        let conn = self.remove_idle_h1_slot(slot);
        self.cleanup_origin_if_empty(origin_id);
        Some(conn)
    }

    fn evict_one_origin_idle_h1(&mut self, origin_id: usize) -> Option<T> {
        let slot = self.origins.get(origin_id)?.idle_h1.back()?;
        Some(self.remove_idle_h1_slot(slot))
    }

    fn evict_one_origin_idle_mux(&mut self, origin_id: usize) -> Option<T> {
        let origin = self.origins.get_mut(origin_id)?;
        let mut victim: Option<(usize, Instant)> = None;
        for (slot, entry) in origin.mux_slab.iter() {
            if entry.active_streams == 0 {
                let replace = match victim {
                    None => true,
                    Some((_, oldest)) => entry.last_activity_at < oldest,
                };
                if replace {
                    victim = Some((slot, entry.last_activity_at));
                }
            }
        }
        let (slot, _) = victim?;
        let _ = origin.mux_heap.remove(slot);
        let removed = origin
            .mux_slab
            .remove(slot)
            .expect("selected idle mux slot must exist");
        origin.total_conns -= 1;
        self.total_conns -= 1;
        self.cleanup_origin_if_empty(origin_id);
        Some(removed.conn)
    }

    fn evict_one_idle_mux_conn(&mut self) -> Option<T> {
        let mut victim: Option<(usize, usize, Instant)> = None;
        for (origin_id, origin) in self.origins.iter() {
            for (slot, entry) in origin.mux_slab.iter() {
                if entry.active_streams == 0 {
                    let replace = match victim {
                        None => true,
                        Some((_, _, oldest)) => entry.last_activity_at < oldest,
                    };
                    if replace {
                        victim = Some((origin_id, slot, entry.last_activity_at));
                    }
                }
            }
        }
        let (origin_id, slot, _) = victim?;
        let origin = &mut self.origins[origin_id];
        let _ = origin.mux_heap.remove(slot);
        let removed = origin
            .mux_slab
            .remove(slot)
            .expect("selected idle mux slot must exist");
        origin.total_conns -= 1;
        self.total_conns -= 1;
        self.cleanup_origin_if_empty(origin_id);
        Some(removed.conn)
    }

    fn get_mux_entry(&self, conn_id: MuxConnId) -> Option<&MuxEntry<T>> {
        if conn_id.pool_id != self.pool_id {
            return None;
        }
        let origin = self.origins.get(conn_id.origin_id)?;
        if origin.generation != conn_id.origin_gen {
            return None;
        }
        let entry = origin.mux_slab.get(conn_id.slot)?;
        if entry.conn_gen != conn_id.conn_gen {
            return None;
        }
        Some(entry)
    }

    fn get_mux_entry_mut(&mut self, conn_id: MuxConnId) -> Option<&mut MuxEntry<T>> {
        if conn_id.pool_id != self.pool_id {
            return None;
        }
        let origin = self.origins.get_mut(conn_id.origin_id)?;
        if origin.generation != conn_id.origin_gen {
            return None;
        }
        let entry = origin.mux_slab.get_mut(conn_id.slot)?;
        if entry.conn_gen != conn_id.conn_gen {
            return None;
        }
        Some(entry)
    }

    fn assert_valid_permit(&self, permit: &ConnectPermit) {
        assert_eq!(
            permit.pool_id, self.pool_id,
            "ConnectPermit used with a different ConnectionPool"
        );
        let origin = self
            .origins
            .get(permit.origin_id)
            .expect("origin must remain live while ConnectPermit is held");
        assert_eq!(
            origin.generation, permit.origin_gen,
            "stale ConnectPermit generation"
        );
    }

    #[inline]
    fn alloc_gen(&mut self) -> u64 {
        let g = self.next_gen;
        self.next_gen = self.next_gen.wrapping_add(1).max(1);
        g
    }
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use crate::message::{Authority, Scheme};

    use super::{
        AlpnPreference, ConnectionPool, DirtyH1Reason, H1AcquireOutcome, MuxAcquireOutcome,
        MuxProtocol, PoolConfig, PoolConfigError, PoolKey, TlsProfileId, WaiterRefused,
    };

    fn key(
        scheme: Scheme,
        host: &str,
        port: Option<u16>,
        tls: u64,
        alpn: AlpnPreference,
    ) -> PoolKey {
        PoolKey::new(scheme, host, port, TlsProfileId::new(tls), alpn).expect("valid key")
    }

    #[test]
    fn enum_discriminants_round_trip() {
        for raw in 0..AlpnPreference::COUNT as u8 {
            let v = AlpnPreference::from_u8(raw).expect("valid AlpnPreference");
            assert_eq!(v as u8, raw);
        }
        assert_eq!(AlpnPreference::from_u8(AlpnPreference::COUNT as u8), None);

        for raw in 0..MuxProtocol::COUNT as u8 {
            let v = MuxProtocol::from_u8(raw).expect("valid MuxProtocol");
            assert_eq!(v as u8, raw);
        }
        assert_eq!(MuxProtocol::from_u8(MuxProtocol::COUNT as u8), None);

        for raw in 0..DirtyH1Reason::COUNT as u8 {
            let v = DirtyH1Reason::from_u8(raw).expect("valid DirtyH1Reason");
            assert_eq!(v as u8, raw);
        }
        assert_eq!(DirtyH1Reason::from_u8(DirtyH1Reason::COUNT as u8), None);
    }

    #[test]
    fn pool_config_validation_rejects_invalid_and_allows_zero_disables() {
        assert!(PoolConfig::default().validate().is_ok());

        // Zero caps cleanly disable idle pooling or refuse connections without panicking.
        for cfg in [
            PoolConfig {
                max_idle_per_origin: 0,
                ..PoolConfig::default()
            },
            PoolConfig {
                max_total_idle: 0,
                ..PoolConfig::default()
            },
            PoolConfig {
                max_connections_per_origin: 0,
                ..PoolConfig::default()
            },
            PoolConfig {
                max_total_connections: 0,
                ..PoolConfig::default()
            },
            PoolConfig {
                max_pending_acquires_per_origin: 0,
                ..PoolConfig::default()
            },
        ] {
            assert!(
                cfg.validate().is_ok(),
                "zero disable must be valid: {cfg:?}"
            );
        }

        assert_eq!(
            PoolConfig {
                max_h2_streams_per_conn: 0,
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::ZeroMaxH2Streams)
        );
        assert_eq!(
            PoolConfig {
                max_h3_streams_per_conn: 0,
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::ZeroMaxH3Streams)
        );
        assert_eq!(
            PoolConfig {
                idle_timeout: Some(Duration::ZERO),
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::ZeroIdleTimeout)
        );
        assert_eq!(
            PoolConfig {
                max_connection_age: Some(Duration::ZERO),
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::ZeroMaxConnectionAge)
        );
        assert_eq!(
            PoolConfig {
                max_connections_per_origin: 10,
                max_total_connections: 4,
                max_idle_per_origin: 2,
                max_total_idle: 4,
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::PerOriginExceedsTotalConnections {
                per_origin: 10,
                total: 4,
            })
        );
        assert_eq!(
            PoolConfig {
                max_idle_per_origin: 8,
                max_total_idle: 4,
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::PerOriginExceedsTotalIdle {
                per_origin: 8,
                total: 4,
            })
        );
        assert_eq!(
            PoolConfig {
                max_idle_per_origin: 8,
                max_connections_per_origin: 4,
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::IdleExceedsPerOriginConnections {
                max_idle: 8,
                max_connections: 4,
            })
        );
        assert_eq!(
            PoolConfig {
                max_total_idle: 20,
                max_total_connections: 10,
                max_connections_per_origin: 10,
                max_idle_per_origin: 8,
                ..PoolConfig::default()
            }
            .validate(),
            Err(PoolConfigError::TotalIdleExceedsTotalConnections {
                max_total_idle: 20,
                max_total_connections: 10,
            })
        );
    }

    #[test]
    fn pool_key_enforces_strict_origin_isolation() {
        let a = key(
            Scheme::Https,
            "Example.COM",
            None,
            1,
            AlpnPreference::Http2OrHttp1,
        );
        let a_explicit = key(
            Scheme::Https,
            "example.com",
            Some(443),
            1,
            AlpnPreference::Http2OrHttp1,
        );
        assert_eq!(a, a_explicit);
        assert_eq!(a.host(), "example.com");
        assert_eq!(a.port(), 443);

        // Distinct scheme, host, port, TLS profile, and ALPN preference never coalesce.
        let diff_scheme = key(
            Scheme::Http,
            "example.com",
            Some(443),
            1,
            AlpnPreference::Http2OrHttp1,
        );
        let diff_host = key(
            Scheme::Https,
            "api.example.com",
            None,
            1,
            AlpnPreference::Http2OrHttp1,
        );
        let diff_port = key(
            Scheme::Https,
            "example.com",
            Some(8443),
            1,
            AlpnPreference::Http2OrHttp1,
        );
        let diff_tls = key(
            Scheme::Https,
            "example.com",
            None,
            2,
            AlpnPreference::Http2OrHttp1,
        );
        let diff_alpn = key(
            Scheme::Https,
            "example.com",
            None,
            1,
            AlpnPreference::Http1Only,
        );

        for other in [diff_scheme, diff_host, diff_port, diff_tls, diff_alpn] {
            assert_ne!(a, other);
        }

        let auth = Authority::parse_static("[::1]:8443").expect("valid ipv6");
        let ipv6_key = PoolKey::from_authority(
            Scheme::Https,
            &auth,
            TlsProfileId::new(7),
            AlpnPreference::Http3Only,
        );
        assert_eq!(ipv6_key.host(), "[::1]");
        assert_eq!(ipv6_key.port(), 8443);

        // Host with embedded port is rejected by PoolKey::new.
        assert!(
            PoolKey::new(
                Scheme::Http,
                "example.com:8080",
                None,
                TlsProfileId::new(0),
                AlpnPreference::Http1Only,
            )
            .is_err()
        );
    }

    #[test]
    fn h1_lifo_reuse_per_origin_cap_and_global_lru_eviction() {
        let cfg = PoolConfig {
            max_idle_per_origin: 2,
            max_total_idle: 3,
            max_connections_per_origin: 3,
            max_total_connections: 6,
            idle_timeout: None,
            max_connection_age: None,
            ..PoolConfig::default()
        };
        let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid config");
        let k1 = key(
            Scheme::Http,
            "a.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );
        let k2 = key(
            Scheme::Http,
            "b.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );
        let t0 = Instant::now();

        // Open 3 connections on k1.
        let mut conns = Vec::new();
        for id in [10u32, 20, 30] {
            let p = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
                H1AcquireOutcome::ConnectNew(p) => p,
                other => panic!("expected ConnectNew, got {other:?}"),
            };
            conns.push(pool.activate_h1(p, id, t0));
        }
        // 4th on k1 hits max_connections_per_origin == 3.
        assert!(matches!(
            pool.acquire_h1(&k1, t0, |_| false, |_| {}),
            H1AcquireOutcome::AtCapacity
        ));

        // Release 10, then 20 (both fit in max_idle_per_origin == 2).
        let c30 = conns.pop().unwrap();
        let c20 = conns.pop().unwrap();
        let c10 = conns.pop().unwrap();
        assert_eq!(
            pool.release_h1(c10.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );
        assert_eq!(
            pool.release_h1(c20.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );
        // Releasing 30 evicts 10 (oldest on k1) while retaining [30, 20] (LIFO top = 30).
        assert_eq!(
            pool.release_h1(c30.into_clean_idle(true, true, true, true).unwrap(), t0),
            Some(10)
        );
        assert_eq!(pool.origin_idle_h1(&k1), 2);
        assert_eq!(pool.total_idle_h1(), 2);

        // Acquire on k1 pops LIFO (30 first, then 20).
        let reused = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
            H1AcquireOutcome::Reused(c) => c,
            other => panic!("expected Reused, got {other:?}"),
        };
        assert_eq!(*reused.conn(), 30);
        assert_eq!(
            pool.release_h1(reused.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );
        // Global LRU order is now: 20 (oldest), 30 (newest).

        // Open 2 connections on k2 and release them; max_total_idle == 3 evicts global LRU (20).
        let p_b1 = match pool.acquire_h1(&k2, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        let b1 = pool.activate_h1(p_b1, 100, t0);
        let p_b2 = match pool.acquire_h1(&k2, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        let b2 = pool.activate_h1(p_b2, 200, t0);

        assert_eq!(
            pool.release_h1(b1.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );
        assert_eq!(pool.total_idle_h1(), 3);
        assert_eq!(
            pool.release_h1(b2.into_clean_idle(true, true, true, true).unwrap(), t0),
            Some(20)
        );
        assert_eq!(pool.total_idle_h1(), 3);
        assert_eq!(pool.origin_idle_h1(&k1), 1);
        assert_eq!(pool.origin_idle_h1(&k2), 2);
    }

    #[test]
    fn h1_into_clean_idle_rejects_every_dirty_condition() {
        let mut pool: ConnectionPool<u32> =
            ConnectionPool::new(PoolConfig::default()).expect("valid config");
        let k = key(
            Scheme::Http,
            "dirty.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );
        let t0 = Instant::now();

        let cases = [
            (
                false,
                true,
                true,
                true,
                DirtyH1Reason::IncompleteRequestBody,
            ),
            (true, false, true, true, DirtyH1Reason::IncompleteResponse),
            (true, true, false, true, DirtyH1Reason::NotKeepAlive),
            (true, true, true, false, DirtyH1Reason::UnreadTrailingBytes),
        ];

        for (idx, (req_done, resp_done, keep_alive, buf_empty, expected_reason)) in
            cases.into_iter().enumerate()
        {
            let permit = match pool.acquire_h1(&k, t0, |_| false, |_| {}) {
                H1AcquireOutcome::ConnectNew(p) => p,
                other => panic!("expected ConnectNew, got {other:?}"),
            };
            let active = pool.activate_h1(permit, idx as u32, t0);
            let dirty = active
                .into_clean_idle(req_done, resp_done, keep_alive, buf_empty)
                .expect_err("dirty state must never construct CleanH1Conn");
            assert_eq!(dirty.reason(), expected_reason);
            let closed = pool.close_dirty_h1(dirty);
            assert_eq!(closed, idx as u32);
            assert_eq!(pool.total_connections(), 0);
            assert_eq!(pool.total_idle_h1(), 0);
        }
    }

    #[test]
    fn zero_caps_disable_idle_pooling_and_refuse_connections_cleanly() {
        let t0 = Instant::now();
        let k = key(
            Scheme::Http,
            "zero.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );

        // Zero max_connections_per_origin / max_total_connections refuses without panic.
        for cfg in [
            PoolConfig {
                max_connections_per_origin: 0,
                ..PoolConfig::default()
            },
            PoolConfig {
                max_total_connections: 0,
                ..PoolConfig::default()
            },
        ] {
            let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid config");
            assert!(matches!(
                pool.acquire_h1(&k, t0, |_| false, |_| {}),
                H1AcquireOutcome::Refused
            ));
            assert!(matches!(
                pool.acquire_mux_stream(&k, t0, |_| {}),
                MuxAcquireOutcome::Refused
            ));
        }

        // Zero max_idle_per_origin disables idle retention and returns released sockets to close.
        let mut pool: ConnectionPool<u32> = ConnectionPool::new(PoolConfig {
            max_idle_per_origin: 0,
            ..PoolConfig::default()
        })
        .expect("valid config");
        let p = match pool.acquire_h1(&k, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        let active = pool.activate_h1(p, 42, t0);
        let clean = active.into_clean_idle(true, true, true, true).unwrap();
        assert_eq!(pool.release_h1(clean, t0), Some(42));
        assert_eq!(pool.total_connections(), 0);
        assert_eq!(pool.total_idle_h1(), 0);
    }

    #[test]
    fn stale_idle_h1_is_evicted_before_reuse_and_global_cap_evicts_other_origin_idle() {
        let cfg = PoolConfig {
            max_idle_per_origin: 2,
            max_total_idle: 2,
            max_connections_per_origin: 2,
            max_total_connections: 2,
            idle_timeout: None,
            max_connection_age: None,
            ..PoolConfig::default()
        };
        let mut pool: ConnectionPool<(u32, bool)> = ConnectionPool::new(cfg).expect("valid");
        let k1 = key(
            Scheme::Http,
            "one.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );
        let k2 = key(
            Scheme::Http,
            "two.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );
        let t0 = Instant::now();

        // Populate k1 with one healthy (id=1) and one stale (id=2, pushed last -> top of LIFO).
        let p1 = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            _ => panic!("expected permit"),
        };
        let c1 = pool.activate_h1(p1, (1, false), t0);
        let p2 = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            _ => panic!("expected permit"),
        };
        let c2 = pool.activate_h1(p2, (2, true), t0);

        assert_eq!(
            pool.release_h1(c1.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );
        assert_eq!(
            pool.release_h1(c2.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );

        // acquire_h1 skips and evicts stale socket 2 and returns healthy socket 1 directly.
        let mut evicted = Vec::new();
        let reused = match pool.acquire_h1(&k1, t0, |(_, stale)| *stale, |c| evicted.push(c.0)) {
            H1AcquireOutcome::Reused(c) => c,
            other => panic!("expected Reused, got {other:?}"),
        };
        assert_eq!(evicted, vec![2]);
        assert_eq!(reused.conn().0, 1);
        assert_eq!(
            pool.release_h1(reused.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );

        // Global cap is 2, k1 has 1 idle; open 2 on k2 -> 2nd evicts k1's idle socket!
        let p_b1 = match pool.acquire_h1(&k2, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            _ => panic!("expected permit"),
        };
        let _b1 = pool.activate_h1(p_b1, (10, false), t0);

        let mut global_evicted = Vec::new();
        let p_b2 = match pool.acquire_h1(&k2, t0, |_| false, |c| global_evicted.push(c.0)) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew after LRU evict, got {other:?}"),
        };
        assert_eq!(global_evicted, vec![1]);
        pool.abort_connect(p_b2);
        assert_eq!(pool.total_connections(), 1);
    }

    #[test]
    fn mux_indexed_heap_picks_least_loaded_and_handles_goaway_retirement() {
        let cfg = PoolConfig {
            max_idle_per_origin: 4,
            max_total_idle: 4,
            max_connections_per_origin: 4,
            max_total_connections: 4,
            max_h2_streams_per_conn: 3,
            max_h3_streams_per_conn: 2,
            idle_timeout: None,
            max_connection_age: None,
            ..PoolConfig::default()
        };
        let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid");
        let k = key(
            Scheme::Https,
            "mux.example",
            None,
            1,
            AlpnPreference::Http2Only,
        );
        let t0 = Instant::now();

        // Activate two H2 connections: conn A (peer cap 2 -> effective 2) and conn B (peer cap 10 -> effective 3).
        let p1 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        let id_a = pool.activate_mux(p1, MuxProtocol::Http2, 100, 2, t0);

        // Saturate conn A (2 streams) so a second connection permit is granted.
        let s1 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            other => panic!("expected Stream, got {other:?}"),
        };
        assert_eq!(s1.conn_id(), id_a);
        let s2 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            other => panic!("expected Stream, got {other:?}"),
        };
        assert_eq!(s2.conn_id(), id_a);
        assert_eq!(pool.mux_active_streams(id_a), Some(2));

        // Next acquire opens conn B because conn A hit its peer cap of 2.
        let p2 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        let id_b = pool.activate_mux(p2, MuxProtocol::Http2, 200, 10, t0);

        // Release one stream on conn A -> load is A=1, B=0. Next acquire MUST pick B (least loaded).
        assert_eq!(pool.release_mux_stream(s1, t0), None);
        assert_eq!(pool.mux_active_streams(id_a), Some(1));
        assert_eq!(pool.mux_active_streams(id_b), Some(0));

        let s3 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            other => panic!("expected Stream, got {other:?}"),
        };
        assert_eq!(s3.conn_id(), id_b);

        // Send GOAWAY to conn B while s3 is still in flight -> retiring, stays alive until s3 finishes.
        assert_eq!(pool.retire_mux(id_b), None);
        assert_eq!(pool.mux_is_retiring(id_b), Some(true));

        // New streams must pick conn A, never retiring conn B.
        let s4 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            other => panic!("expected Stream, got {other:?}"),
        };
        assert_eq!(s4.conn_id(), id_a);

        // Finishing s3 closes retiring conn B immediately.
        assert_eq!(pool.release_mux_stream(s3, t0), Some(200));
        assert_eq!(pool.mux_conn(id_b), None);
        assert_eq!(pool.origin_mux_connections(&k), 1);

        // Raising conn A's peer cap lets a 3rd stream (matching config cap 3) acquire on A.
        assert!(pool.update_mux_peer_max_streams(id_a, 5));
        let s5 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            other => panic!("expected Stream on A, got {other:?}"),
        };
        assert_eq!(s5.conn_id(), id_a);
        assert_eq!(pool.mux_active_streams(id_a), Some(3));

        // Clean up remaining streams and retire A.
        assert_eq!(pool.release_mux_stream(s2, t0), None);
        assert_eq!(pool.release_mux_stream(s4, t0), None);
        assert_eq!(pool.release_mux_stream(s5, t0), None);
        assert_eq!(pool.retire_mux(id_a), Some(100));
        assert_eq!(pool.total_connections(), 0);
    }

    #[test]
    fn idle_timeout_and_max_connection_age_evict_via_virtual_clock() {
        let cfg = PoolConfig {
            idle_timeout: Some(Duration::from_secs(30)),
            max_connection_age: Some(Duration::from_secs(120)),
            ..PoolConfig::default()
        };
        let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid");
        let k_h1 = key(
            Scheme::Http,
            "age-h1.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );
        let k_h3 = key(
            Scheme::Https,
            "age-h3.example",
            None,
            1,
            AlpnPreference::Http3Only,
        );
        let t0 = Instant::now();

        // H1 socket created at t0, released at t0 -> expires at t0 + 30s (idle_timeout).
        let p = match pool.acquire_h1(&k_h1, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            _ => panic!("expected permit"),
        };
        let c = pool.activate_h1(p, 1, t0);
        assert_eq!(
            pool.release_h1(c.into_clean_idle(true, true, true, true).unwrap(), t0),
            None
        );

        // At t0 + 29s: still alive.
        let mut evicted = Vec::new();
        assert_eq!(
            pool.evict_expired(t0 + Duration::from_secs(29), |x| evicted.push(x)),
            0
        );
        assert!(evicted.is_empty());

        // At t0 + 30s: idle_timeout evicts H1 socket 1.
        assert_eq!(
            pool.evict_expired(t0 + Duration::from_secs(30), |x| evicted.push(x)),
            1
        );
        assert_eq!(evicted, vec![1]);
        assert_eq!(pool.total_connections(), 0);

        // H3 mux connection created at t0 with an active stream -> stays alive past idle_timeout,
        // retires at max_connection_age (t0 + 120s), and closes when stream finishes.
        let pm = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            _ => panic!("expected permit"),
        };
        let h3_id = pool.activate_mux(pm, MuxProtocol::Http3, 77, 10, t0);
        let lease = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            _ => panic!("expected stream"),
        };

        // At t0 + 60s (past idle_timeout, under max_connection_age): active stream keeps it alive.
        evicted.clear();
        assert_eq!(
            pool.evict_expired(t0 + Duration::from_secs(60), |x| evicted.push(x)),
            0
        );
        assert_eq!(pool.mux_is_retiring(h3_id), Some(false));

        // At t0 + 120s (max_connection_age reached): marked retiring, not closed while stream runs.
        assert_eq!(
            pool.evict_expired(t0 + Duration::from_secs(120), |x| evicted.push(x)),
            0
        );
        assert_eq!(pool.mux_is_retiring(h3_id), Some(true));

        // Releasing the last stream closes the aged-out H3 connection.
        assert_eq!(
            pool.release_mux_stream(lease, t0 + Duration::from_secs(121)),
            Some(77)
        );
        assert_eq!(pool.total_connections(), 0);
    }

    #[test]
    fn pending_waiter_queue_enforces_bound_fifo_and_cancel() {
        let cfg = PoolConfig {
            max_pending_acquires_per_origin: 2,
            ..PoolConfig::default()
        };
        let mut pool: ConnectionPool<u32, u32> = ConnectionPool::new(cfg).expect("valid");
        let k = key(
            Scheme::Http,
            "wait.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );

        let w1 = pool.enqueue_waiter(&k, 101).expect("slot 1");
        let w2 = pool.enqueue_waiter(&k, 102).expect("slot 2");
        assert_eq!(pool.pending_waiters(&k), 2);

        // 3rd waiter is refused and returned untouched.
        assert_eq!(
            pool.enqueue_waiter(&k, 103),
            Err(WaiterRefused { waiter: 103 })
        );
        assert_eq!(pool.pending_waiters(&k), 2);

        // Cancel w1, leaving w2; enqueue 104, then verify FIFO pop order [102, 104].
        assert_eq!(pool.cancel_waiter(w1), Some(101));
        assert_eq!(pool.cancel_waiter(w1), None);
        let _w4 = pool.enqueue_waiter(&k, 104).expect("slot freed");
        assert_eq!(pool.pop_next_waiter(&k), Some(102));
        assert_eq!(pool.cancel_waiter(w2), None);
        assert_eq!(pool.pop_next_waiter(&k), Some(104));
        assert_eq!(pool.pop_next_waiter(&k), None);
        assert_eq!(pool.pending_waiters(&k), 0);

        // Zero max_pending_acquires_per_origin refuses immediately.
        let mut zero_pool: ConnectionPool<u32, u32> = ConnectionPool::new(PoolConfig {
            max_pending_acquires_per_origin: 0,
            ..PoolConfig::default()
        })
        .expect("valid");
        assert_eq!(
            zero_pool.enqueue_waiter(&k, 55),
            Err(WaiterRefused { waiter: 55 })
        );
    }

    #[test]
    fn explicit_evict_stale_h1_and_release_max_age_and_h3_stream_cap() {
        let cfg = PoolConfig {
            max_idle_per_origin: 4,
            max_total_idle: 4,
            max_connections_per_origin: 4,
            max_total_connections: 4,
            max_h3_streams_per_conn: 2,
            idle_timeout: None,
            max_connection_age: Some(Duration::from_secs(60)),
            ..PoolConfig::default()
        };
        let mut pool: ConnectionPool<(u32, bool)> = ConnectionPool::new(cfg).expect("valid");
        let k_h1 = key(
            Scheme::Http,
            "stale-scan.example",
            None,
            0,
            AlpnPreference::Http1Only,
        );
        let k_h3 = key(
            Scheme::Https,
            "h3-cap.example",
            None,
            1,
            AlpnPreference::Http3Only,
        );
        let t0 = Instant::now();

        // Open 3 H1 sockets concurrently, then release all 3: 1 (stale), 2 (healthy), 3 (stale).
        let mut active = Vec::new();
        for (id, stale) in [(1, true), (2, false), (3, true)] {
            let p = match pool.acquire_h1(&k_h1, t0, |_| false, |_| {}) {
                H1AcquireOutcome::ConnectNew(p) => p,
                other => panic!("expected ConnectNew, got {other:?}"),
            };
            active.push(pool.activate_h1(p, (id, stale), t0));
        }
        for c in active {
            assert_eq!(
                pool.release_h1(c.into_clean_idle(true, true, true, true).unwrap(), t0),
                None
            );
        }

        let mut evicted = Vec::new();
        let count = pool.evict_stale_h1(&k_h1, |(_, stale)| *stale, |c| evicted.push(c.0));
        assert_eq!(count, 2);
        assert_eq!(evicted, vec![3, 1]);
        assert_eq!(pool.origin_idle_h1(&k_h1), 1);

        // Reuse healthy socket 2, hold it past max_connection_age, and verify release_h1 closes it.
        let reused = match pool.acquire_h1(&k_h1, t0, |_| false, |_| {}) {
            H1AcquireOutcome::Reused(c) => c,
            _ => panic!("expected Reused"),
        };
        assert_eq!(reused.conn().0, 2);
        assert_eq!(
            pool.release_h1(
                reused.into_clean_idle(true, true, true, true).unwrap(),
                t0 + Duration::from_secs(60),
            ),
            Some((2, false))
        );
        assert_eq!(pool.total_connections(), 0);

        // H3 connection clamps concurrent streams to max_h3_streams_per_conn (2) even if peer allows 100.
        let p = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            _ => panic!("expected permit"),
        };
        let id = pool.activate_mux(p, MuxProtocol::Http3, (99, false), 100, t0);
        let s1 = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            _ => panic!("expected stream 1"),
        };
        let s2 = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            _ => panic!("expected stream 2"),
        };
        assert_eq!(pool.mux_active_streams(id), Some(2));
        // 3rd acquire must open a new connection rather than exceeding max_h3_streams_per_conn.
        let p2 = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew at H3 cap, got {other:?}"),
        };
        pool.abort_connect(p2);
        assert_eq!(pool.release_mux_stream(s1, t0), None);
        assert_eq!(pool.release_mux_stream(s2, t0), None);
        assert_eq!(pool.retire_mux(id), Some((99, false)));
    }

    #[test]
    fn per_origin_cap_evicts_oldest_idle_mux_when_no_idle_h1_exists() {
        let cfg = PoolConfig {
            max_idle_per_origin: 2,
            max_total_idle: 4,
            max_connections_per_origin: 2,
            max_total_connections: 4,
            idle_timeout: None,
            max_connection_age: None,
            ..PoolConfig::default()
        };
        let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid");
        let k = key(
            Scheme::Https,
            "per-origin-mux.example",
            None,
            1,
            AlpnPreference::Http2OrHttp1,
        );
        let t0 = Instant::now();
        let t1 = t0 + Duration::from_secs(5);

        // Open 2 H2 connections on the same origin, filling max_connections_per_origin == 2.
        // conn 10 has older last_activity_at (t0) and peer_max_streams = 0 (unusable for new mux);
        // conn 20 has newer last_activity_at (t1) and peer_max_streams = 0.
        let p1 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew 1, got {other:?}"),
        };
        let id1 = pool.activate_mux(p1, MuxProtocol::Http2, 10, 0, t0);

        let p2 = match pool.acquire_mux_stream(&k, t1, |_| {}) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew 2, got {other:?}"),
        };
        let id2 = pool.activate_mux(p2, MuxProtocol::Http2, 20, 0, t1);
        assert_eq!(pool.origin_connections(&k), 2);
        assert_eq!(pool.origin_idle_h1(&k), 0);

        // Acquiring a fresh connection at the per-origin cap evicts oldest idle mux conn (10).
        let mut evicted = Vec::new();
        let p3 = match pool.acquire_mux_stream(&k, t1, |c| evicted.push(c)) {
            MuxAcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew after per-origin idle mux evict, got {other:?}"),
        };
        assert_eq!(evicted, vec![10]);
        assert_eq!(pool.mux_conn(id1), None);
        assert_eq!(pool.mux_conn(id2), Some(&20));

        // Activate conn 30 with an active stream, and acquire H1 on the same origin -> evicts
        // remaining idle mux conn 20 while preserving active conn 30.
        let id3 = pool.activate_mux(p3, MuxProtocol::Http2, 30, 1, t1);
        let s3 = match pool.acquire_mux_stream(&k, t1, |_| {}) {
            MuxAcquireOutcome::Stream(s) => s,
            other => panic!("expected Stream on 30, got {other:?}"),
        };
        assert_eq!(s3.conn_id(), id3);

        evicted.clear();
        let p_h1 = match pool.acquire_h1(&k, t1, |_| false, |c| evicted.push(c)) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew H1 after idle mux evict, got {other:?}"),
        };
        assert_eq!(evicted, vec![20]);
        assert_eq!(pool.mux_conn(id2), None);
        assert_eq!(pool.mux_active_streams(id3), Some(1));

        // Now both slots on the origin are busy (active mux 30 + connecting H1), so a 3rd acquire
        // returns AtCapacity without disturbing active conn 30.
        assert!(matches!(
            pool.acquire_mux_stream(&k, t1, |_| {}),
            MuxAcquireOutcome::AtCapacity
        ));

        pool.abort_connect(p_h1);
        assert_eq!(pool.release_mux_stream(s3, t1), None);
        assert_eq!(pool.retire_mux(id3), Some(30));
        assert_eq!(pool.total_connections(), 0);
    }
}
