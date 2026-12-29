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

fn next_pool_id(counter: &AtomicU64) -> u64 {
    // Relaxed: issuer identity is independent of other pool state.
    counter
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
            (id != 0).then(|| id.wrapping_add(1))
        })
        .expect("ConnectionPool identity counter exhausted")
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
    /// Maximum live origins, including waiter-only origins. `None` permits growth.
    pub max_origins: Option<usize>,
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
            max_origins: None,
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
    /// The configured pool storage could not be allocated.
    StorageCapacity(usize),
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
            Self::StorageCapacity(capacity) => write!(f, "cannot reserve {capacity} pool slots"),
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
    /// use euhedral_net::client::pool::{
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
    /// let active = pool.activate_h1(permit, 7u32, now).unwrap();
    /// let clean = active.into_clean_idle(true, true, true, true).unwrap();
    /// assert_eq!(pool.release_h1(clean, now).unwrap(), None);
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
    pool_id: u64,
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
    fn new(key: PoolKey, mux_capacity: usize) -> Result<Self, std::collections::TryReserveError> {
        let mut mux_slab = Slab::new();
        let mut mux_heap = IndexedHeap::new();
        mux_slab.reserve(mux_capacity)?;
        mux_heap.reserve_slots(mux_capacity)?;
        Ok(Self {
            key,
            generation: 0,
            idle_h1: ListHead::new(),
            mux_slab,
            mux_heap,
            waiters: VecDeque::new(),
            active_h1_conns: 0,
            connecting_conns: 0,
            total_conns: 0,
        })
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
    spare_origins: Vec<OriginState<T, W>>,
    idle_slab: Slab<IdleH1Entry<T>>,
    /// Global LRU list of all idle H1 entries across origins (front = oldest/LRU, back = newest).
    global_lru: ListHead,
    total_conns: usize,
    waiter_count: usize,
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
        let mut origin_index = HashMap::new();
        let mut origins = Slab::new();
        let mut spare_origins = Vec::new();
        let mut idle_slab = Slab::new();
        idle_slab
            .reserve(idle_cap)
            .map_err(|_| PoolConfigError::StorageCapacity(idle_cap))?;
        if let Some(limit) = config.max_origins {
            origins
                .reserve(limit)
                .map_err(|_| PoolConfigError::StorageCapacity(limit))?;
            // Leave room to recycle deleted buckets without growing a bounded index.
            origin_index
                .try_reserve(
                    limit
                        .checked_mul(2)
                        .ok_or(PoolConfigError::StorageCapacity(limit))?,
                )
                .map_err(|_| PoolConfigError::StorageCapacity(limit))?;
            spare_origins
                .try_reserve_exact(limit)
                .map_err(|_| PoolConfigError::StorageCapacity(limit))?;
        }
        Ok(Self {
            pool_id: next_pool_id(&NEXT_POOL_ID),
            config,
            origin_index,
            origins,
            spare_origins,
            idle_slab,
            global_lru: ListHead::new(),
            total_conns: 0,
            waiter_count: 0,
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
        is_stale: impl FnMut(&T) -> bool,
        on_evict: impl FnMut(T),
    ) -> H1AcquireOutcome<T> {
        self.acquire_h1_prepared(key, now, is_stale, on_evict, |_| true)
    }

    pub(crate) fn acquire_h1_prepared(
        &mut self,
        key: &PoolKey,
        now: Instant,
        mut is_stale: impl FnMut(&T) -> bool,
        mut on_evict: impl FnMut(T),
        prepare: impl FnOnce(bool) -> bool,
    ) -> H1AcquireOutcome<T> {
        if self.config.connections_disabled() {
            return H1AcquireOutcome::Refused;
        }

        if let Some(&origin_id) = self.origin_index.get(key)
            && let Some(origin) = self.origins.get_mut(origin_id)
        {
            while let Some(slot) = origin
                .idle_h1
                .pop_front(&mut self.idle_slab, |e| &mut e.origin_link)
            {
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
                    origin.total_conns -= 1;
                    self.total_conns -= 1;
                    on_evict(entry.conn);
                    continue;
                }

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

        match self.try_reserve_connect(key, &mut on_evict, prepare) {
            Some(permit) => H1AcquireOutcome::ConnectNew(permit),
            None => H1AcquireOutcome::AtCapacity,
        }
    }

    /// Converts a [`ConnectPermit`] into an exclusive [`H1ActiveConn`] once the transport handshake
    /// completes.
    ///
    /// Returns an unrecognized `permit` and `conn` untouched.
    pub fn activate_h1(
        &mut self,
        permit: ConnectPermit,
        conn: T,
        now: Instant,
    ) -> Result<H1ActiveConn<T>, (ConnectPermit, T)> {
        let Some(origin) = Self::permit_origin(self.pool_id, &mut self.origins, &permit) else {
            return Err((permit, conn));
        };
        origin.connecting_conns -= 1;
        origin.active_h1_conns += 1;
        Ok(H1ActiveConn {
            pool_id: self.pool_id,
            origin_id: permit.origin_id,
            origin_gen: permit.origin_gen,
            created_at: now,
            conn,
        })
    }

    /// Releases a [`ConnectPermit`] back to the pool when an outbound connect fails or is canceled.
    ///
    /// Returns an unrecognized `permit` untouched.
    pub fn abort_connect(&mut self, permit: ConnectPermit) -> Result<(), ConnectPermit> {
        let Some(origin) = Self::permit_origin(self.pool_id, &mut self.origins, &permit) else {
            return Err(permit);
        };
        origin.connecting_conns -= 1;
        origin.total_conns -= 1;
        self.total_conns -= 1;
        self.cleanup_origin_if_empty(permit.origin_id);
        Ok(())
    }

    /// Returns a verified [`CleanH1Conn`] to the idle pool (per-origin LIFO stack + global LRU).
    ///
    /// Accepts **only** [`CleanH1Conn`], preventing tainted HTTP/1.1 sockets from entering the pool
    /// at compile time:
    ///
    /// ```compile_fail
    /// use std::time::Instant;
    /// use euhedral_net::client::pool::{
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
    /// let active = pool.activate_h1(permit, 7u32, now).unwrap();
    /// // Compile error: `release_h1` requires `CleanH1Conn<T>`, not `H1ActiveConn<T>`.
    /// let _ = pool.release_h1(active, now);
    /// ```
    ///
    /// Returns `Ok(Some(evicted_conn))` if either the returned socket itself could not be pooled (idle
    /// pooling disabled or `max_connection_age` reached) or an older idle socket was evicted to
    /// enforce `max_idle_per_origin` or `max_total_idle`.
    ///
    /// Returns an unrecognized `conn` untouched.
    pub fn release_h1(
        &mut self,
        conn: CleanH1Conn<T>,
        now: Instant,
    ) -> Result<Option<T>, CleanH1Conn<T>> {
        if conn.pool_id != self.pool_id {
            return Err(conn);
        }
        let origin_id = conn.origin_id;
        let Some(origin) = self
            .origins
            .get_mut(origin_id)
            .filter(|origin| origin.generation == conn.origin_gen && origin.active_h1_conns > 0)
        else {
            return Err(conn);
        };
        origin.active_h1_conns -= 1;

        let age_expired = self
            .config
            .max_connection_age
            .is_some_and(|limit| now.saturating_duration_since(conn.created_at) >= limit);
        if self.config.idle_pooling_disabled() || age_expired {
            origin.total_conns -= 1;
            self.total_conns -= 1;
            self.cleanup_origin_if_empty(origin_id);
            return Ok(Some(conn.conn));
        }

        let evicted = if origin.idle_h1.len() >= self.config.max_idle_per_origin {
            // Evict the oldest idle socket of this origin (LIFO tail) to keep the fresher socket.
            let old_slot = origin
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
            origin.total_conns -= 1;
            self.total_conns -= 1;
            Some(removed.conn)
        } else if self.global_lru.len() >= self.config.max_total_idle {
            self.evict_one_global_lru_h1()
        } else {
            None
        };

        let Some(origin) = self.origins.get_mut(origin_id) else {
            return Ok(Some(conn.conn));
        };
        let inserted = self.idle_slab.insert(IdleH1Entry {
            origin_id,
            conn: conn.conn,
            created_at: conn.created_at,
            idle_since: now,
            origin_link: ListLink::new(),
            global_lru_link: ListLink::new(),
        });
        let slot = match inserted {
            Ok(slot) => slot,
            Err(entry) => {
                debug_assert!(evicted.is_none(), "eviction must free one idle slot");
                origin.total_conns -= 1;
                self.total_conns -= 1;
                self.cleanup_origin_if_empty(origin_id);
                return Ok(Some(entry.conn));
            }
        };
        let pushed_origin = origin
            .idle_h1
            .push_front(&mut self.idle_slab, slot, |e| &mut e.origin_link);
        debug_assert!(pushed_origin, "fresh idle slot must push to origin LIFO");
        let pushed_global = self
            .global_lru
            .push_back(&mut self.idle_slab, slot, |e| &mut e.global_lru_link);
        debug_assert!(pushed_global, "fresh idle slot must push to global LRU");

        Ok(evicted)
    }

    /// Retires a dirty HTTP/1.1 connection without returning it to the idle pool, decrementing pool
    /// counts and returning the underlying transport `T` so the caller can close it cleanly.
    ///
    /// Returns an unrecognized `dirty` handle untouched.
    pub fn close_dirty_h1(&mut self, dirty: DirtyH1Close<T>) -> Result<T, DirtyH1Close<T>> {
        if dirty.pool_id != self.pool_id {
            return Err(dirty);
        }
        let origin_id = dirty.origin_id;
        let Some(origin) = self
            .origins
            .get_mut(origin_id)
            .filter(|origin| origin.generation == dirty.origin_gen && origin.active_h1_conns > 0)
        else {
            return Err(dirty);
        };
        origin.active_h1_conns -= 1;
        origin.total_conns -= 1;
        self.total_conns -= 1;
        self.cleanup_origin_if_empty(origin_id);
        Ok(dirty.conn)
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
        let Some(origin) = self.origins.get(origin_id) else {
            return 0;
        };
        let mut evicted = 0usize;
        let mut cursor = origin.idle_h1.front();
        while let Some(slot) = cursor
            && let Some(entry) = self.idle_slab.get(slot)
        {
            cursor = entry.origin_link.next();
            if is_stale(&entry.conn)
                && let Some(removed) = self.remove_idle_h1_slot(slot)
            {
                on_evict(removed);
                evicted += 1;
            }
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
        on_evict: impl FnMut(T),
    ) -> MuxAcquireOutcome {
        self.acquire_mux_stream_prepared(key, now, on_evict, |_| true)
    }

    pub(crate) fn acquire_mux_stream_prepared(
        &mut self,
        key: &PoolKey,
        now: Instant,
        mut on_evict: impl FnMut(T),
        prepare: impl FnOnce(bool) -> bool,
    ) -> MuxAcquireOutcome {
        if self.config.connections_disabled() {
            return MuxAcquireOutcome::Refused;
        }

        if let Some(&origin_id) = self.origin_index.get(key)
            && let Some(origin) = self.origins.get_mut(origin_id)
        {
            let max_age = self.config.max_connection_age;
            let idle_timeout = self.config.idle_timeout;
            while let Some((slot, _)) = origin.mux_heap.peek() {
                let Some(entry) = origin.mux_slab.get_mut(slot) else {
                    origin.mux_heap.remove(slot);
                    continue;
                };

                if entry.is_age_expired(now, max_age) || entry.is_idle_expired(now, idle_timeout) {
                    let _ = origin.mux_heap.remove(slot);
                    entry.retiring = true;
                    if entry.active_streams == 0 {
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

                let effective_cap = entry.effective_cap(&self.config);
                let conn_gen = entry.conn_gen;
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

        match self.try_reserve_connect(key, &mut on_evict, prepare) {
            Some(permit) => MuxAcquireOutcome::ConnectNew(permit),
            None => MuxAcquireOutcome::AtCapacity,
        }
    }

    /// Converts a [`ConnectPermit`] into an active multiplexed HTTP/2 or HTTP/3 connection in the
    /// origin's [`IndexedHeap`], returning its [`MuxConnId`].
    ///
    /// Returns an unrecognized `permit` and `conn` untouched.
    pub fn activate_mux(
        &mut self,
        permit: ConnectPermit,
        protocol: MuxProtocol,
        conn: T,
        peer_max_streams: u32,
        now: Instant,
    ) -> Result<MuxConnId, (ConnectPermit, T)> {
        let Some(origin) = Self::permit_origin(self.pool_id, &mut self.origins, &permit) else {
            return Err((permit, conn));
        };
        let conn_gen = self.next_gen;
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
        let slot = match origin.mux_slab.insert(entry) {
            Ok(slot) => slot,
            Err(entry) => return Err((permit, entry.conn)),
        };
        let _ = Self::alloc_gen(&mut self.next_gen);
        origin.connecting_conns -= 1;
        if effective_cap > 0 {
            let pushed = origin.mux_heap.push(slot, 0);
            debug_assert!(pushed.is_ok(), "fresh mux slot must not already be in heap");
        }

        Ok(MuxConnId {
            pool_id: self.pool_id,
            origin_id: permit.origin_id,
            origin_gen: permit.origin_gen,
            slot,
            conn_gen,
        })
    }

    /// Acquires one [`MuxStreamLease`] directly on a specific live [`MuxConnId`], updating its
    /// heap priority in place. Returns `None` if the connection is retired, unknown, or at its
    /// effective stream cap.
    #[cfg(any(feature = "http2", feature = "http3"))]
    pub(crate) fn acquire_lease_on_mux(
        &mut self,
        id: MuxConnId,
        now: Instant,
    ) -> Option<MuxStreamLease> {
        if id.pool_id != self.pool_id {
            return None;
        }
        let origin = self.origins.get_mut(id.origin_id)?;
        if origin.generation != id.origin_gen {
            return None;
        }
        let entry = origin.mux_slab.get_mut(id.slot)?;
        if entry.conn_gen != id.conn_gen || entry.retiring {
            return None;
        }
        let effective_cap = entry.effective_cap(&self.config);
        if entry.active_streams >= effective_cap {
            return None;
        }
        entry.active_streams += 1;
        entry.last_activity_at = now;
        let new_active = entry.active_streams;
        if new_active >= effective_cap {
            let _ = origin.mux_heap.remove(id.slot);
        } else {
            let _ = origin.mux_heap.update(id.slot, new_active);
        }
        Some(MuxStreamLease { conn_id: id })
    }

    /// Releases a [`MuxStreamLease`] after its HTTP/2 or HTTP/3 stream finishes, updating heap
    /// priority in place.
    ///
    /// Returns `Ok(Some(conn))` if the connection is retiring (e.g. `GOAWAY` or `max_connection_age`)
    /// or idle pooling is disabled and this was its last active stream.
    ///
    /// Returns a foreign or stale lease untouched.
    pub fn release_mux_stream(
        &mut self,
        lease: MuxStreamLease,
        now: Instant,
    ) -> Result<Option<T>, MuxStreamLease> {
        let id = lease.conn_id;
        if id.pool_id != self.pool_id {
            return Err(lease);
        }
        let max_age = self.config.max_connection_age;
        let idle_disabled = self.config.idle_pooling_disabled();
        let config = self.config;

        let Some(origin) = self
            .origins
            .get_mut(id.origin_id)
            .filter(|origin| origin.generation == id.origin_gen)
        else {
            return Err(lease);
        };
        let Some(entry) = origin
            .mux_slab
            .get_mut(id.slot)
            .filter(|entry| entry.conn_gen == id.conn_gen && entry.active_streams > 0)
        else {
            return Err(lease);
        };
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
            return Ok(Some(removed.conn));
        }

        if !entry.retiring {
            let effective_cap = entry.effective_cap(&config);
            if entry.active_streams < effective_cap {
                let indexed = origin.mux_heap.set(id.slot, entry.active_streams);
                debug_assert!(indexed.is_ok(), "live mux slab slot must fit the heap");
            } else {
                let _ = origin.mux_heap.remove(id.slot);
            }
        }
        Ok(None)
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
                let indexed = origin.mux_heap.set(conn_id.slot, entry.active_streams);
                debug_assert!(indexed.is_ok(), "live mux slab slot must fit the heap");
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
        while let Some(slot) = cursor
            && let Some(entry) = self.idle_slab.get(slot)
        {
            cursor = entry.global_lru_link.next();
            let origin_id = entry.origin_id;
            let idle_expired = idle_timeout
                .is_some_and(|limit| now.saturating_duration_since(entry.idle_since) >= limit);
            let age_expired = max_age
                .is_some_and(|limit| now.saturating_duration_since(entry.created_at) >= limit);
            if (idle_expired || age_expired)
                && let Some(conn) = self.remove_idle_h1_slot(slot)
            {
                on_evict(conn);
                evicted += 1;
                self.cleanup_origin_if_empty(origin_id);
            }
        }

        // 2. Sweep multiplexed H2/H3 connections across origins.
        let origin_ids: Vec<usize> = self.origins.iter().map(|(id, _)| id).collect();
        for origin_id in origin_ids {
            let Some(origin) = self.origins.get_mut(origin_id) else {
                continue;
            };
            let expired_slots: Vec<(usize, bool)> = origin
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
            && let Some(origin) = self.origins.get(origin_id)
            && origin.waiters.len() >= self.config.max_pending_acquires_per_origin
        {
            return Err(WaiterRefused { waiter });
        }

        let Some(origin_id) = self.get_or_create_origin(key) else {
            return Err(WaiterRefused { waiter });
        };
        let Some(origin) = self.origins.get_mut(origin_id) else {
            return Err(WaiterRefused { waiter });
        };
        let seq = Self::alloc_gen(&mut self.next_gen);
        origin.waiters.push_back((seq, waiter));
        self.waiter_count += 1;
        Ok(WaiterId {
            pool_id: self.pool_id,
            origin_id,
            origin_gen: origin.generation,
            seq,
        })
    }

    /// Pops the next queued acquire waiter for `key` in FIFO order, or returns `None` if empty.
    pub fn pop_next_waiter(&mut self, key: &PoolKey) -> Option<W> {
        let &origin_id = self.origin_index.get(key)?;
        self.pop_origin_waiter(origin_id)
    }

    pub(crate) fn waiter_wake_boundary(&self) -> u64 {
        self.next_gen
    }

    pub(crate) fn pop_oldest_eligible_waiter(
        &mut self,
        local: &PoolKey,
        boundary: u64,
    ) -> Option<W> {
        if self.waiter_count == 0 {
            return None;
        }
        let global_room = self.total_conns < self.config.max_total_connections
            || !self.global_lru.is_empty()
            || self.origins.iter().any(|(_, origin)| {
                origin
                    .mux_slab
                    .iter()
                    .any(|(_, conn)| conn.active_streams == 0)
            });
        let boundary_age = self.next_gen.wrapping_sub(boundary);
        let oldest = self
            .origins
            .iter()
            .filter_map(|(origin_id, origin)| {
                let &(seq, _) = origin.waiters.front()?;
                let age = self.next_gen.wrapping_sub(seq);
                if age <= boundary_age {
                    return None;
                }
                let reusable = !origin.idle_h1.is_empty() || origin.mux_heap.peek().is_some();
                let origin_room = origin.total_conns < self.config.max_connections_per_origin;
                let origin_idle = !origin.idle_h1.is_empty()
                    || (!origin_room
                        && origin
                            .mux_slab
                            .iter()
                            .any(|(_, conn)| conn.active_streams == 0));
                let eligible = (reusable && (global_room || &origin.key == local))
                    || (if origin_room {
                        global_room
                    } else {
                        origin_idle
                    });
                eligible.then_some((origin_id, age))
            })
            .max_by_key(|&(_, age)| age)?;
        self.pop_origin_waiter(oldest.0)
    }

    fn pop_origin_waiter(&mut self, origin_id: usize) -> Option<W> {
        let (_, waiter) = self.origins.get_mut(origin_id)?.waiters.pop_front()?;
        self.waiter_count -= 1;
        self.cleanup_origin_if_empty(origin_id);
        Some(waiter)
    }

    /// Removes and returns a specific queued waiter identified by `waiter_id`, or `None` if already
    /// popped, canceled, or issued by another pool.
    pub fn cancel_waiter(&mut self, waiter_id: WaiterId) -> Option<W> {
        if waiter_id.pool_id != self.pool_id {
            return None;
        }
        let origin = self.origins.get_mut(waiter_id.origin_id)?;
        if origin.generation != waiter_id.origin_gen {
            return None;
        }
        let pos = origin
            .waiters
            .iter()
            .position(|(seq, _)| *seq == waiter_id.seq)?;
        let (_, waiter) = origin.waiters.remove(pos)?;
        self.waiter_count -= 1;
        self.cleanup_origin_if_empty(waiter_id.origin_id);
        Some(waiter)
    }

    fn try_reserve_connect(
        &mut self,
        key: &PoolKey,
        on_evict: &mut impl FnMut(T),
        prepare: impl FnOnce(bool) -> bool,
    ) -> Option<ConnectPermit> {
        let origin_id = self.get_or_create_origin(key)?;
        let origin = self.origins.get(origin_id)?;
        let origin_full = origin.total_conns >= self.config.max_connections_per_origin;
        let pool_full = self.total_conns >= self.config.max_total_connections;
        let h1_victim = if origin_full {
            origin.idle_h1.back()
        } else if pool_full {
            self.global_lru.front()
        } else {
            None
        };
        let mux_victim = if (origin_full || pool_full) && h1_victim.is_none() {
            self.oldest_idle_mux(origin_full.then_some(origin_id))
        } else {
            None
        };
        let can_connect =
            !(origin_full || pool_full) || h1_victim.is_some() || mux_victim.is_some();
        // Preparation can refuse a replacement while its idle victim is still available.
        if !can_connect || !prepare(h1_victim.is_some() || mux_victim.is_some()) {
            self.cleanup_origin_if_empty(origin_id);
            return None;
        }

        let victim = if let Some(slot) = h1_victim {
            let victim_origin = self.idle_slab.get(slot)?.origin_id;
            Some((victim_origin, self.remove_idle_h1_slot(slot)?))
        } else if let Some((victim_origin, slot)) = mux_victim {
            let victim = self.origins.get_mut(victim_origin)?;
            let conn = victim.mux_slab.remove(slot)?.conn;
            let _ = victim.mux_heap.remove(slot);
            victim.total_conns -= 1;
            self.total_conns -= 1;
            Some((victim_origin, conn))
        } else {
            None
        };
        if let Some((victim_origin, conn)) = victim {
            if victim_origin != origin_id {
                self.cleanup_origin_if_empty(victim_origin);
            }
            on_evict(conn);
        }

        let origin = self.origins.get_mut(origin_id)?;
        origin.connecting_conns += 1;
        origin.total_conns += 1;
        self.total_conns += 1;
        Some(ConnectPermit {
            pool_id: self.pool_id,
            origin_id,
            origin_gen: origin.generation,
        })
    }

    fn get_or_create_origin(&mut self, key: &PoolKey) -> Option<usize> {
        if let Some(&origin_id) = self.origin_index.get(key) {
            return Some(origin_id);
        }
        if self.origins.len() == self.origins.capacity() {
            if self.config.max_origins.is_some() {
                return None;
            }
            self.origins.reserve(1).ok()?;
        }
        self.origin_index.try_reserve(1).ok()?;
        let mut origin = if let Some(mut spare) = self.spare_origins.pop() {
            spare.key = key.clone();
            spare
        } else {
            self.spare_origins
                .try_reserve(self.origins.len().checked_add(1)?)
                .ok()?;
            let mux_capacity = self
                .config
                .max_connections_per_origin
                .min(self.config.max_total_connections);
            OriginState::new(key.clone(), mux_capacity).ok()?
        };
        origin.generation = Self::alloc_gen(&mut self.next_gen);
        let origin_id = self.origins.insert(origin).ok()?;
        self.origin_index.insert(key.clone(), origin_id);
        Some(origin_id)
    }

    fn cleanup_origin_if_empty(&mut self, origin_id: usize) {
        let should_remove = self
            .origins
            .get(origin_id)
            .is_some_and(OriginState::is_empty);
        if should_remove && let Some(removed) = self.origins.remove(origin_id) {
            let _ = self.origin_index.remove(&removed.key);
            self.spare_origins.push(removed);
        }
    }

    fn remove_idle_h1_slot(&mut self, slot: usize) -> Option<T> {
        let origin_id = self.idle_slab.get(slot)?.origin_id;
        let origin = self.origins.get_mut(origin_id)?;
        let unlinked_origin = origin
            .idle_h1
            .unlink(&mut self.idle_slab, slot, |e| &mut e.origin_link);
        debug_assert!(unlinked_origin, "idle slot must unlink from origin list");
        let unlinked_global = self
            .global_lru
            .unlink(&mut self.idle_slab, slot, |e| &mut e.global_lru_link);
        debug_assert!(unlinked_global, "idle slot must unlink from global LRU");
        let removed = self.idle_slab.remove(slot)?;
        origin.total_conns -= 1;
        self.total_conns -= 1;
        Some(removed.conn)
    }

    fn evict_one_global_lru_h1(&mut self) -> Option<T> {
        let slot = self.global_lru.front()?;
        let origin_id = self.idle_slab.get(slot)?.origin_id;
        let conn = self.remove_idle_h1_slot(slot)?;
        self.cleanup_origin_if_empty(origin_id);
        Some(conn)
    }

    fn oldest_idle_mux(&self, only_origin: Option<usize>) -> Option<(usize, usize)> {
        let oldest = |origin: &OriginState<T, W>| {
            origin
                .mux_slab
                .iter()
                .filter(|(_, entry)| entry.active_streams == 0)
                .map(|(slot, entry)| (slot, entry.last_activity_at))
                .min_by_key(|&(_, at)| at)
        };
        if let Some(origin_id) = only_origin {
            return oldest(self.origins.get(origin_id)?).map(|(slot, _)| (origin_id, slot));
        }
        self.origins
            .iter()
            .filter_map(|(origin_id, origin)| {
                oldest(origin).map(|(slot, at)| (origin_id, slot, at))
            })
            .min_by_key(|&(_, _, at)| at)
            .map(|(origin_id, slot, _)| (origin_id, slot))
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

    fn permit_origin<'a>(
        pool_id: u64,
        origins: &'a mut Slab<OriginState<T, W>>,
        permit: &ConnectPermit,
    ) -> Option<&'a mut OriginState<T, W>> {
        if permit.pool_id != pool_id {
            return None;
        }
        origins
            .get_mut(permit.origin_id)
            .filter(|origin| origin.generation == permit.origin_gen && origin.connecting_conns > 0)
    }

    #[inline]
    fn alloc_gen(next_gen: &mut u64) -> u64 {
        let g = *next_gen;
        *next_gen = next_gen.wrapping_add(1).max(1);
        g
    }
}

#[cfg(test)]
#[path = "../../tests/unit/client/pool.rs"]
mod tests;
