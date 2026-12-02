//! Sans-IO HTTP/2 (RFC 9113) and HPACK (RFC 7541) protocol engine.
//!
//! - [`frame`]: 9-byte binary frame parser (incremental, split-invariant, zero-copy [`Piece`]
//!   slicing, modal `CONTINUATION` lock) and zero-copy vectored [`PieceChain`] encoder.
//! - [`hpack`]: RFC 7541 static/dynamic/Huffman HPACK codec (never-indexed sensitive headers) and
//!   RFC 9113 section 8 request/response/trailer header validation.
//! - [`H2Conn`]: pure sans-IO stream multiplexer backed by [`Slab`], [`U32SlotMap`], and an
//!   intrusive [`ListHead`] fair `fair_quantum_bytes` round-robin scheduler, with signed `i32`
//!   send windows, decoupled connection vs stream receive windows, immediate `DATA` padding
//!   credit, [`StreamCredit`] cross-worker recycle wakeups, caller-configured [`H2FloodConfig`]
//!   budgets, and two-phase graceful `GOAWAY`.
//!
//! [`Piece`]: crate::piece::Piece
//! [`PieceChain`]: crate::piece::PieceChain

pub mod frame;
pub mod hpack;

use std::collections::VecDeque;
use std::error::Error;
use std::fmt;
use std::sync::Arc;

use bytes::{BufMut, BytesMut};
use euhedral_data_structures::collections::{ListHead, ListLink, Slab, U32SlotMap};

use crate::error::ProtocolError;
use crate::frame::StreamCredit;
use crate::message::{HeaderList, RequestHead, ResponseHead, status_has_no_body};
use crate::piece::{Piece, PieceChain};

use self::frame::{
    CLIENT_PREFACE, DEFAULT_MAX_CONTINUATION_FRAMES, DEFAULT_MAX_FRAME_SIZE, FRAME_HEADER_LEN,
    Frame, FrameEncoder, FrameParseError, FrameParser, FrameParserConfig, H2ErrorCode,
    MAX_MAX_FRAME_SIZE, MAX_STREAM_ID, Setting, SettingId,
};
use self::hpack::{
    DEFAULT_HEADER_TABLE_SIZE, HpackDecoder, HpackEncoder, RawHeader,
    validate_request_headers_into, validate_response_headers_into, validate_trailers,
};

/// Default RFC 9113 initial flow-control window size (65,535 bytes).
pub const DEFAULT_INITIAL_WINDOW_SIZE: u32 = 65_535;

/// Maximum RFC 9113 flow-control window size (`2^31 - 1`).
pub const MAX_WINDOW_SIZE: u32 = i32::MAX as u32;

/// Deterministic opaque 8-byte payload used by two-phase graceful `GOAWAY` `PING`.
const GRACEFUL_SHUTDOWN_PING_OPAQUE: [u8; 8] = *b"EUH2DRN\0";

/// Endpoint role of an [`H2Conn`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H2Role {
    /// Initiates odd-numbered streams, sends `CLIENT_PREFACE` + `SETTINGS_ENABLE_PUSH = 0`.
    Client = 0,
    /// Accepts odd-numbered client streams, requires exact 24-byte `CLIENT_PREFACE`.
    Server = 1,
}

impl H2Role {
    /// Decodes an [`H2Role`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Client),
            1 => Some(Self::Server),
            _ => None,
        }
    }

    #[inline]
    const fn is_peer_initiated(self, stream_id: u32) -> bool {
        if stream_id == 0 {
            return false;
        }
        match self {
            Self::Server => (stream_id & 1) == 1,
            Self::Client => (stream_id & 1) == 0,
        }
    }
}

/// Lifecycle state of an HTTP/2 stream (RFC 9113 section 5.1).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H2StreamState {
    Idle = 0,
    Open = 1,
    HalfClosedLocal = 2,
    HalfClosedRemote = 3,
    Closed = 4,
}

impl H2StreamState {
    /// Decodes an [`H2StreamState`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Idle),
            1 => Some(Self::Open),
            2 => Some(Self::HalfClosedLocal),
            3 => Some(Self::HalfClosedRemote),
            4 => Some(Self::Closed),
            _ => None,
        }
    }

    #[inline]
    const fn can_send(self) -> bool {
        matches!(self, Self::Open | Self::HalfClosedRemote)
    }

    #[inline]
    const fn can_recv(self) -> bool {
        matches!(self, Self::Open | Self::HalfClosedLocal)
    }
}

/// Caller-configured sliding-credit budgets defending against HTTP/2 control-frame floods.
///
/// Exceeding any budget terminates the connection with `GOAWAY(ENHANCE_YOUR_CALM)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H2FloodConfig {
    /// Maximum net rapid resets (`HEADERS` reset before completion) tolerated.
    pub max_rapid_resets: u32,
    /// Maximum net uncompensated peer `PING` frames tolerated.
    pub max_ping_frames: u32,
    /// Maximum net uncompensated post-handshake peer `SETTINGS` frames tolerated.
    pub max_settings_frames: u32,
    /// Maximum net empty non-`END_STREAM` `DATA` frames tolerated.
    pub max_empty_data_frames: u32,
    /// Maximum net uncompensated `PRIORITY` frames tolerated.
    pub max_priority_frames: u32,
}

impl Default for H2FloodConfig {
    fn default() -> Self {
        Self {
            max_rapid_resets: 100,
            max_ping_frames: 64,
            max_settings_frames: 32,
            max_empty_data_frames: 32,
            max_priority_frames: 128,
        }
    }
}

/// Validation error returned when constructing [`H2Conn`] with out-of-range [`H2Config`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H2ConfigError {
    /// `max_concurrent_streams` was `0` or exceeded `U32SlotMap::MAX_ENTRIES`.
    InvalidMaxConcurrentStreams(u32),
    /// `initial_stream_window_bytes` was `0` or exceeded `2^31 - 1`.
    InvalidInitialStreamWindow(u32),
    /// `conn_recv_window_bytes` was below `65_535` or exceeded `2^31 - 1`.
    InvalidConnRecvWindow(u32),
    /// `conn_window_update_threshold` was `0` or exceeded `conn_recv_window_bytes`.
    InvalidConnWindowThreshold(u32),
    /// `stream_window_update_threshold` was `0` or exceeded `initial_stream_window_bytes`.
    InvalidStreamWindowThreshold(u32),
    /// `max_frame_size` was outside `16_384..=16_777_215`.
    InvalidMaxFrameSize(u32),
    /// `max_header_list_bytes` was `0`.
    ZeroMaxHeaderListBytes,
    /// `max_header_count` was `0`.
    ZeroMaxHeaderCount,
    /// `fair_quantum_bytes` was `0`.
    ZeroFairQuantumBytes,
    /// One of the [`H2FloodConfig`] budgets was `0`.
    ZeroFloodBudget(&'static str),
}

impl fmt::Display for H2ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidMaxConcurrentStreams(v) => {
                write!(f, "invalid max_concurrent_streams: {v}")
            }
            Self::InvalidInitialStreamWindow(v) => {
                write!(
                    f,
                    "invalid initial_stream_window_bytes {v} (expected 1..={MAX_WINDOW_SIZE})"
                )
            }
            Self::InvalidConnRecvWindow(v) => write!(
                f,
                "invalid conn_recv_window_bytes {v} (expected {DEFAULT_INITIAL_WINDOW_SIZE}..={MAX_WINDOW_SIZE})"
            ),
            Self::InvalidConnWindowThreshold(v) => {
                write!(f, "invalid conn_window_update_threshold: {v}")
            }
            Self::InvalidStreamWindowThreshold(v) => {
                write!(f, "invalid stream_window_update_threshold: {v}")
            }
            Self::InvalidMaxFrameSize(v) => write!(
                f,
                "invalid max_frame_size {v} (expected {DEFAULT_MAX_FRAME_SIZE}..={MAX_MAX_FRAME_SIZE})"
            ),
            Self::ZeroMaxHeaderListBytes => f.write_str("max_header_list_bytes must be > 0, got 0"),
            Self::ZeroMaxHeaderCount => f.write_str("max_header_count must be > 0, got 0"),
            Self::ZeroFairQuantumBytes => f.write_str("fair_quantum_bytes must be > 0, got 0"),
            Self::ZeroFloodBudget(field) => write!(f, "flood.{field} must be > 0, got 0"),
        }
    }
}

impl Error for H2ConfigError {}

/// Caller-configurable settings and resource limits for [`H2Conn`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H2Config {
    /// Maximum concurrent open streams permitted (`SETTINGS_MAX_CONCURRENT_STREAMS`).
    pub max_concurrent_streams: u32,
    /// Initial per-stream receive window (`SETTINGS_INITIAL_WINDOW_SIZE`, `1..=2^31 - 1`).
    pub initial_stream_window_bytes: u32,
    /// Target connection-level receive window (`65_535..=2^31 - 1`).
    pub conn_recv_window_bytes: u32,
    /// Accumulated connection bytes before emitting connection `WINDOW_UPDATE`.
    pub conn_window_update_threshold: u32,
    /// Accumulated stream bytes before emitting stream `WINDOW_UPDATE`.
    pub stream_window_update_threshold: u32,
    /// Maximum inbound frame payload length (`SETTINGS_MAX_FRAME_SIZE`, `16_384..=16_777_215`).
    pub max_frame_size: u32,
    /// Maximum decoded header list size (`SETTINGS_MAX_HEADER_LIST_SIZE`, including 32 B/field).
    pub max_header_list_bytes: usize,
    /// Maximum number of header fields per header block.
    pub max_header_count: usize,
    /// Maximum HPACK dynamic table size (`SETTINGS_HEADER_TABLE_SIZE`).
    pub max_hpack_table_bytes: usize,
    /// Maximum consecutive `CONTINUATION` frames per header block.
    pub max_continuation_frames: usize,
    /// Per-turn fair round-robin `DATA` byte quantum per writable stream.
    pub fair_quantum_bytes: u32,
    /// Maximum `1xx` interim responses accepted per client stream.
    pub max_interim_responses: usize,
    /// Maximum cumulative body bytes accepted per inbound stream.
    pub max_body_bytes: u64,
    /// Whether cleartext `h2c` prior-knowledge connections are enabled by the transport driver.
    pub enable_h2c_prior_knowledge: bool,
    /// Sliding-credit budgets for control-frame flood protection.
    pub flood: H2FloodConfig,
}

impl Default for H2Config {
    fn default() -> Self {
        Self {
            max_concurrent_streams: 128,
            initial_stream_window_bytes: DEFAULT_INITIAL_WINDOW_SIZE,
            conn_recv_window_bytes: 1024 * 1024,
            conn_window_update_threshold: 512 * 1024,
            stream_window_update_threshold: 32_768,
            max_frame_size: DEFAULT_MAX_FRAME_SIZE,
            max_header_list_bytes: 64 * 1024,
            max_header_count: 128,
            max_hpack_table_bytes: DEFAULT_HEADER_TABLE_SIZE,
            max_continuation_frames: DEFAULT_MAX_CONTINUATION_FRAMES,
            fair_quantum_bytes: DEFAULT_MAX_FRAME_SIZE,
            max_interim_responses: 4,
            max_body_bytes: 16 * 1024 * 1024,
            enable_h2c_prior_knowledge: false,
            flood: H2FloodConfig::default(),
        }
    }
}

impl H2Config {
    /// Validates every configuration bound at entry.
    pub fn validate(&self) -> Result<(), H2ConfigError> {
        if self.max_concurrent_streams == 0
            || (self.max_concurrent_streams as usize) > U32SlotMap::MAX_ENTRIES
        {
            return Err(H2ConfigError::InvalidMaxConcurrentStreams(
                self.max_concurrent_streams,
            ));
        }
        if self.initial_stream_window_bytes == 0
            || self.initial_stream_window_bytes > MAX_WINDOW_SIZE
        {
            return Err(H2ConfigError::InvalidInitialStreamWindow(
                self.initial_stream_window_bytes,
            ));
        }
        if self.conn_recv_window_bytes < DEFAULT_INITIAL_WINDOW_SIZE
            || self.conn_recv_window_bytes > MAX_WINDOW_SIZE
        {
            return Err(H2ConfigError::InvalidConnRecvWindow(
                self.conn_recv_window_bytes,
            ));
        }
        if self.conn_window_update_threshold == 0
            || self.conn_window_update_threshold > self.conn_recv_window_bytes
        {
            return Err(H2ConfigError::InvalidConnWindowThreshold(
                self.conn_window_update_threshold,
            ));
        }
        if self.stream_window_update_threshold == 0
            || self.stream_window_update_threshold > self.initial_stream_window_bytes
        {
            return Err(H2ConfigError::InvalidStreamWindowThreshold(
                self.stream_window_update_threshold,
            ));
        }
        if !(DEFAULT_MAX_FRAME_SIZE..=MAX_MAX_FRAME_SIZE).contains(&self.max_frame_size) {
            return Err(H2ConfigError::InvalidMaxFrameSize(self.max_frame_size));
        }
        if self.max_header_list_bytes == 0 {
            return Err(H2ConfigError::ZeroMaxHeaderListBytes);
        }
        if self.max_header_count == 0 {
            return Err(H2ConfigError::ZeroMaxHeaderCount);
        }
        if self.fair_quantum_bytes == 0 {
            return Err(H2ConfigError::ZeroFairQuantumBytes);
        }
        if self.flood.max_rapid_resets == 0 {
            return Err(H2ConfigError::ZeroFloodBudget("max_rapid_resets"));
        }
        if self.flood.max_ping_frames == 0 {
            return Err(H2ConfigError::ZeroFloodBudget("max_ping_frames"));
        }
        if self.flood.max_settings_frames == 0 {
            return Err(H2ConfigError::ZeroFloodBudget("max_settings_frames"));
        }
        if self.flood.max_empty_data_frames == 0 {
            return Err(H2ConfigError::ZeroFloodBudget("max_empty_data_frames"));
        }
        if self.flood.max_priority_frames == 0 {
            return Err(H2ConfigError::ZeroFloodBudget("max_priority_frames"));
        }
        Ok(())
    }
}

/// Connection-fatal protocol error returned by [`H2Conn::feed`].
///
/// Before returning `Err`, [`H2Conn`] queues the corresponding `GOAWAY` frame so the caller can
/// flush it via [`H2Conn::poll_write`] before closing the transport.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H2ConnError {
    pub code: H2ErrorCode,
    pub reason: &'static str,
}

impl H2ConnError {
    #[inline]
    const fn new(code: H2ErrorCode, reason: &'static str) -> Self {
        Self { code, reason }
    }
}

impl fmt::Display for H2ConnError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "HTTP/2 connection error ({}): {}",
            self.code, self.reason
        )
    }
}

impl Error for H2ConnError {}

/// Refusal returned by local outbound send operations on [`H2Conn`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H2SendError {
    /// Operation is not valid for this [`H2Role`].
    WrongRole,
    /// Connection is closed, failed, or draining new outbound streams.
    ConnectionClosed,
    /// Peer `SETTINGS_MAX_CONCURRENT_STREAMS` or local stream slab cap reached.
    MaxConcurrentStreamsReached,
    /// Stream identifier space exhausted (`> 2^31 - 1`).
    StreamIdExhausted,
    /// Target stream does not exist or is already closed.
    StreamNotFound(u32),
    /// Target stream cannot accept this operation in its current state.
    InvalidStreamState(u32),
    /// Invalid response status (e.g., `101` or non-`1xx` for interim / `1xx` for final).
    InvalidStatus(u16),
}

impl fmt::Display for H2SendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for H2SendError {}

/// Protocol event emitted by [`H2Conn::feed`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum H2Event {
    /// Peer acknowledged our `SETTINGS` frame.
    SettingsAcknowledged,
    /// Peer sent a new `SETTINGS` frame (already applied and `SETTINGS ACK` queued).
    RemoteSettingsUpdated,
    /// Server received validated request headers on `stream_id`.
    RequestHeaders {
        stream_id: u32,
        head: RequestHead,
        end_stream: bool,
    },
    /// Client received an informational `1xx` response head (`status != 101`).
    InterimResponse { stream_id: u32, head: ResponseHead },
    /// Client received final response headers on `stream_id`.
    ResponseHeaders {
        stream_id: u32,
        head: ResponseHead,
        end_stream: bool,
    },
    /// Received validated `DATA` payload bytes on `stream_id`.
    Data {
        stream_id: u32,
        data: Piece,
        end_stream: bool,
    },
    /// Received validated trailing headers terminating the remote half of `stream_id`.
    Trailers {
        stream_id: u32,
        trailers: HeaderList,
    },
    /// Stream was reset by the peer or by local stream-level protocol enforcement.
    StreamReset {
        stream_id: u32,
        error: ProtocolError,
        raw_code: u32,
    },
    /// Peer sent a `GOAWAY` frame.
    GoAway {
        last_stream_id: u32,
        error: ProtocolError,
        raw_code: u32,
        debug_data: Piece,
    },
    /// Peer acknowledged a `PING` frame.
    PingAck { opaque: [u8; 8] },
}

#[derive(Clone, Debug)]
enum QueuedHeaderBlock {
    Request {
        head: RequestHead,
        end_stream: bool,
    },
    Response {
        head: ResponseHead,
        end_stream: bool,
    },
}

#[derive(Debug)]
struct H2Stream {
    stream_id: u32,
    state: H2StreamState,
    send_window: i32,
    recv_window: i32,
    recv_window_pending_credit: u32,
    stream_credit: Option<Arc<StreamCredit>>,
    remaining_content_length: Option<u64>,
    received_body_bytes: u64,
    is_head_request: bool,
    no_body_expected: bool,
    interim_responses_seen: usize,
    final_head_received: bool,
    local_head_sent: bool,
    wire_opened: bool,
    local_end_stream_queued: bool,
    local_end_stream_sent: bool,
    outbound_head: Option<QueuedHeaderBlock>,
    extra_outbound_headers: VecDeque<QueuedHeaderBlock>,
    outbound_data: PieceChain,
    outbound_trailers: Option<HeaderList>,
    writable_link: ListLink,
}

impl H2Stream {
    fn new(stream_id: u32, send_window: i32, recv_window: i32, is_head_request: bool) -> Self {
        Self {
            stream_id,
            state: H2StreamState::Open,
            send_window,
            recv_window,
            recv_window_pending_credit: 0,
            stream_credit: None,
            remaining_content_length: None,
            received_body_bytes: 0,
            is_head_request,
            no_body_expected: is_head_request,
            interim_responses_seen: 0,
            final_head_received: false,
            local_head_sent: false,
            wire_opened: false,
            local_end_stream_queued: false,
            local_end_stream_sent: false,
            outbound_head: None,
            extra_outbound_headers: VecDeque::new(),
            outbound_data: PieceChain::empty(),
            outbound_trailers: None,
            writable_link: ListLink::new(),
        }
    }

    #[inline]
    fn has_outbound_headers(&self) -> bool {
        self.outbound_head.is_some() || !self.extra_outbound_headers.is_empty()
    }

    #[inline]
    fn push_outbound_header(&mut self, block: QueuedHeaderBlock) {
        if self.outbound_head.is_none() && self.extra_outbound_headers.is_empty() {
            self.outbound_head = Some(block);
        } else {
            self.extra_outbound_headers.push_back(block);
        }
    }

    #[inline]
    fn pop_outbound_header(&mut self) -> Option<QueuedHeaderBlock> {
        if let Some(first) = self.outbound_head.take() {
            return Some(first);
        }
        self.extra_outbound_headers.pop_front()
    }

    /// Returns `true` when this stream has non-flow-controlled frames queued (`HEADERS`,
    /// `trailers` after empty data, or an empty `DATA(END_STREAM)`).
    #[inline]
    fn has_non_windowed_work(&self) -> bool {
        if self.has_outbound_headers() {
            return true;
        }
        if self.outbound_data.is_empty() {
            if self.outbound_trailers.is_some() {
                return true;
            }
            if self.local_end_stream_queued && !self.local_end_stream_sent {
                return true;
            }
        }
        false
    }

    /// Returns `true` when this stream should be linked in `H2Conn::writable`.
    #[inline]
    fn is_writable(&self) -> bool {
        if self.has_non_windowed_work() {
            return true;
        }
        !self.outbound_data.is_empty() && self.send_window > 0
    }

    #[inline]
    fn mark_local_end_stream(&mut self) {
        self.local_end_stream_sent = true;
        self.state = match self.state {
            H2StreamState::Open => H2StreamState::HalfClosedLocal,
            H2StreamState::HalfClosedRemote => H2StreamState::Closed,
            other => other,
        };
    }

    #[inline]
    fn mark_remote_end_stream(&mut self) {
        self.state = match self.state {
            H2StreamState::Open => H2StreamState::HalfClosedRemote,
            H2StreamState::HalfClosedLocal => H2StreamState::Closed,
            other => other,
        };
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HandshakeState {
    /// Server: matching incoming 24-byte `CLIENT_PREFACE`.
    ReadingClientPreface { matched: usize },
    /// Both roles: waiting for peer's opening non-ACK `SETTINGS` frame.
    AwaitingPeerSettings,
    /// Handshake complete.
    Established,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GoAwayPhase {
    None,
    Phase1PingSent { ping_opaque: [u8; 8] },
    Phase2FinalSent { last_stream_id: u32 },
}

#[derive(Debug)]
struct PendingHeaderBlock {
    stream_id: u32,
    end_stream: bool,
    buf: BytesMut,
}

#[derive(Clone, Copy, Debug, Default)]
struct FloodCounters {
    rapid_resets: u32,
    pings: u32,
    settings: u32,
    empty_data: u32,
    priorities: u32,
}

impl FloodCounters {
    #[inline]
    fn credit_progress(&mut self) {
        self.pings = self.pings.saturating_sub(1);
        self.settings = self.settings.saturating_sub(1);
        self.priorities = self.priorities.saturating_sub(1);
    }

    #[inline]
    fn credit_stream_completed(&mut self) {
        self.rapid_resets = self.rapid_resets.saturating_sub(1);
    }

    #[inline]
    fn credit_non_empty_data(&mut self) {
        self.empty_data = self.empty_data.saturating_sub(1);
        self.credit_progress();
    }
}

/// Pure sans-IO RFC 9113 HTTP/2 multiplexed connection engine.
///
/// Plain single-owner structure (`ES-20`): all mutations require `&mut self`, zero locks or clocks
/// on the data path, zero steady-state allocations for stream table lookup and fair scheduling.
#[derive(Debug)]
pub struct H2Conn {
    role: H2Role,
    config: H2Config,
    handshake: HandshakeState,
    parser: FrameParser,
    encoder: FrameEncoder,
    hpack_dec: HpackDecoder,
    hpack_enc: HpackEncoder,
    raw_headers_scratch: Vec<RawHeader>,
    recycled_headers: Option<HeaderList>,
    pending_headers: Option<PendingHeaderBlock>,

    // Zero-allocation stream multiplexing structures.
    streams: Slab<H2Stream>,
    stream_map: U32SlotMap,
    writable: ListHead,

    // Stream ID tracking.
    next_local_stream_id: u32,
    last_peer_stream_id: u32,
    highest_refused_peer_stream_id: u32,

    // Peer-negotiated and active local limits (local limits take effect on SETTINGS ACK).
    local_settings_acked: bool,
    active_local_initial_window_size: u32,
    peer_max_frame_size: u32,
    peer_max_concurrent_streams: u32,
    peer_initial_window_size: u32,

    // Signed connection flow control.
    conn_send_window: i32,
    conn_recv_window: i32,
    conn_recv_window_credit: u32,

    // Outbound control & staged wire buffer.
    control_out: PieceChain,
    staged_wire: PieceChain,

    // Flood protection and shutdown state.
    flood: FloodCounters,
    goaway_phase: GoAwayPhase,
    peer_goaway: Option<(u32, ProtocolError)>,
    fatal_error: Option<H2ConnError>,
}

impl H2Conn {
    /// Creates a new sans-IO HTTP/2 connection after validating `config`.
    pub fn new(role: H2Role, config: H2Config) -> Result<Self, H2ConfigError> {
        config.validate()?;

        let parser = FrameParser::new(FrameParserConfig {
            local_max_frame_size: config.max_frame_size,
            max_continuation_frames: config.max_continuation_frames,
            max_header_block_bytes: config.max_header_list_bytes,
        })
        .expect("validated H2Config always produces a valid FrameParserConfig");

        let cap = config.max_concurrent_streams as usize;
        let stream_map = U32SlotMap::with_max_entries(cap)
            .expect("validated max_concurrent_streams fits U32SlotMap");

        let mut encoder = FrameEncoder::new();
        let mut control_out = PieceChain::empty();

        let handshake = match role {
            H2Role::Client => {
                encoder.encode_preface(&mut control_out);
                let settings = [
                    Setting::known(
                        SettingId::HeaderTableSize,
                        config.max_hpack_table_bytes.min(u32::MAX as usize) as u32,
                    ),
                    Setting::known(SettingId::EnablePush, 0),
                    Setting::known(
                        SettingId::MaxConcurrentStreams,
                        config.max_concurrent_streams,
                    ),
                    Setting::known(
                        SettingId::InitialWindowSize,
                        config.initial_stream_window_bytes,
                    ),
                    Setting::known(SettingId::MaxFrameSize, config.max_frame_size),
                    Setting::known(
                        SettingId::MaxHeaderListSize,
                        config.max_header_list_bytes.min(u32::MAX as usize) as u32,
                    ),
                ];
                encoder
                    .encode_settings(&settings, &mut control_out)
                    .expect("opening client SETTINGS always fits");
                HandshakeState::AwaitingPeerSettings
            }
            H2Role::Server => {
                let settings = [
                    Setting::known(
                        SettingId::HeaderTableSize,
                        config.max_hpack_table_bytes.min(u32::MAX as usize) as u32,
                    ),
                    Setting::known(
                        SettingId::MaxConcurrentStreams,
                        config.max_concurrent_streams,
                    ),
                    Setting::known(
                        SettingId::InitialWindowSize,
                        config.initial_stream_window_bytes,
                    ),
                    Setting::known(SettingId::MaxFrameSize, config.max_frame_size),
                    Setting::known(
                        SettingId::MaxHeaderListSize,
                        config.max_header_list_bytes.min(u32::MAX as usize) as u32,
                    ),
                ];
                encoder
                    .encode_settings(&settings, &mut control_out)
                    .expect("opening server SETTINGS always fits");
                HandshakeState::ReadingClientPreface { matched: 0 }
            }
        };

        if config.conn_recv_window_bytes > DEFAULT_INITIAL_WINDOW_SIZE {
            let delta = config.conn_recv_window_bytes - DEFAULT_INITIAL_WINDOW_SIZE;
            encoder
                .encode_window_update(0, delta, &mut control_out)
                .expect("validated conn_recv_window delta fits");
        }

        let next_local_stream_id = match role {
            H2Role::Client => 1,
            H2Role::Server => 2,
        };

        Ok(Self {
            role,
            config,
            handshake,
            parser,
            encoder,
            // Keep RFC 9113 default HPACK table size (4096) and stream initial window (65_535)
            // active until the peer acknowledges our opening SETTINGS frame.
            hpack_dec: HpackDecoder::new(
                DEFAULT_HEADER_TABLE_SIZE,
                config.max_header_list_bytes,
                config.max_header_count,
            ),
            hpack_enc: HpackEncoder::new(DEFAULT_HEADER_TABLE_SIZE, config.max_hpack_table_bytes),
            raw_headers_scratch: Vec::with_capacity(32),
            recycled_headers: None,
            pending_headers: None,
            streams: Slab::with_capacity(cap),
            stream_map,
            writable: ListHead::new(),
            next_local_stream_id,
            last_peer_stream_id: 0,
            highest_refused_peer_stream_id: 0,
            local_settings_acked: false,
            active_local_initial_window_size: DEFAULT_INITIAL_WINDOW_SIZE,
            peer_max_frame_size: DEFAULT_MAX_FRAME_SIZE,
            peer_max_concurrent_streams: u32::MAX,
            peer_initial_window_size: DEFAULT_INITIAL_WINDOW_SIZE,
            conn_send_window: DEFAULT_INITIAL_WINDOW_SIZE as i32,
            conn_recv_window: config.conn_recv_window_bytes as i32,
            conn_recv_window_credit: 0,
            control_out,
            staged_wire: PieceChain::empty(),
            flood: FloodCounters::default(),
            goaway_phase: GoAwayPhase::None,
            peer_goaway: None,
            fatal_error: None,
        })
    }

    /// Returns this connection's [`H2Role`].
    #[inline]
    pub const fn role(&self) -> H2Role {
        self.role
    }

    /// Returns a cleared [`HeaderList`] back to this connection so the next decoded request or
    /// response head can reuse its backing `Vec` capacity with zero allocation.
    #[inline]
    pub fn recycle_headers(&mut self, mut headers: HeaderList) {
        headers.clear();
        if headers.capacity() > 0 {
            self.recycled_headers = Some(headers);
        }
    }

    /// Returns the validated [`H2Config`].
    #[inline]
    pub const fn config(&self) -> &H2Config {
        &self.config
    }

    /// Returns the number of currently active (non-closed) streams.
    #[inline]
    pub fn active_stream_count(&self) -> usize {
        self.streams.len()
    }

    /// Returns the current connection-level send flow-control window.
    #[inline]
    pub const fn conn_send_window(&self) -> i32 {
        self.conn_send_window
    }

    /// Returns the current connection-level receive flow-control window.
    #[inline]
    pub const fn conn_recv_window(&self) -> i32 {
        self.conn_recv_window
    }

    /// Returns the signed send window of `stream_id`, or `None` if not active.
    #[inline]
    pub fn stream_send_window(&self, stream_id: u32) -> Option<i32> {
        let slot = self.stream_map.get(stream_id)?;
        self.streams.get(slot).map(|s| s.send_window)
    }

    /// Returns the receive window of `stream_id`, or `None` if not active.
    #[inline]
    pub fn stream_recv_window(&self, stream_id: u32) -> Option<i32> {
        let slot = self.stream_map.get(stream_id)?;
        self.streams.get(slot).map(|s| s.recv_window)
    }

    /// Returns the lifecycle [`H2StreamState`] of `stream_id`, or `None` if not active.
    #[inline]
    pub fn stream_state(&self, stream_id: u32) -> Option<H2StreamState> {
        let slot = self.stream_map.get(stream_id)?;
        self.streams.get(slot).map(|s| s.state)
    }

    /// Returns the peer's advertised `SETTINGS_MAX_FRAME_SIZE`.
    #[inline]
    pub const fn peer_max_frame_size(&self) -> u32 {
        self.peer_max_frame_size
    }

    /// Returns the peer's advertised `SETTINGS_MAX_CONCURRENT_STREAMS`.
    #[inline]
    pub const fn peer_max_concurrent_streams(&self) -> u32 {
        self.peer_max_concurrent_streams
    }

    /// Returns the peer's advertised `SETTINGS_INITIAL_WINDOW_SIZE`.
    #[inline]
    pub const fn peer_initial_window_size(&self) -> u32 {
        self.peer_initial_window_size
    }

    /// Returns the highest peer-initiated stream ID accepted so far.
    #[inline]
    pub const fn last_peer_stream_id(&self) -> u32 {
        self.last_peer_stream_id
    }

    /// Returns `true` if a fatal connection error has occurred.
    #[inline]
    pub const fn is_closed(&self) -> bool {
        self.fatal_error.is_some()
    }

    /// Returns the peer's `GOAWAY` `(last_stream_id, error)` if one was received.
    #[inline]
    pub const fn goaway_received(&self) -> Option<(u32, ProtocolError)> {
        self.peer_goaway
    }

    /// Returns `true` when graceful shutdown completed (`GOAWAY` phase 2 sent or peer `GOAWAY`
    /// received), no streams remain active, and all outbound bytes have been flushed.
    #[inline]
    pub fn is_drained(&self) -> bool {
        let shutting_down = matches!(self.goaway_phase, GoAwayPhase::Phase2FinalSent { .. })
            || self.peer_goaway.is_some()
            || self.fatal_error.is_some();
        shutting_down && self.streams.is_empty() && !self.has_pending_write()
    }

    /// Returns `true` when [`poll_write`](Self::poll_write) can emit bytes.
    #[inline]
    pub fn has_pending_write(&self) -> bool {
        if !self.staged_wire.is_empty() || !self.control_out.is_empty() {
            return true;
        }
        if self.fatal_error.is_some() {
            return false;
        }
        if self.writable.is_empty() {
            return false;
        }
        if self.conn_send_window > 0 {
            return true;
        }
        // Even with conn_send_window <= 0, non-windowed HEADERS/trailers/empty-END_STREAM can send.
        for (_, stream) in self.streams.iter() {
            if stream.has_non_windowed_work() {
                return true;
            }
        }
        false
    }

    /// Attaches a shared cross-worker [`StreamCredit`] tracker to an active stream.
    ///
    /// Returns `true` if `stream_id` was found and attached, `false` otherwise.
    pub fn attach_stream_credit(&mut self, stream_id: u32, credit: Arc<StreamCredit>) -> bool {
        let Some(slot) = self.stream_map.get(stream_id) else {
            return false;
        };
        let Some(stream) = self.streams.get_mut(slot) else {
            return false;
        };
        stream.stream_credit = Some(credit);
        true
    }

    /// Drains recycled payload bytes from the stream's attached [`StreamCredit`] (populated by
    /// worker `HttpFrame::do_finally`) and applies them to the stream receive window, emitting
    /// stream `WINDOW_UPDATE` once crossing `stream_window_update_threshold`.
    pub fn drain_stream_credit(&mut self, stream_id: u32) -> u32 {
        let recycled = {
            let Some(slot) = self.stream_map.get(stream_id) else {
                return 0;
            };
            let Some(stream) = self.streams.get(slot) else {
                return 0;
            };
            let Some(credit) = &stream.stream_credit else {
                return 0;
            };
            credit.take_recycled_bytes()
        };
        if recycled > 0 {
            self.credit_stream_recv(stream_id, recycled);
        }
        recycled
    }

    /// Credits `consumed_bytes` back to `stream_id`'s receive window after downstream consumption.
    ///
    /// Once accumulated credited bytes (plus any immediately credited padding bytes) reach
    /// `config.stream_window_update_threshold`, queues a stream `WINDOW_UPDATE` frame.
    pub fn credit_stream_recv(&mut self, stream_id: u32, consumed_bytes: u32) {
        if consumed_bytes == 0 || self.fatal_error.is_some() {
            return;
        }
        let Some(slot) = self.stream_map.get(stream_id) else {
            return;
        };
        let emit_inc = {
            let Some(stream) = self.streams.get_mut(slot) else {
                return;
            };
            if !stream.state.can_recv() {
                return;
            }
            stream.recv_window_pending_credit = stream
                .recv_window_pending_credit
                .saturating_add(consumed_bytes);
            if stream.recv_window_pending_credit >= self.config.stream_window_update_threshold {
                let headroom = (i64::from(MAX_WINDOW_SIZE) - i64::from(stream.recv_window))
                    .clamp(0, i64::from(MAX_WINDOW_SIZE)) as u32;
                let inc = stream.recv_window_pending_credit.min(headroom);
                if inc > 0 {
                    stream.recv_window_pending_credit -= inc;
                    stream.recv_window = (i64::from(stream.recv_window) + i64::from(inc)) as i32;
                    Some(inc)
                } else {
                    stream.recv_window_pending_credit = 0;
                    None
                }
            } else {
                None
            }
        };
        if let Some(inc) = emit_inc {
            let _ = self
                .encoder
                .encode_window_update(stream_id, inc, &mut self.control_out);
        }
    }

    /// Returns the IDs of all currently active streams on this connection.
    pub fn active_stream_ids(&self) -> Vec<u32> {
        self.streams.iter().map(|(_, s)| s.stream_id).collect()
    }

    /// Initiates RFC 9113 section 6.8 two-phase graceful `GOAWAY` shutdown (idempotent).
    ///
    /// Phase 1 queues `GOAWAY(last_stream_id = (1 << 31) - 1, NO_ERROR)` followed by a sentinel
    /// `PING`. Upon receiving the matching `PING ACK` (or calling
    /// [`finalize_graceful_shutdown`](Self::finalize_graceful_shutdown)), Phase 2 queues the final
    /// `GOAWAY(last_stream_id = last_peer_stream_id, NO_ERROR)` and refuses higher streams with
    /// `RST_STREAM(REFUSED_STREAM)`.
    pub fn start_graceful_shutdown(&mut self) {
        if self.fatal_error.is_some() || !matches!(self.goaway_phase, GoAwayPhase::None) {
            return;
        }
        let _ = self.encoder.encode_goaway(
            MAX_STREAM_ID,
            H2ErrorCode::NoError as u32,
            Piece::default(),
            &mut self.control_out,
        );
        self.encoder
            .encode_ping(false, GRACEFUL_SHUTDOWN_PING_OPAQUE, &mut self.control_out);
        self.goaway_phase = GoAwayPhase::Phase1PingSent {
            ping_opaque: GRACEFUL_SHUTDOWN_PING_OPAQUE,
        };
    }

    /// Completes Phase 2 of graceful `GOAWAY` shutdown (for example when `goaway_rtt_grace`
    /// expires before the peer's `PING ACK` arrives), queuing final
    /// `GOAWAY(last_peer_stream_id, NO_ERROR)` and refusing higher streams with `REFUSED_STREAM`.
    ///
    /// Idempotent: returns the frozen `last_stream_id` if Phase 2 was already sent.
    pub fn finalize_graceful_shutdown(&mut self) -> u32 {
        if let GoAwayPhase::Phase2FinalSent { last_stream_id } = self.goaway_phase {
            return last_stream_id;
        }
        let final_last = self.last_peer_stream_id;
        if self.fatal_error.is_none() {
            let _ = self.encoder.encode_goaway(
                final_last,
                H2ErrorCode::NoError as u32,
                Piece::default(),
                &mut self.control_out,
            );
        }
        self.goaway_phase = GoAwayPhase::Phase2FinalSent {
            last_stream_id: final_last,
        };
        final_last
    }

    /// Queues an outbound `PING` frame with caller-chosen `opaque` payload.
    pub fn send_ping(&mut self, opaque: [u8; 8]) -> Result<(), H2SendError> {
        if self.fatal_error.is_some() {
            return Err(H2SendError::ConnectionClosed);
        }
        self.encoder
            .encode_ping(false, opaque, &mut self.control_out);
        Ok(())
    }

    /// Client-only: opens a new odd-numbered request stream and queues its encoded `HEADERS`.
    pub fn open_request(
        &mut self,
        head: &RequestHead,
        end_stream: bool,
    ) -> Result<u32, H2SendError> {
        if self.role != H2Role::Client {
            return Err(H2SendError::WrongRole);
        }
        if self.fatal_error.is_some()
            || self.peer_goaway.is_some()
            || !matches!(self.goaway_phase, GoAwayPhase::None)
        {
            return Err(H2SendError::ConnectionClosed);
        }
        if (self.streams.len() as u32) >= self.peer_max_concurrent_streams
            || self.stream_map.len() >= self.stream_map.max_entries()
        {
            return Err(H2SendError::MaxConcurrentStreamsReached);
        }
        let stream_id = self.next_local_stream_id;
        if stream_id > MAX_STREAM_ID {
            return Err(H2SendError::StreamIdExhausted);
        }
        self.next_local_stream_id = stream_id.saturating_add(2);

        let is_head = head.method.as_str() == "HEAD";
        let mut stream = H2Stream::new(
            stream_id,
            self.peer_initial_window_size as i32,
            self.active_local_initial_window_size as i32,
            is_head,
        );
        stream.local_head_sent = true;
        stream.local_end_stream_queued = end_stream;
        stream.push_outbound_header(QueuedHeaderBlock::Request {
            head: head.clone(),
            end_stream,
        });

        let slot = self.streams.insert(stream);
        self.stream_map
            .insert(stream_id, slot)
            .expect("capacity checked above");
        self.link_writable(slot);
        Ok(stream_id)
    }

    /// Server-only: queues an informational `1xx` (`status != 101`) response head on `stream_id`.
    pub fn send_interim_response(
        &mut self,
        stream_id: u32,
        head: &ResponseHead,
    ) -> Result<(), H2SendError> {
        if self.role != H2Role::Server {
            return Err(H2SendError::WrongRole);
        }
        if self.fatal_error.is_some() {
            return Err(H2SendError::ConnectionClosed);
        }
        if !(100..200).contains(&head.status) || head.status == 101 {
            return Err(H2SendError::InvalidStatus(head.status));
        }
        let slot = self
            .stream_map
            .get(stream_id)
            .ok_or(H2SendError::StreamNotFound(stream_id))?;
        {
            let stream = self
                .streams
                .get(slot)
                .ok_or(H2SendError::StreamNotFound(stream_id))?;
            if !stream.state.can_send() || stream.local_head_sent {
                return Err(H2SendError::InvalidStreamState(stream_id));
            }
        }
        let stream = self
            .streams
            .get_mut(slot)
            .expect("validated slot must exist");
        stream.push_outbound_header(QueuedHeaderBlock::Response {
            head: head.clone(),
            end_stream: false,
        });
        self.link_writable(slot);
        Ok(())
    }

    /// Server-only: queues a final (`200..600`) response head on `stream_id`.
    pub fn send_response(
        &mut self,
        stream_id: u32,
        head: &ResponseHead,
        end_stream: bool,
    ) -> Result<(), H2SendError> {
        if self.role != H2Role::Server {
            return Err(H2SendError::WrongRole);
        }
        if self.fatal_error.is_some() {
            return Err(H2SendError::ConnectionClosed);
        }
        if !(200..600).contains(&head.status) {
            return Err(H2SendError::InvalidStatus(head.status));
        }
        let slot = self
            .stream_map
            .get(stream_id)
            .ok_or(H2SendError::StreamNotFound(stream_id))?;
        let effective_end_stream = {
            let stream = self
                .streams
                .get(slot)
                .ok_or(H2SendError::StreamNotFound(stream_id))?;
            if !stream.state.can_send() || stream.local_head_sent {
                return Err(H2SendError::InvalidStreamState(stream_id));
            }
            end_stream || stream.is_head_request || status_has_no_body(head.status)
        };
        let stream = self
            .streams
            .get_mut(slot)
            .expect("validated slot must exist");
        stream.local_head_sent = true;
        stream.local_end_stream_queued = effective_end_stream;
        stream.push_outbound_header(QueuedHeaderBlock::Response {
            head: head.clone(),
            end_stream: effective_end_stream,
        });
        self.link_writable(slot);
        Ok(())
    }

    /// Queues outbound body `data` pieces (zero-copy) and optional `end_stream` on `stream_id`.
    pub fn send_data(
        &mut self,
        stream_id: u32,
        data: PieceChain,
        end_stream: bool,
    ) -> Result<(), H2SendError> {
        if self.fatal_error.is_some() {
            return Err(H2SendError::ConnectionClosed);
        }
        let slot = self
            .stream_map
            .get(stream_id)
            .ok_or(H2SendError::StreamNotFound(stream_id))?;
        let should_link = {
            let stream = self
                .streams
                .get_mut(slot)
                .ok_or(H2SendError::StreamNotFound(stream_id))?;
            if !stream.state.can_send() || !stream.local_head_sent || stream.local_end_stream_queued
            {
                return Err(H2SendError::InvalidStreamState(stream_id));
            }
            stream.outbound_data.push_chain(data);
            if end_stream {
                stream.local_end_stream_queued = true;
            }
            stream.is_writable()
        };
        if should_link {
            self.link_writable(slot);
        }
        Ok(())
    }

    /// Queues outbound trailing headers (always carrying `END_STREAM`) on `stream_id`.
    pub fn send_trailers(
        &mut self,
        stream_id: u32,
        trailers: &HeaderList,
    ) -> Result<(), H2SendError> {
        if self.fatal_error.is_some() {
            return Err(H2SendError::ConnectionClosed);
        }
        let slot = self
            .stream_map
            .get(stream_id)
            .ok_or(H2SendError::StreamNotFound(stream_id))?;
        {
            let stream = self
                .streams
                .get(slot)
                .ok_or(H2SendError::StreamNotFound(stream_id))?;
            if !stream.state.can_send() || !stream.local_head_sent || stream.local_end_stream_queued
            {
                return Err(H2SendError::InvalidStreamState(stream_id));
            }
        }
        let should_link = {
            let stream = self
                .streams
                .get_mut(slot)
                .expect("validated slot must exist");
            stream.outbound_trailers = Some(trailers.clone());
            stream.local_end_stream_queued = true;
            stream.is_writable()
        };
        if should_link {
            self.link_writable(slot);
        }
        Ok(())
    }

    /// Locally resets an active stream with `RST_STREAM(code)` and removes it from the table.
    ///
    /// If the stream was opened locally and its initial `HEADERS` have not yet been written to the
    /// wire, the stream is removed silently without emitting `RST_STREAM` on an idle stream.
    pub fn reset_stream(&mut self, stream_id: u32, code: H2ErrorCode) -> Result<(), H2SendError> {
        if self.fatal_error.is_some() {
            return Err(H2SendError::ConnectionClosed);
        }
        let slot = self
            .stream_map
            .get(stream_id)
            .ok_or(H2SendError::StreamNotFound(stream_id))?;
        let wire_opened = self.streams.get(slot).is_some_and(|s| s.wire_opened);
        self.remove_stream(stream_id);
        if wire_opened {
            let _ = self
                .encoder
                .encode_rst_stream(stream_id, code as u32, &mut self.control_out);
        }
        Ok(())
    }

    /// Feeds incoming wire bytes into the connection state machine, appending emitted [`H2Event`]s
    /// to `events`.
    pub fn feed(&mut self, mut piece: Piece, events: &mut Vec<H2Event>) -> Result<(), H2ConnError> {
        if let Some(err) = self.fatal_error {
            return Err(err);
        }

        // Phase 1 (Server only): exact incremental 24-byte CLIENT_PREFACE verification.
        if let HandshakeState::ReadingClientPreface { mut matched } = self.handshake {
            let need = CLIENT_PREFACE.len() - matched;
            let check_len = piece.len().min(need);
            let slice = &piece.as_slice()[..check_len];
            for &b in slice {
                if b != CLIENT_PREFACE[matched] {
                    return Err(self.fail_connection(
                        H2ErrorCode::ProtocolError,
                        "invalid HTTP/2 client connection preface",
                    ));
                }
                matched += 1;
            }
            let _ = piece.split_to(check_len);
            if matched < CLIENT_PREFACE.len() {
                self.handshake = HandshakeState::ReadingClientPreface { matched };
                return Ok(());
            }
            self.handshake = HandshakeState::AwaitingPeerSettings;
        }

        if !piece.is_empty() {
            self.parser.push(piece);
        }

        loop {
            let frame = match self.parser.next_frame() {
                Ok(Some(f)) => f,
                Ok(None) => return Ok(()),
                Err(err) => {
                    if let Some(stream_id) = err.stream_id {
                        if self.handshake == HandshakeState::AwaitingPeerSettings {
                            return Err(self.fail_connection(
                                H2ErrorCode::ProtocolError,
                                "expected initial peer SETTINGS frame",
                            ));
                        }
                        self.reset_active_stream(stream_id, err.code, events);
                        continue;
                    }
                    return Err(self.fail_frame_parse(err));
                }
            };

            if self.handshake == HandshakeState::AwaitingPeerSettings {
                match &frame {
                    Frame::Settings { ack: false, .. } => {
                        self.handshake = HandshakeState::Established;
                    }
                    _ => {
                        return Err(self.fail_connection(
                            H2ErrorCode::ProtocolError,
                            "expected initial peer SETTINGS frame",
                        ));
                    }
                }
            }

            self.handle_frame(frame, events)?;
        }
    }

    /// Writes up to `max_bytes` of outbound HTTP/2 wire frames into `out`, prioritizing control
    /// frames first and then fair `fair_quantum_bytes` round-robin across writable streams.
    ///
    /// Returns the exact number of bytes appended to `out`.
    pub fn poll_write(&mut self, out: &mut PieceChain, max_bytes: usize) -> usize {
        if max_bytes == 0 {
            return 0;
        }

        let mut written = 0usize;

        // 1. Drain any previously staged partial frame bytes first (preserves wire framing order).
        if !self.staged_wire.is_empty() {
            let take = self.staged_wire.take_prefix(max_bytes);
            written += take.len_bytes();
            out.push_chain(take);
            if written >= max_bytes {
                return written;
            }
        }

        // 2. Emit pending control frames (preface, SETTINGS, PING, WINDOW_UPDATE, RST_STREAM, GOAWAY).
        if !self.control_out.is_empty() {
            let take = self.control_out.take_prefix(max_bytes - written);
            written += take.len_bytes();
            out.push_chain(take);
            if written >= max_bytes {
                return written;
            }
        }

        if self.fatal_error.is_some() {
            return written;
        }

        // 3. Fair round-robin over writable streams via intrusive `ListHead`.
        let mut skipped_for_conn_window = 0usize;
        while written < max_bytes && !self.writable.is_empty() {
            let current_len = self.writable.len();
            if skipped_for_conn_window >= current_len {
                break;
            }
            let Some(slot) = self
                .writable
                .pop_front(&mut self.streams, |s| &mut s.writable_link)
            else {
                break;
            };

            let remaining = max_bytes - written;
            let (stream_id, has_headers, has_data, send_window, has_trailers, need_empty_eos) = {
                let s = self
                    .streams
                    .get(slot)
                    .expect("writable list slot must exist");
                (
                    s.stream_id,
                    s.has_outbound_headers(),
                    !s.outbound_data.is_empty(),
                    s.send_window,
                    s.outbound_trailers.is_some(),
                    s.local_end_stream_queued && !s.local_end_stream_sent,
                )
            };

            if has_headers {
                let queued = self
                    .streams
                    .get_mut(slot)
                    .expect("slot exists")
                    .pop_outbound_header()
                    .expect("checked non-empty");
                // Encode HPACK strictly at wire-emission time so dynamic table order matches
                // exact wire frame order across multiplexed streams and cancellations.
                let (block, end_stream) = match queued {
                    QueuedHeaderBlock::Request { head, end_stream } => {
                        (self.hpack_enc.encode_request(&head), end_stream)
                    }
                    QueuedHeaderBlock::Response { head, end_stream } => {
                        (self.hpack_enc.encode_response(&head), end_stream)
                    }
                };
                let s = self.streams.get_mut(slot).expect("slot exists");
                s.wire_opened = true;
                if end_stream {
                    s.mark_local_end_stream();
                }
                let mut framed = PieceChain::empty();
                self.encoder
                    .encode_headers(
                        stream_id,
                        block,
                        end_stream,
                        self.peer_max_frame_size,
                        &mut framed,
                    )
                    .expect("valid stream_id and peer_max_frame_size");
                written += self.emit_or_stage(framed, remaining, out);
                skipped_for_conn_window = 0;
                self.relink_or_reap(slot, stream_id);
                continue;
            }

            if has_data {
                if send_window <= 0 {
                    // Stream send window is <= 0; leave unlinked until WINDOW_UPDATE restores it.
                    continue;
                }
                if self.conn_send_window <= 0 {
                    // Connection window exhausted; rotate to back so non-windowed streams can proceed.
                    self.link_writable(slot);
                    skipped_for_conn_window += 1;
                    continue;
                }

                // If caller passed a budget smaller than a 9-byte header + 1 byte and we already
                // emitted some bytes this turn, keep stream at front for the next poll_write.
                if remaining <= FRAME_HEADER_LEN && written > 0 {
                    self.writable
                        .push_front(&mut self.streams, slot, |s| &mut s.writable_link);
                    break;
                }

                let data_budget = remaining.saturating_sub(FRAME_HEADER_LEN).max(1);
                let (chunk, end_stream) = {
                    let s = self.streams.get_mut(slot).expect("slot exists");
                    let chunk_len = s
                        .outbound_data
                        .len_bytes()
                        .min(self.peer_max_frame_size as usize)
                        .min(self.conn_send_window as usize)
                        .min(s.send_window as usize)
                        .min(self.config.fair_quantum_bytes as usize)
                        .min(data_budget);
                    let chunk = s.outbound_data.take_prefix(chunk_len);
                    self.conn_send_window -= chunk_len as i32;
                    s.send_window -= chunk_len as i32;
                    let end_stream = s.outbound_data.is_empty()
                        && s.outbound_trailers.is_none()
                        && s.local_end_stream_queued;
                    if end_stream {
                        s.mark_local_end_stream();
                    }
                    (chunk, end_stream)
                };

                let mut framed = PieceChain::empty();
                self.encoder
                    .encode_data(stream_id, chunk, end_stream, &mut framed)
                    .expect("chunk length bounded by peer_max_frame_size");
                written += self.emit_or_stage(framed, remaining, out);
                skipped_for_conn_window = 0;
                self.relink_or_reap(slot, stream_id);
                continue;
            }

            if has_trailers {
                let trailers = self
                    .streams
                    .get_mut(slot)
                    .expect("slot exists")
                    .outbound_trailers
                    .take()
                    .expect("checked Some");
                let block = self.hpack_enc.encode_trailers(&trailers);
                self.streams
                    .get_mut(slot)
                    .expect("slot exists")
                    .mark_local_end_stream();
                let mut framed = PieceChain::empty();
                self.encoder
                    .encode_headers(
                        stream_id,
                        block,
                        true,
                        self.peer_max_frame_size,
                        &mut framed,
                    )
                    .expect("valid stream_id and peer_max_frame_size");
                written += self.emit_or_stage(framed, remaining, out);
                skipped_for_conn_window = 0;
                self.relink_or_reap(slot, stream_id);
                continue;
            }

            if need_empty_eos {
                self.streams
                    .get_mut(slot)
                    .expect("slot exists")
                    .mark_local_end_stream();
                let mut framed = PieceChain::empty();
                self.encoder
                    .encode_data(stream_id, PieceChain::empty(), true, &mut framed)
                    .expect("empty DATA always fits");
                written += self.emit_or_stage(framed, remaining, out);
                skipped_for_conn_window = 0;
                self.relink_or_reap(slot, stream_id);
            }
        }

        written
    }

    // ------------------------------------------------------------------------
    // Inbound frame handlers
    // ------------------------------------------------------------------------

    fn handle_frame(&mut self, frame: Frame, events: &mut Vec<H2Event>) -> Result<(), H2ConnError> {
        match frame {
            Frame::Data {
                stream_id,
                end_stream,
                pad_len,
                payload,
            } => self.handle_data(stream_id, end_stream, pad_len, payload, events),
            Frame::Headers {
                stream_id,
                end_stream,
                end_headers,
                header_block_fragment,
                ..
            } => self.handle_headers_fragment(
                stream_id,
                end_stream,
                end_headers,
                header_block_fragment,
                events,
            ),
            Frame::Continuation {
                stream_id,
                end_headers,
                header_block_fragment,
            } => self.handle_continuation(stream_id, end_headers, header_block_fragment, events),
            Frame::Priority { .. } => self.handle_priority(),
            Frame::RstStream {
                stream_id,
                error_code,
            } => self.handle_rst_stream(stream_id, error_code, events),
            Frame::Settings { ack, entries } => self.handle_settings(ack, entries, events),
            Frame::PushPromise { .. } => Err(self.fail_connection(
                H2ErrorCode::ProtocolError,
                "PUSH_PROMISE is disabled (SETTINGS_ENABLE_PUSH = 0)",
            )),
            Frame::Ping { ack, opaque } => self.handle_ping(ack, opaque, events),
            Frame::GoAway {
                last_stream_id,
                error_code,
                debug_data,
            } => self.handle_goaway(last_stream_id, error_code, debug_data, events),
            Frame::WindowUpdate {
                stream_id,
                increment,
            } => self.handle_window_update(stream_id, increment, events),
            Frame::Unknown { .. } => Ok(()),
        }
    }

    fn handle_data(
        &mut self,
        stream_id: u32,
        end_stream: bool,
        pad_len: Option<u8>,
        payload: Piece,
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        let pad_bytes = match pad_len {
            Some(p) => 1u32 + u32::from(p),
            None => 0u32,
        };
        let payload_len = payload.len() as u32;
        let flow_len = payload_len.saturating_add(pad_bytes);

        // Connection receive window accounting happens unconditionally before stream checks so
        // flow-control windows never desynchronize even for recently reset streams (RFC 9113 s5.1).
        self.conn_recv_window -= flow_len as i32;
        if self.conn_recv_window < 0 {
            return Err(self.fail_connection(
                H2ErrorCode::FlowControlError,
                "connection receive window exceeded",
            ));
        }
        // Decoupled connection replenishment: immediately credit all parsed DATA bytes (payload +
        // padding) to the connection accumulator so one paused stream never starves siblings.
        self.conn_recv_window_credit = self.conn_recv_window_credit.saturating_add(flow_len);
        if self.conn_recv_window_credit >= self.config.conn_window_update_threshold {
            let headroom = (i64::from(MAX_WINDOW_SIZE) - i64::from(self.conn_recv_window))
                .clamp(0, i64::from(MAX_WINDOW_SIZE)) as u32;
            let inc = self.conn_recv_window_credit.min(headroom);
            if inc > 0 {
                self.conn_recv_window_credit -= inc;
                self.conn_recv_window = (i64::from(self.conn_recv_window) + i64::from(inc)) as i32;
                let _ = self
                    .encoder
                    .encode_window_update(0, inc, &mut self.control_out);
            } else {
                self.conn_recv_window_credit = 0;
            }
        }

        // Empty non-END_STREAM DATA flood defense.
        if payload.is_empty() && !end_stream {
            self.flood.empty_data = self.flood.empty_data.saturating_add(1);
            if self.flood.empty_data > self.config.flood.max_empty_data_frames {
                return Err(self.fail_connection(
                    H2ErrorCode::EnhanceYourCalm,
                    "empty DATA frame flood budget exceeded",
                ));
            }
        } else {
            self.flood.credit_non_empty_data();
        }

        let Some(slot) = self.stream_map.get(stream_id) else {
            if self.is_post_goaway_peer_stream(stream_id) {
                // RFC 9113 s6.8: ignore in-flight frames for peer streams > GOAWAY last_stream_id
                // (connection flow control has already been accounted above).
                return Ok(());
            }
            if self.is_idle_stream_id(stream_id) {
                return Err(self
                    .fail_connection(H2ErrorCode::ProtocolError, "DATA received on idle stream"));
            }
            // Stream was already closed/reset; emit stream error STREAM_CLOSED.
            let _ = self.encoder.encode_rst_stream(
                stream_id,
                H2ErrorCode::StreamClosed as u32,
                &mut self.control_out,
            );
            return Ok(());
        };

        let mut stream_window_update: Option<u32> = None;
        let mut reset_code: Option<H2ErrorCode> = None;
        let mut now_closed = false;

        {
            let stream = self.streams.get_mut(slot).expect("slot exists");
            if !stream.state.can_recv() {
                reset_code = Some(H2ErrorCode::StreamClosed);
            } else {
                stream.recv_window -= flow_len as i32;
                if flow_len > 0 && stream.recv_window < 0 {
                    reset_code = Some(H2ErrorCode::FlowControlError);
                } else {
                    // Immediately credit `1 + pad_len` padding bytes to stream accumulator so
                    // padding never leaks stream receive window.
                    if pad_bytes > 0 && !end_stream {
                        stream.recv_window_pending_credit =
                            stream.recv_window_pending_credit.saturating_add(pad_bytes);
                        if stream.recv_window_pending_credit
                            >= self.config.stream_window_update_threshold
                        {
                            let headroom = (i64::from(MAX_WINDOW_SIZE)
                                - i64::from(stream.recv_window))
                            .clamp(0, i64::from(MAX_WINDOW_SIZE))
                                as u32;
                            let inc = stream.recv_window_pending_credit.min(headroom);
                            if inc > 0 {
                                stream.recv_window_pending_credit -= inc;
                                stream.recv_window =
                                    (i64::from(stream.recv_window) + i64::from(inc)) as i32;
                                stream_window_update = Some(inc);
                            } else {
                                stream.recv_window_pending_credit = 0;
                            }
                        }
                    }

                    // Enforce max_body_bytes, no-body responses (HEAD/204/304), and content-length.
                    let next_body = stream
                        .received_body_bytes
                        .saturating_add(payload.len() as u64);
                    if next_body > self.config.max_body_bytes {
                        reset_code = Some(H2ErrorCode::EnhanceYourCalm);
                    } else if self.role == H2Role::Client
                        && stream.no_body_expected
                        && !payload.is_empty()
                    {
                        reset_code = Some(H2ErrorCode::ProtocolError);
                    } else if let Some(rem) = &mut stream.remaining_content_length {
                        let plen = payload.len() as u64;
                        if plen > *rem {
                            reset_code = Some(H2ErrorCode::ProtocolError);
                        } else {
                            *rem -= plen;
                            if end_stream && *rem != 0 {
                                reset_code = Some(H2ErrorCode::ProtocolError);
                            }
                        }
                    }

                    if reset_code.is_none() {
                        stream.received_body_bytes = next_body;
                        if end_stream {
                            stream.mark_remote_end_stream();
                            now_closed = stream.state == H2StreamState::Closed;
                        }
                    }
                }
            }
        }

        if let Some(code) = reset_code {
            self.reset_active_stream(stream_id, code, events);
            return Ok(());
        }

        if let Some(inc) = stream_window_update {
            let _ = self
                .encoder
                .encode_window_update(stream_id, inc, &mut self.control_out);
        }

        if now_closed {
            self.remove_stream(stream_id);
            self.flood.credit_stream_completed();
        }

        events.push(H2Event::Data {
            stream_id,
            data: payload,
            end_stream,
        });
        Ok(())
    }

    fn handle_headers_fragment(
        &mut self,
        stream_id: u32,
        end_stream: bool,
        end_headers: bool,
        fragment: Piece,
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        if end_headers {
            return self.process_complete_header_block(
                stream_id,
                end_stream,
                fragment.as_slice(),
                events,
            );
        }
        let mut buf = BytesMut::with_capacity(fragment.len().max(256));
        buf.put_slice(fragment.as_slice());
        self.pending_headers = Some(PendingHeaderBlock {
            stream_id,
            end_stream,
            buf,
        });
        Ok(())
    }

    fn handle_continuation(
        &mut self,
        stream_id: u32,
        end_headers: bool,
        fragment: Piece,
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        let Some(mut pending) = self.pending_headers.take() else {
            return Err(self.fail_connection(
                H2ErrorCode::ProtocolError,
                "unexpected CONTINUATION without open HEADERS",
            ));
        };
        if pending.stream_id != stream_id {
            return Err(self.fail_connection(
                H2ErrorCode::ProtocolError,
                "CONTINUATION stream_id mismatch",
            ));
        }
        pending.buf.put_slice(fragment.as_slice());
        if !end_headers {
            self.pending_headers = Some(pending);
            return Ok(());
        }
        self.process_complete_header_block(
            pending.stream_id,
            pending.end_stream,
            &pending.buf,
            events,
        )
    }

    fn process_complete_header_block(
        &mut self,
        stream_id: u32,
        end_stream: bool,
        block: &[u8],
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        // Always decode HPACK first so dynamic table state stays synchronized (RFC 9113 s4.3).
        self.raw_headers_scratch.clear();
        if let Err(err) = self.hpack_dec.decode(block, &mut self.raw_headers_scratch) {
            return Err(self.fail_connection(err.h2_error_code(), "HPACK decompression failed"));
        }
        self.flood.credit_progress();

        // Check if this stream already exists.
        if let Some(slot) = self.stream_map.get(stream_id) {
            let (can_recv, final_head_received) = {
                let s = self.streams.get(slot).expect("slot exists");
                (s.state.can_recv(), s.final_head_received)
            };
            if !can_recv {
                self.reset_active_stream(stream_id, H2ErrorCode::StreamClosed, events);
                return Ok(());
            }

            if final_head_received {
                // Trailers (RFC 9113 section 8.1): MUST carry END_STREAM.
                if !end_stream {
                    self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
                    return Ok(());
                }
                let trailers = match validate_trailers(&self.raw_headers_scratch) {
                    Ok(t) => t,
                    Err(_) => {
                        self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
                        return Ok(());
                    }
                };
                let cl_mismatch = self
                    .streams
                    .get(slot)
                    .and_then(|s| s.remaining_content_length)
                    .is_some_and(|rem| rem != 0);
                if cl_mismatch {
                    self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
                    return Ok(());
                }
                let now_closed = {
                    let s = self.streams.get_mut(slot).expect("slot exists");
                    s.mark_remote_end_stream();
                    s.state == H2StreamState::Closed
                };
                if now_closed {
                    self.remove_stream(stream_id);
                    self.flood.credit_stream_completed();
                }
                events.push(H2Event::Trailers {
                    stream_id,
                    trailers,
                });
                return Ok(());
            }

            // Client receiving response headers (interim 1xx or final 2xx..5xx).
            if self.role == H2Role::Client {
                let target_headers = self.recycled_headers.take().unwrap_or_default();
                let validated =
                    match validate_response_headers_into(&self.raw_headers_scratch, target_headers)
                    {
                        Ok(v) => v,
                        Err(_) => {
                            self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
                            return Ok(());
                        }
                    };

                if (100..200).contains(&validated.head.status) {
                    if end_stream {
                        self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
                        return Ok(());
                    }
                    let over_limit = {
                        let s = self.streams.get_mut(slot).expect("slot exists");
                        s.interim_responses_seen += 1;
                        s.interim_responses_seen > self.config.max_interim_responses
                    };
                    if over_limit {
                        self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
                        return Ok(());
                    }
                    events.push(H2Event::InterimResponse {
                        stream_id,
                        head: validated.head,
                    });
                    return Ok(());
                }

                let is_head_or_no_body = {
                    let s = self.streams.get(slot).expect("slot exists");
                    s.is_head_request || status_has_no_body(validated.head.status)
                };
                if !is_head_or_no_body
                    && end_stream
                    && validated.content_length.is_some_and(|cl| cl != 0)
                {
                    self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
                    return Ok(());
                }

                let now_closed = {
                    let s = self.streams.get_mut(slot).expect("slot exists");
                    s.final_head_received = true;
                    s.no_body_expected = is_head_or_no_body;
                    s.remaining_content_length = if is_head_or_no_body {
                        None
                    } else {
                        validated.content_length
                    };
                    if end_stream {
                        s.mark_remote_end_stream();
                    }
                    s.state == H2StreamState::Closed
                };
                if now_closed {
                    self.remove_stream(stream_id);
                    self.flood.credit_stream_completed();
                }
                events.push(H2Event::ResponseHeaders {
                    stream_id,
                    head: validated.head,
                    end_stream,
                });
                return Ok(());
            }

            // Server receiving duplicate non-trailer HEADERS on an already-open stream -> PROTOCOL_ERROR.
            self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
            return Ok(());
        }

        // Stream not in `stream_map`: either a new peer-initiated stream or a closed/invalid ID.
        if self.role == H2Role::Client {
            // Clients never accept server-initiated streams (server push is disabled).
            if self.is_idle_stream_id(stream_id) {
                return Err(self.fail_connection(
                    H2ErrorCode::ProtocolError,
                    "server initiated unsolicited stream",
                ));
            }
            return Err(self.fail_connection(
                H2ErrorCode::StreamClosed,
                "HEADERS received on closed stream",
            ));
        }

        // Server opening a new client-initiated stream: must be odd and strictly monotonic.
        if !self.role.is_peer_initiated(stream_id) {
            return Err(self.fail_connection(
                H2ErrorCode::ProtocolError,
                "client opened stream with even stream_id",
            ));
        }
        if stream_id <= self.last_peer_stream_id {
            return Err(self.fail_connection(
                H2ErrorCode::StreamClosed,
                "HEADERS received with non-increasing or closed stream_id",
            ));
        }

        // Two-phase GOAWAY Phase 2: refuse streams strictly above final `last_stream_id` and
        // ignore any follow-up HEADERS (e.g. trailers) on already-refused streams.
        if let GoAwayPhase::Phase2FinalSent { last_stream_id } = self.goaway_phase
            && stream_id > last_stream_id
        {
            if stream_id > self.highest_refused_peer_stream_id {
                self.highest_refused_peer_stream_id = stream_id;
                let _ = self.encoder.encode_rst_stream(
                    stream_id,
                    H2ErrorCode::RefusedStream as u32,
                    &mut self.control_out,
                );
            }
            return Ok(());
        }

        self.last_peer_stream_id = stream_id;

        if self.streams.len() >= (self.config.max_concurrent_streams as usize)
            || self.stream_map.len() >= self.stream_map.max_entries()
        {
            let _ = self.encoder.encode_rst_stream(
                stream_id,
                H2ErrorCode::RefusedStream as u32,
                &mut self.control_out,
            );
            return Ok(());
        }

        let target_headers = self.recycled_headers.take().unwrap_or_default();
        let validated =
            match validate_request_headers_into(&self.raw_headers_scratch, target_headers) {
                Ok(v) => v,
                Err(_) => {
                    let _ = self.encoder.encode_rst_stream(
                        stream_id,
                        H2ErrorCode::ProtocolError as u32,
                        &mut self.control_out,
                    );
                    events.push(H2Event::StreamReset {
                        stream_id,
                        error: ProtocolError::ProtocolViolation,
                        raw_code: H2ErrorCode::ProtocolError as u32,
                    });
                    return Ok(());
                }
            };

        if end_stream && validated.content_length.is_some_and(|cl| cl != 0) {
            let _ = self.encoder.encode_rst_stream(
                stream_id,
                H2ErrorCode::ProtocolError as u32,
                &mut self.control_out,
            );
            events.push(H2Event::StreamReset {
                stream_id,
                error: ProtocolError::ProtocolViolation,
                raw_code: H2ErrorCode::ProtocolError as u32,
            });
            return Ok(());
        }

        let is_head = validated.head.method.as_str() == "HEAD";
        let mut stream = H2Stream::new(
            stream_id,
            self.peer_initial_window_size as i32,
            self.active_local_initial_window_size as i32,
            is_head,
        );
        stream.final_head_received = true;
        stream.wire_opened = true;
        stream.remaining_content_length = validated.content_length;
        if end_stream {
            stream.mark_remote_end_stream();
        }
        let slot = self.streams.insert(stream);
        self.stream_map
            .insert(stream_id, slot)
            .expect("capacity checked above");

        events.push(H2Event::RequestHeaders {
            stream_id,
            head: validated.head,
            end_stream,
        });
        Ok(())
    }

    fn handle_priority(&mut self) -> Result<(), H2ConnError> {
        self.flood.priorities = self.flood.priorities.saturating_add(1);
        if self.flood.priorities > self.config.flood.max_priority_frames {
            return Err(self.fail_connection(
                H2ErrorCode::EnhanceYourCalm,
                "PRIORITY frame flood budget exceeded",
            ));
        }
        Ok(())
    }

    fn handle_rst_stream(
        &mut self,
        stream_id: u32,
        error_code: u32,
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        if self.is_post_goaway_peer_stream(stream_id) {
            return Ok(());
        }
        if self.is_idle_stream_id(stream_id) {
            return Err(self.fail_connection(
                H2ErrorCode::ProtocolError,
                "RST_STREAM received for idle stream",
            ));
        }

        if let Some(slot) = self.stream_map.get(stream_id) {
            let rapid_reset = self
                .streams
                .get(slot)
                .is_some_and(|s| self.role == H2Role::Server && !s.local_head_sent);
            self.remove_stream(stream_id);
            if rapid_reset {
                self.flood.rapid_resets = self.flood.rapid_resets.saturating_add(1);
                if self.flood.rapid_resets > self.config.flood.max_rapid_resets {
                    return Err(self.fail_connection(
                        H2ErrorCode::EnhanceYourCalm,
                        "rapid-reset flood budget exceeded",
                    ));
                }
            }
            let error =
                ProtocolError::from_h2_code(error_code).unwrap_or(ProtocolError::ProtocolViolation);
            events.push(H2Event::StreamReset {
                stream_id,
                error,
                raw_code: error_code,
            });
        }
        Ok(())
    }

    fn handle_settings(
        &mut self,
        ack: bool,
        entries: Vec<Setting>,
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        if ack {
            if !self.local_settings_acked {
                self.local_settings_acked = true;
                self.hpack_dec
                    .set_max_table_size(self.config.max_hpack_table_bytes);
                let delta = i64::from(self.config.initial_stream_window_bytes)
                    - i64::from(self.active_local_initial_window_size);
                self.active_local_initial_window_size = self.config.initial_stream_window_bytes;
                if delta != 0 {
                    for (_, stream) in self.streams.iter_mut() {
                        if stream.state.can_recv() {
                            stream.recv_window = (i64::from(stream.recv_window) + delta)
                                .clamp(i64::from(i32::MIN), i64::from(i32::MAX))
                                as i32;
                        }
                    }
                }
            }
            events.push(H2Event::SettingsAcknowledged);
            return Ok(());
        }

        // Count SETTINGS frames after the initial handshake for flood protection.
        self.flood.settings = self.flood.settings.saturating_add(1);
        if self.flood.settings > self.config.flood.max_settings_frames {
            return Err(self.fail_connection(
                H2ErrorCode::EnhanceYourCalm,
                "SETTINGS flood budget exceeded",
            ));
        }

        for setting in entries {
            let Some(id) = setting.known_id() else {
                continue;
            };
            match id {
                SettingId::HeaderTableSize => {
                    self.hpack_enc.update_max_table_size(setting.value as usize);
                }
                SettingId::EnablePush => {
                    if setting.value > 1 || (self.role == H2Role::Client && setting.value != 0) {
                        return Err(self.fail_connection(
                            H2ErrorCode::ProtocolError,
                            "invalid SETTINGS_ENABLE_PUSH value",
                        ));
                    }
                }
                SettingId::MaxConcurrentStreams => {
                    self.peer_max_concurrent_streams = setting.value;
                }
                SettingId::InitialWindowSize => {
                    if setting.value > MAX_WINDOW_SIZE {
                        return Err(self.fail_connection(
                            H2ErrorCode::FlowControlError,
                            "SETTINGS_INITIAL_WINDOW_SIZE exceeded 2^31 - 1",
                        ));
                    }
                    self.apply_peer_initial_window_size(setting.value)?;
                }
                SettingId::MaxFrameSize => {
                    if !(DEFAULT_MAX_FRAME_SIZE..=MAX_MAX_FRAME_SIZE).contains(&setting.value) {
                        return Err(self.fail_connection(
                            H2ErrorCode::ProtocolError,
                            "SETTINGS_MAX_FRAME_SIZE out of RFC 9113 range",
                        ));
                    }
                    self.peer_max_frame_size = setting.value;
                }
                SettingId::MaxHeaderListSize => {}
            }
        }

        self.encoder.encode_settings_ack(&mut self.control_out);
        events.push(H2Event::RemoteSettingsUpdated);
        Ok(())
    }

    fn apply_peer_initial_window_size(&mut self, new_initial: u32) -> Result<(), H2ConnError> {
        let delta = i64::from(new_initial) - i64::from(self.peer_initial_window_size);
        self.peer_initial_window_size = new_initial;
        if delta == 0 {
            return Ok(());
        }

        // First validate every active stream for overflow before mutating writable links.
        for (_, stream) in self.streams.iter() {
            if stream.state.can_send() {
                let next = i64::from(stream.send_window) + delta;
                if next > i64::from(i32::MAX) || next < i64::from(i32::MIN) {
                    return Err(self.fail_connection(
                        H2ErrorCode::FlowControlError,
                        "SETTINGS_INITIAL_WINDOW_SIZE overflowed stream send window",
                    ));
                }
            }
        }

        // Apply delta and update intrusive writable list membership for every affected stream.
        let mut to_link = Vec::new();
        let mut to_unlink = Vec::new();
        for (slot, stream) in self.streams.iter_mut() {
            if !stream.state.can_send() {
                continue;
            }
            let next = (i64::from(stream.send_window) + delta) as i32;
            stream.send_window = next;
            let linked = stream.writable_link.is_linked();
            let writable = stream.is_writable();
            if writable && !linked {
                to_link.push(slot);
            } else if !writable && linked {
                to_unlink.push(slot);
            }
        }

        for slot in to_unlink {
            self.writable
                .unlink(&mut self.streams, slot, |s| &mut s.writable_link);
        }
        for slot in to_link {
            self.link_writable(slot);
        }
        Ok(())
    }

    fn handle_ping(
        &mut self,
        ack: bool,
        opaque: [u8; 8],
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        if ack {
            if let GoAwayPhase::Phase1PingSent { ping_opaque } = self.goaway_phase
                && opaque == ping_opaque
            {
                let final_last = self.last_peer_stream_id;
                let _ = self.encoder.encode_goaway(
                    final_last,
                    H2ErrorCode::NoError as u32,
                    Piece::default(),
                    &mut self.control_out,
                );
                self.goaway_phase = GoAwayPhase::Phase2FinalSent {
                    last_stream_id: final_last,
                };
            }
            events.push(H2Event::PingAck { opaque });
            return Ok(());
        }

        self.flood.pings = self.flood.pings.saturating_add(1);
        if self.flood.pings > self.config.flood.max_ping_frames {
            return Err(
                self.fail_connection(H2ErrorCode::EnhanceYourCalm, "PING flood budget exceeded")
            );
        }
        self.encoder
            .encode_ping(true, opaque, &mut self.control_out);
        Ok(())
    }

    fn handle_goaway(
        &mut self,
        last_stream_id: u32,
        error_code: u32,
        debug_data: Piece,
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        let error =
            ProtocolError::from_h2_code(error_code).unwrap_or(ProtocolError::ProtocolViolation);
        self.peer_goaway = Some((last_stream_id, error));

        // Abort any locally initiated streams strictly above `last_stream_id`.
        let mut aborted = Vec::new();
        for (_, stream) in self.streams.iter() {
            if !self.role.is_peer_initiated(stream.stream_id) && stream.stream_id > last_stream_id {
                aborted.push(stream.stream_id);
            }
        }
        for sid in aborted {
            self.remove_stream(sid);
            events.push(H2Event::StreamReset {
                stream_id: sid,
                error: ProtocolError::RefusedStream,
                raw_code: H2ErrorCode::RefusedStream as u32,
            });
        }

        events.push(H2Event::GoAway {
            last_stream_id,
            error,
            raw_code: error_code,
            debug_data,
        });
        Ok(())
    }

    fn handle_window_update(
        &mut self,
        stream_id: u32,
        increment: u32,
        events: &mut Vec<H2Event>,
    ) -> Result<(), H2ConnError> {
        if stream_id == 0 {
            if increment == 0 {
                return Err(self.fail_connection(
                    H2ErrorCode::ProtocolError,
                    "connection WINDOW_UPDATE increment must be > 0",
                ));
            }
            let next = i64::from(self.conn_send_window) + i64::from(increment);
            if next > i64::from(i32::MAX) {
                return Err(self.fail_connection(
                    H2ErrorCode::FlowControlError,
                    "connection send window overflowed 2^31 - 1",
                ));
            }
            self.conn_send_window = next as i32;
            return Ok(());
        }

        if self.is_post_goaway_peer_stream(stream_id) {
            return Ok(());
        }
        if self.is_idle_stream_id(stream_id) {
            return Err(self.fail_connection(
                H2ErrorCode::ProtocolError,
                "WINDOW_UPDATE received on idle stream",
            ));
        }

        let Some(slot) = self.stream_map.get(stream_id) else {
            // Closed stream: RFC 9113 s5.1 ignores late WINDOW_UPDATE.
            return Ok(());
        };

        if increment == 0 {
            self.reset_active_stream(stream_id, H2ErrorCode::ProtocolError, events);
            return Ok(());
        }

        let (overflowed, should_link) = {
            let s = self.streams.get_mut(slot).expect("slot exists");
            let next = i64::from(s.send_window) + i64::from(increment);
            if next > i64::from(i32::MAX) {
                (true, false)
            } else {
                s.send_window = next as i32;
                (false, s.is_writable() && !s.writable_link.is_linked())
            }
        };

        if overflowed {
            self.reset_active_stream(stream_id, H2ErrorCode::FlowControlError, events);
            return Ok(());
        }
        if should_link {
            self.link_writable(slot);
        }
        Ok(())
    }

    // ------------------------------------------------------------------------
    // Internal helpers
    // ------------------------------------------------------------------------

    #[inline]
    fn is_post_goaway_peer_stream(&self, stream_id: u32) -> bool {
        matches!(
            self.goaway_phase,
            GoAwayPhase::Phase2FinalSent { last_stream_id }
                if self.role.is_peer_initiated(stream_id) && stream_id > last_stream_id
        )
    }

    #[inline]
    fn is_idle_stream_id(&self, stream_id: u32) -> bool {
        if stream_id == 0 {
            return false;
        }
        if self.role.is_peer_initiated(stream_id) {
            stream_id > self.last_peer_stream_id
        } else {
            stream_id >= self.next_local_stream_id
        }
    }

    #[inline]
    fn link_writable(&mut self, slot: usize) {
        self.writable
            .push_back(&mut self.streams, slot, |s| &mut s.writable_link);
    }

    fn relink_or_reap(&mut self, slot: usize, stream_id: u32) {
        let (closed, writable) = {
            let s = self.streams.get(slot).expect("slot exists");
            (s.state == H2StreamState::Closed, s.is_writable())
        };
        if closed {
            self.remove_stream(stream_id);
            self.flood.credit_stream_completed();
        } else if writable {
            self.link_writable(slot);
        }
    }

    fn remove_stream(&mut self, stream_id: u32) {
        let Some(slot) = self.stream_map.remove(stream_id) else {
            return;
        };
        self.writable
            .unlink(&mut self.streams, slot, |s| &mut s.writable_link);
        let _ = self.streams.remove(slot);
    }

    fn reset_active_stream(
        &mut self,
        stream_id: u32,
        code: H2ErrorCode,
        events: &mut Vec<H2Event>,
    ) {
        self.remove_stream(stream_id);
        let _ = self
            .encoder
            .encode_rst_stream(stream_id, code as u32, &mut self.control_out);
        events.push(H2Event::StreamReset {
            stream_id,
            error: code.to_protocol_error(),
            raw_code: code as u32,
        });
    }

    fn emit_or_stage(
        &mut self,
        mut framed: PieceChain,
        budget: usize,
        out: &mut PieceChain,
    ) -> usize {
        if framed.len_bytes() <= budget {
            let n = framed.len_bytes();
            out.push_chain(framed);
            return n;
        }
        let prefix = framed.take_prefix(budget);
        let n = prefix.len_bytes();
        out.push_chain(prefix);
        self.staged_wire.push_chain(framed);
        n
    }

    #[cold]
    #[inline(never)]
    fn fail_frame_parse(&mut self, err: FrameParseError) -> H2ConnError {
        self.fail_connection(err.code, "HTTP/2 frame framing error")
    }

    #[cold]
    #[inline(never)]
    fn fail_connection(&mut self, code: H2ErrorCode, reason: &'static str) -> H2ConnError {
        let err = H2ConnError::new(code, reason);
        if self.fatal_error.is_none() {
            self.fatal_error = Some(err);
            let _ = self.encoder.encode_goaway(
                self.last_peer_stream_id,
                code as u32,
                Piece::default(),
                &mut self.control_out,
            );
        }
        err
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use euhedral_data_structures::queues::MpscQueue;

    use crate::error::ProtocolError;
    use crate::frame::{ControlEvent, ShardWake, StreamCredit, StreamToken};
    use crate::message::{
        Authority, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead,
        ResponseHead, Scheme, Version,
    };
    use crate::piece::{Piece, PieceChain};

    use super::frame::{
        CLIENT_PREFACE, Frame, FrameEncoder, FrameFlags, FrameHeader, FrameParser,
        FrameParserConfig, FrameType, H2ErrorCode, MAX_STREAM_ID, Setting, SettingId,
    };
    use super::{
        DEFAULT_INITIAL_WINDOW_SIZE, H2Config, H2ConfigError, H2Conn, H2Event, H2FloodConfig,
        H2Role, H2StreamState, MAX_WINDOW_SIZE,
    };

    fn drain_wire(conn: &mut H2Conn, max_bytes: usize) -> Vec<u8> {
        let mut out = PieceChain::empty();
        while conn.has_pending_write() {
            let n = conn.poll_write(&mut out, max_bytes);
            if n == 0 {
                break;
            }
        }
        let mut bytes = Vec::with_capacity(out.len_bytes());
        for seg in out.iter() {
            bytes.extend_from_slice(seg.as_slice());
        }
        bytes
    }

    fn pump_pair(
        client: &mut H2Conn,
        server: &mut H2Conn,
        client_events: &mut Vec<H2Event>,
        server_events: &mut Vec<H2Event>,
        chunk_size: usize,
    ) {
        for _ in 0..512 {
            let mut progressed = false;
            if client.has_pending_write() {
                let bytes = drain_wire(client, 65_536);
                if !bytes.is_empty() {
                    progressed = true;
                    let step = if chunk_size == 0 {
                        bytes.len()
                    } else {
                        chunk_size
                    };
                    for chunk in bytes.chunks(step) {
                        server
                            .feed(Piece::from(chunk.to_vec()), server_events)
                            .expect("server feed ok");
                    }
                }
            }
            if server.has_pending_write() {
                let bytes = drain_wire(server, 65_536);
                if !bytes.is_empty() {
                    progressed = true;
                    let step = if chunk_size == 0 {
                        bytes.len()
                    } else {
                        chunk_size
                    };
                    for chunk in bytes.chunks(step) {
                        client
                            .feed(Piece::from(chunk.to_vec()), client_events)
                            .expect("client feed ok");
                    }
                }
            }
            if !progressed {
                break;
            }
        }
    }

    fn make_request(method: Method, path: &'static str) -> RequestHead {
        RequestHead::new(method, Piece::from_static(path.as_bytes()))
            .with_version(Version::Http2)
            .with_scheme(Scheme::Https)
            .with_authority(Authority::parse_static("example.com").unwrap())
    }

    fn parse_all_frames(wire: &[u8]) -> Vec<Frame> {
        let slice = if wire.starts_with(CLIENT_PREFACE) {
            &wire[CLIENT_PREFACE.len()..]
        } else {
            wire
        };
        let mut parser = FrameParser::new(FrameParserConfig::default()).unwrap();
        parser.push(Piece::from(slice.to_vec()));
        let mut out = Vec::new();
        while let Some(f) = parser.next_frame().unwrap() {
            out.push(f);
        }
        out
    }

    #[derive(Debug, Default)]
    struct CountingWake(AtomicUsize);
    impl ShardWake for CountingWake {
        fn wake(&self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn role_and_stream_state_discriminants_and_config_validation() {
        for r in [H2Role::Client, H2Role::Server] {
            assert_eq!(H2Role::from_u8(r as u8), Some(r));
        }
        assert_eq!(H2Role::from_u8(2), None);

        for s in [
            H2StreamState::Idle,
            H2StreamState::Open,
            H2StreamState::HalfClosedLocal,
            H2StreamState::HalfClosedRemote,
            H2StreamState::Closed,
        ] {
            assert_eq!(H2StreamState::from_u8(s as u8), Some(s));
        }
        assert_eq!(H2StreamState::from_u8(5), None);

        assert_eq!(
            H2Conn::new(
                H2Role::Server,
                H2Config {
                    max_concurrent_streams: 0,
                    ..H2Config::default()
                }
            )
            .unwrap_err(),
            H2ConfigError::InvalidMaxConcurrentStreams(0)
        );
        assert_eq!(
            H2Conn::new(
                H2Role::Server,
                H2Config {
                    initial_stream_window_bytes: MAX_WINDOW_SIZE + 1,
                    ..H2Config::default()
                }
            )
            .unwrap_err(),
            H2ConfigError::InvalidInitialStreamWindow(MAX_WINDOW_SIZE + 1)
        );
        assert_eq!(
            H2Conn::new(
                H2Role::Server,
                H2Config {
                    fair_quantum_bytes: 0,
                    ..H2Config::default()
                }
            )
            .unwrap_err(),
            H2ConfigError::ZeroFairQuantumBytes
        );
    }

    #[test]
    fn client_server_loopback_unary_bidi_trailers_interim_and_head() {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        // Handshake.
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        assert!(c_ev.contains(&H2Event::SettingsAcknowledged));
        assert!(s_ev.contains(&H2Event::SettingsAcknowledged));
        c_ev.clear();
        s_ev.clear();

        // 1. Unary GET + 100 Continue interim + 200 response with body + trailers.
        let s1 = client
            .open_request(&make_request(Method::Get, "/unary"), true)
            .unwrap();
        assert_eq!(s1, 1);

        // 2. Bidi POST with streaming request body + request trailers.
        let s3 = client
            .open_request(&make_request(Method::Post, "/bidi"), false)
            .unwrap();
        assert_eq!(s3, 3);
        client
            .send_data(
                s3,
                PieceChain::single(Piece::from_static(b"req-chunk")),
                false,
            )
            .unwrap();
        let mut req_trailers = HeaderList::new();
        req_trailers.push(
            HeaderName::from_static("x-req-checksum").unwrap(),
            HeaderValue::from_static("ok").unwrap(),
        );
        client.send_trailers(s3, &req_trailers).unwrap();

        // 3. HEAD request (response has Content-Length: 9999 but 0 body bytes).
        let s5 = client
            .open_request(&make_request(Method::Head, "/meta"), true)
            .unwrap();
        assert_eq!(s5, 5);

        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // Server answers s1 with 100 interim, 200 final, body, and trailers.
        server
            .send_interim_response(s1, &ResponseHead::new(100).with_version(Version::Http2))
            .unwrap();
        server
            .send_response(
                s1,
                &ResponseHead::new(200).with_version(Version::Http2),
                false,
            )
            .unwrap();
        server
            .send_data(
                s1,
                PieceChain::single(Piece::from_static(b"resp-body")),
                false,
            )
            .unwrap();
        let mut resp_trailers = HeaderList::new();
        resp_trailers.push(
            HeaderName::from_static("grpc-status").unwrap(),
            HeaderValue::from_static("0").unwrap(),
        );
        server.send_trailers(s1, &resp_trailers).unwrap();

        // Server answers s3 (bidi) with 200 + echoed body.
        server
            .send_response(
                s3,
                &ResponseHead::new(200).with_version(Version::Http2),
                false,
            )
            .unwrap();
        server
            .send_data(
                s3,
                PieceChain::single(Piece::from_static(b"bidi-done")),
                true,
            )
            .unwrap();

        // Server answers s5 (HEAD) with Content-Length: 9999 and no body.
        let mut head_resp = ResponseHead::new(200).with_version(Version::Http2);
        head_resp.headers.push(
            KnownHeader::ContentLength,
            HeaderValue::from_static("9999").unwrap(),
        );
        server.send_response(s5, &head_resp, true).unwrap();

        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // Verify client received 100 interim, 200 response, body, trailers, bidi, and HEAD cleanly.
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H2Event::InterimResponse { stream_id: 1, head } if head.status == 100
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H2Event::Trailers { stream_id: 1, trailers }
            if trailers.get_str("grpc-status").map(HeaderValue::as_str) == Some("0")
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H2Event::ResponseHeaders { stream_id: 5, head, end_stream: true }
            if head.status == 200
        )));
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H2Event::Trailers { stream_id: 3, trailers }
            if trailers.get_str("x-req-checksum").map(HeaderValue::as_str) == Some("ok")
        )));
        assert_eq!(client.active_stream_count(), 0);
        assert_eq!(server.active_stream_count(), 0);
    }

    #[test]
    fn signed_negative_send_window_pauses_and_resumes_on_window_update() {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // Client opens stream 1 and sends 40,000 bytes (stream send_window becomes 65_535 - 40_000 = 25_535).
        let sid = client
            .open_request(&make_request(Method::Post, "/stream"), false)
            .unwrap();
        client
            .send_data(
                sid,
                PieceChain::single(Piece::from(vec![b'x'; 40_000])),
                false,
            )
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        assert_eq!(client.stream_send_window(sid), Some(25_535));

        // Peer reduces SETTINGS_INITIAL_WINDOW_SIZE from 65_535 to 10_000 (delta = -55_535).
        // Stream 1's send_window MUST become negative: 25_535 - 55_535 = -30_000!
        let mut enc = FrameEncoder::new();
        let mut settings_wire = PieceChain::empty();
        enc.encode_settings(
            &[Setting::known(SettingId::InitialWindowSize, 10_000)],
            &mut settings_wire,
        )
        .unwrap();
        for seg in settings_wire.iter() {
            client.feed(seg.clone(), &mut c_ev).unwrap();
        }
        assert_eq!(client.stream_send_window(sid), Some(-30_000));

        // Queue more DATA on stream 1: must NOT be emitted while send_window <= 0 (only SETTINGS ACK goes out).
        client
            .send_data(
                sid,
                PieceChain::single(Piece::from_static(b"blocked")),
                true,
            )
            .unwrap();
        let wire_while_neg = drain_wire(&mut client, 65_536);
        let frames_while_neg = parse_all_frames(&wire_while_neg);
        assert!(
            frames_while_neg
                .iter()
                .all(|f| !matches!(f, Frame::Data { .. })),
            "DATA must stay paused while send_window is negative"
        );

        // Peer sends WINDOW_UPDATE(sid, 30_000) -> send_window reaches 0 (still paused!).
        let mut wu = PieceChain::empty();
        enc.encode_window_update(sid, 30_000, &mut wu).unwrap();
        for seg in wu.iter() {
            client.feed(seg.clone(), &mut c_ev).unwrap();
        }
        assert_eq!(client.stream_send_window(sid), Some(0));
        assert!(!client.has_pending_write());

        // Peer sends WINDOW_UPDATE(sid, 100) -> send_window becomes +100 -> stream re-links and sends!
        wu.clear();
        enc.encode_window_update(sid, 100, &mut wu).unwrap();
        for seg in wu.iter() {
            client.feed(seg.clone(), &mut c_ev).unwrap();
        }
        assert_eq!(client.stream_send_window(sid), Some(100));
        let resumed = drain_wire(&mut client, 65_536);
        let resumed_frames = parse_all_frames(&resumed);
        assert!(resumed_frames.iter().any(|f| matches!(
            f,
            Frame::Data { stream_id: 1, end_stream: true, payload, .. } if payload.as_slice() == b"blocked"
        )));
    }

    #[test]
    fn window_update_zero_and_overflow_raise_protocol_and_flow_control_errors() {
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut s_ev = Vec::new();
        let mut enc = FrameEncoder::new();
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_settings(&[], &mut wire).unwrap();
        // Raw WINDOW_UPDATE(0, 0) -> connection PROTOCOL_ERROR.
        let mut raw_wu0 = FrameHeader {
            length: 4,
            frame_type: FrameType::WindowUpdate as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 0,
        }
        .encode()
        .to_vec();
        raw_wu0.extend_from_slice(&0u32.to_be_bytes());
        wire.push(Piece::from(raw_wu0));
        let mut err = None;
        for seg in wire.iter() {
            if let Err(e) = server.feed(seg.clone(), &mut s_ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::ProtocolError);

        // Connection WINDOW_UPDATE overflow > i32::MAX -> FLOW_CONTROL_ERROR.
        let mut server2 = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut s2_ev = Vec::new();
        let mut wire2 = PieceChain::empty();
        enc.encode_preface(&mut wire2);
        enc.encode_settings(&[], &mut wire2).unwrap();
        enc.encode_window_update(0, MAX_WINDOW_SIZE, &mut wire2)
            .unwrap();
        let mut err2 = None;
        for seg in wire2.iter() {
            if let Err(e) = server2.feed(seg.clone(), &mut s2_ev) {
                err2 = Some(e);
                break;
            }
        }
        assert_eq!(err2.unwrap().code, H2ErrorCode::FlowControlError);
    }

    #[test]
    fn paused_sibling_stream_never_starves_healthy_stream_and_recycle_wakes_it() {
        let cfg = H2Config {
            initial_stream_window_bytes: 32_768,
            stream_window_update_threshold: 16_384,
            conn_recv_window_bytes: 65_535,
            conn_window_update_threshold: 16_384,
            ..H2Config::default()
        };
        let mut client = H2Conn::new(H2Role::Client, cfg).unwrap();
        let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // Open stream 1 (paused consumer: never calls credit_stream_recv yet) and stream 3 (active).
        let s1 = client
            .open_request(&make_request(Method::Post, "/paused"), false)
            .unwrap();
        let s3 = client
            .open_request(&make_request(Method::Post, "/fast"), false)
            .unwrap();

        // Attach a StreamCredit to stream 1 to exercise cross-worker recycle wakeup too.
        let control = MpscQueue::<ControlEvent>::with_pool(16, 4);
        let ctrl_tx = control.producer();
        let mut ctrl_rx = control.consumer();
        let wake = Arc::new(CountingWake::default());
        let credit = Arc::new(StreamCredit::new(
            StreamToken::new(0, s1),
            NonZeroU32::new(16_384).unwrap(),
            ctrl_tx,
            Some(wake.clone()),
        ));

        // Exhaust stream 1's entire 32 KiB stream window and leave 4 KiB queued behind it.
        client
            .send_data(
                s1,
                PieceChain::single(Piece::from(vec![b'p'; 36_864])),
                false,
            )
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        assert!(server.attach_stream_credit(s1, credit.clone()));
        assert_eq!(client.stream_send_window(s1), Some(0));

        // While stream 1 stays paused at window 0, send 256 KiB on stream 3 (4x the 64 KiB conn window!).
        let mut s3_received = 0usize;
        for _ in 0..16 {
            client
                .send_data(
                    s3,
                    PieceChain::single(Piece::from(vec![b'f'; 16_384])),
                    false,
                )
                .unwrap();
            s_ev.clear();
            pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
            for ev in &s_ev {
                if let H2Event::Data {
                    stream_id: 3, data, ..
                } = ev
                {
                    s3_received += data.len();
                    server.credit_stream_recv(s3, data.len() as u32);
                }
            }
            pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        }
        assert_eq!(s3_received, 256 * 1024);
        assert_eq!(client.stream_send_window(s1), Some(0));

        // Now worker recycles stream 1's 32 KiB -> triggers ControlEvent + ShardWake -> drain_stream_credit resumes s1!
        credit.credit(32_768);
        assert_eq!(wake.0.load(Ordering::Relaxed), 1);
        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::StreamCreditReplenished {
                token: StreamToken::new(0, s1),
            })
        );
        assert_eq!(server.drain_stream_credit(s1), 32_768);
        s_ev.clear();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H2Event::Data { stream_id: 1, data, .. } if data.len() == 4096
        )));
    }

    #[test]
    fn padded_data_immediately_credits_padding_without_leaking_window() {
        let cfg = H2Config {
            initial_stream_window_bytes: 1000,
            stream_window_update_threshold: 100,
            conn_recv_window_bytes: DEFAULT_INITIAL_WINDOW_SIZE,
            conn_window_update_threshold: 100,
            ..H2Config::default()
        };
        let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut s_ev = Vec::new();
        let mut enc = FrameEncoder::new();
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_settings(&[], &mut wire).unwrap();
        // Acknowledge server opening SETTINGS so the custom 1000-byte stream window is active.
        enc.encode_settings_ack(&mut wire);
        let hblock = hpack.encode_request(&make_request(Method::Post, "/pad"));
        enc.encode_headers(1, hblock, false, 16_384, &mut wire)
            .unwrap();

        // Send a PADDED DATA frame with 10 bytes payload + 150 bytes padding (1 + 150 = 151 pad bytes >= 100 threshold).
        let mut padded_frame = FrameHeader {
            length: 1 + 10 + 150,
            frame_type: FrameType::Data as u8,
            flags: FrameFlags::PADDED,
            stream_id: 1,
        }
        .encode()
        .to_vec();
        padded_frame.push(150);
        padded_frame.extend_from_slice(b"0123456789");
        padded_frame.extend_from_slice(&[0u8; 150]);
        wire.push(Piece::from(padded_frame));

        for seg in wire.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        let out = drain_wire(&mut server, 65_536);
        let frames = parse_all_frames(&out);

        // Stream window update MUST immediately credit the 151 padding bytes (not the 10 unconsumed payload bytes).
        assert!(frames.iter().any(|f| matches!(
            f,
            Frame::WindowUpdate {
                stream_id: 1,
                increment: 151
            }
        )));
        // Stream recv window is now 1000 - 161 + 151 = 990 (only the 10 unconsumed payload bytes outstanding).
        assert_eq!(server.stream_recv_window(1), Some(990));
    }

    #[test]
    fn content_length_mismatch_resets_stream_without_delivering_completion() {
        for (declared_cl, actual_body) in
            [("10", b"short".as_slice()), ("3", b"too-long".as_slice())]
        {
            let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
            let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
            let mut c_ev = Vec::new();
            let mut s_ev = Vec::new();
            pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
            s_ev.clear();

            let mut req = make_request(Method::Post, "/cl");
            req.headers.push(
                KnownHeader::ContentLength,
                HeaderValue::from_static(declared_cl).unwrap(),
            );
            let sid = client.open_request(&req, false).unwrap();
            client
                .send_data(
                    sid,
                    PieceChain::single(Piece::from(actual_body.to_vec())),
                    true,
                )
                .unwrap();

            pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

            assert!(
                s_ev.iter().any(|e| matches!(
                    e,
                    H2Event::StreamReset {
                        stream_id: 1,
                        error: ProtocolError::ProtocolViolation,
                        ..
                    }
                )),
                "cl={declared_cl} body_len={} must reset stream",
                actual_body.len()
            );
            assert!(
                !s_ev.iter().any(|e| matches!(
                    e,
                    H2Event::Data {
                        stream_id: 1,
                        end_stream: true,
                        ..
                    }
                )),
                "mismatched content-length must never deliver completion"
            );
        }
    }

    #[test]
    fn client_refuses_push_promise_with_goaway_protocol_error() {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        // Verify client opening SETTINGS explicitly sets SETTINGS_ENABLE_PUSH = 0.
        let open_wire = drain_wire(&mut client, 65_536);
        let open_frames = parse_all_frames(&open_wire);
        assert!(open_frames.iter().any(|f| matches!(
            f,
            Frame::Settings { ack: false, entries }
            if entries.contains(&Setting::known(SettingId::EnablePush, 0))
        )));

        let mut enc = FrameEncoder::new();
        let mut server_wire = PieceChain::empty();
        enc.encode_settings(&[], &mut server_wire).unwrap();
        enc.encode_push_promise(1, 2, Piece::from_static(b"\x82"), true, &mut server_wire)
            .unwrap();

        let mut err = None;
        for seg in server_wire.iter() {
            if let Err(e) = client.feed(seg.clone(), &mut c_ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::ProtocolError);
        let goaway_frames = parse_all_frames(&drain_wire(&mut client, 65_536));
        assert!(goaway_frames.iter().any(|f| matches!(
            f,
            Frame::GoAway { error_code, .. } if *error_code == H2ErrorCode::ProtocolError as u32
        )));
    }

    #[test]
    fn flood_budgets_trigger_goaway_enhance_your_calm() {
        let cfg = H2Config {
            flood: H2FloodConfig {
                max_rapid_resets: 2,
                max_ping_frames: 2,
                max_settings_frames: 2,
                max_empty_data_frames: 2,
                max_priority_frames: 2,
            },
            ..H2Config::default()
        };
        let mut enc = FrameEncoder::new();

        // 1. PING flood.
        let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut ev = Vec::new();
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_settings(&[], &mut wire).unwrap();
        for i in 0..3u8 {
            enc.encode_ping(false, [i; 8], &mut wire);
        }
        let mut err = None;
        for seg in wire.iter() {
            if let Err(e) = srv.feed(seg.clone(), &mut ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

        // 2. SETTINGS flood (initial + 2 = 3 > 2).
        let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        for _ in 0..3 {
            enc.encode_settings(&[], &mut wire).unwrap();
        }
        let mut err = None;
        for seg in wire.iter() {
            if let Err(e) = srv.feed(seg.clone(), &mut ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

        // 3. PRIORITY flood.
        let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_settings(&[], &mut wire).unwrap();
        for _ in 0..3 {
            enc.encode_priority(
                1,
                super::frame::PrioritySpec {
                    exclusive: false,
                    stream_dependency: 0,
                    weight: 16,
                },
                &mut wire,
            )
            .unwrap();
        }
        let mut err = None;
        for seg in wire.iter() {
            if let Err(e) = srv.feed(seg.clone(), &mut ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

        // 4. Empty DATA flood.
        let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_settings(&[], &mut wire).unwrap();
        let hb = hpack.encode_request(&make_request(Method::Post, "/empty"));
        enc.encode_headers(1, hb, false, 16_384, &mut wire).unwrap();
        for _ in 0..3 {
            enc.encode_data(1, PieceChain::empty(), false, &mut wire)
                .unwrap();
        }
        let mut err = None;
        for seg in wire.iter() {
            if let Err(e) = srv.feed(seg.clone(), &mut ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

        // 5. Rapid-reset flood.
        let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_settings(&[], &mut wire).unwrap();
        for idx in 0..3u32 {
            let sid = 1 + idx * 2;
            let hb = hpack.encode_request(&make_request(Method::Get, "/reset"));
            enc.encode_headers(sid, hb, true, 16_384, &mut wire)
                .unwrap();
            enc.encode_rst_stream(sid, H2ErrorCode::Cancel as u32, &mut wire)
                .unwrap();
        }
        let mut err = None;
        for seg in wire.iter() {
            if let Err(e) = srv.feed(seg.clone(), &mut ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);
        let goaway = parse_all_frames(&drain_wire(&mut srv, 65_536));
        assert!(goaway.iter().any(|f| matches!(
            f,
            Frame::GoAway { error_code, .. } if *error_code == H2ErrorCode::EnhanceYourCalm as u32
        )));
    }

    #[test]
    fn two_phase_graceful_goaway_drains_and_refuses_higher_streams() {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // Client opens stream 1 before shutdown.
        let s1 = client
            .open_request(&make_request(Method::Get, "/before"), true)
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // Server initiates two-phase graceful GOAWAY -> Phase 1 sends GOAWAY(MAX_STREAM_ID) + PING.
        server.start_graceful_shutdown();
        let phase1_wire = drain_wire(&mut server, 65_536);
        let phase1_frames = parse_all_frames(&phase1_wire);
        assert!(phase1_frames.iter().any(|f| matches!(
            f,
            Frame::GoAway {
                last_stream_id,
                error_code: 0,
                ..
            } if *last_stream_id == MAX_STREAM_ID
        )));
        let ping_opaque = phase1_frames
            .iter()
            .find_map(|f| match f {
                Frame::Ping { ack: false, opaque } => Some(*opaque),
                _ => None,
            })
            .expect("phase 1 must emit PING");

        // Feed phase 1 to client -> client replies with PING ACK.
        client.feed(Piece::from(phase1_wire), &mut c_ev).unwrap();
        let ack_wire = drain_wire(&mut client, 65_536);
        let ack_frames = parse_all_frames(&ack_wire);
        assert!(ack_frames.iter().any(|f| matches!(
            f,
            Frame::Ping { ack: true, opaque } if *opaque == ping_opaque
        )));

        // Feed PING ACK to server -> Phase 2 sends final GOAWAY(last_stream_id = 1).
        server.feed(Piece::from(ack_wire), &mut s_ev).unwrap();
        let phase2_wire = drain_wire(&mut server, 65_536);
        let phase2_frames = parse_all_frames(&phase2_wire);
        assert!(phase2_frames.iter().any(|f| matches!(
            f,
            Frame::GoAway {
                last_stream_id: 1,
                error_code: 0,
                ..
            }
        )));

        // A late client request on stream 3 (> 1) MUST be refused with RST_STREAM(REFUSED_STREAM).
        let mut enc = FrameEncoder::new();
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
        let mut late = PieceChain::empty();
        let hb = hpack.encode_request(&make_request(Method::Get, "/late"));
        enc.encode_headers(3, hb, true, 16_384, &mut late).unwrap();
        for seg in late.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        let rst_frames = parse_all_frames(&drain_wire(&mut server, 65_536));
        assert!(rst_frames.iter().any(|f| matches!(
            f,
            Frame::RstStream { stream_id: 3, error_code }
            if *error_code == H2ErrorCode::RefusedStream as u32
        )));

        // Stream 1 still finishes cleanly and server reports drained.
        server
            .send_response(
                s1,
                &ResponseHead::new(200).with_version(Version::Http2),
                true,
            )
            .unwrap();
        let _ = drain_wire(&mut server, 65_536);
        assert!(server.is_drained());
    }

    #[test]
    fn full_multiplexed_h2_transcript_is_1_byte_split_invariant() {
        let run_transcript = |chunk_size: usize| -> (Vec<H2Event>, Vec<H2Event>) {
            let cfg = H2Config {
                fair_quantum_bytes: 5,
                ..H2Config::default()
            };
            let mut client = H2Conn::new(H2Role::Client, cfg).unwrap();
            let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
            let mut c_ev = Vec::new();
            let mut s_ev = Vec::new();
            pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, chunk_size);

            let s1 = client
                .open_request(&make_request(Method::Post, "/a"), false)
                .unwrap();
            let s3 = client
                .open_request(&make_request(Method::Post, "/b"), false)
                .unwrap();
            client
                .send_data(
                    s1,
                    PieceChain::single(Piece::from_static(b"aaaaaaaaaaaa")),
                    true,
                )
                .unwrap();
            client
                .send_data(
                    s3,
                    PieceChain::single(Piece::from_static(b"bbbbbbbbbbbb")),
                    true,
                )
                .unwrap();
            pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, chunk_size);

            server
                .send_response(
                    s1,
                    &ResponseHead::new(200).with_version(Version::Http2),
                    false,
                )
                .unwrap();
            server
                .send_response(
                    s3,
                    &ResponseHead::new(201).with_version(Version::Http2),
                    false,
                )
                .unwrap();
            server
                .send_data(
                    s1,
                    PieceChain::single(Piece::from_static(b"reply-one-payload")),
                    true,
                )
                .unwrap();
            server
                .send_data(
                    s3,
                    PieceChain::single(Piece::from_static(b"reply-two-payload")),
                    true,
                )
                .unwrap();
            pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, chunk_size);
            assert_eq!(client.active_stream_count(), 0);
            assert_eq!(server.active_stream_count(), 0);
            (c_ev, s_ev)
        };

        let (base_c, base_s) = run_transcript(0);
        for chunk_size in [1, 7, 31] {
            let (c, s) = run_transcript(chunk_size);
            assert_eq!(
                c, base_c,
                "client events differed at chunk_size={chunk_size}"
            );
            assert_eq!(
                s, base_s,
                "server events differed at chunk_size={chunk_size}"
            );
        }
    }

    #[test]
    fn fair_quantum_round_robin_interleaves_concurrent_streams_and_handles_1_byte_poll_write() {
        let cfg = H2Config {
            fair_quantum_bytes: 4,
            ..H2Config::default()
        };
        let mut client = H2Conn::new(H2Role::Client, cfg).unwrap();
        let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        let s1 = client
            .open_request(&make_request(Method::Post, "/s1"), false)
            .unwrap();
        let s3 = client
            .open_request(&make_request(Method::Post, "/s3"), false)
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        client
            .send_data(
                s1,
                PieceChain::single(Piece::from_static(b"AAAABBBBCCCC")),
                true,
            )
            .unwrap();
        client
            .send_data(
                s3,
                PieceChain::single(Piece::from_static(b"111122223333")),
                true,
            )
            .unwrap();

        let wire = drain_wire(&mut client, 65_536);
        let frames = parse_all_frames(&wire);
        let data_order: Vec<(u32, Vec<u8>)> = frames
            .into_iter()
            .filter_map(|f| match f {
                Frame::Data {
                    stream_id, payload, ..
                } => Some((stream_id, payload.as_slice().to_vec())),
                _ => None,
            })
            .collect();
        assert_eq!(
            data_order,
            vec![
                (1, b"AAAA".to_vec()),
                (3, b"1111".to_vec()),
                (1, b"BBBB".to_vec()),
                (3, b"2222".to_vec()),
                (1, b"CCCC".to_vec()),
                (3, b"3333".to_vec()),
            ]
        );

        // Also verify 1-byte poll_write staging never corrupts framing across a full request.
        let s5 = client
            .open_request(&make_request(Method::Post, "/tiny-budget"), false)
            .unwrap();
        client
            .send_data(
                s5,
                PieceChain::single(Piece::from_static(b"staged-1b-ok")),
                true,
            )
            .unwrap();
        let tiny_wire = drain_wire(&mut client, 1);
        s_ev.clear();
        server.feed(Piece::from(tiny_wire), &mut s_ev).unwrap();
        let mut s5_body = Vec::new();
        for ev in &s_ev {
            if let H2Event::Data {
                stream_id: 5, data, ..
            } = ev
            {
                s5_body.extend_from_slice(data.as_slice());
            }
        }
        assert_eq!(s5_body, b"staged-1b-ok");
    }

    #[test]
    fn stream_window_update_zero_and_overflow_reset_only_target_stream() {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        let s1 = client
            .open_request(&make_request(Method::Post, "/wu0"), false)
            .unwrap();
        let s3 = client
            .open_request(&make_request(Method::Post, "/overflow"), false)
            .unwrap();
        let s5 = client
            .open_request(&make_request(Method::Get, "/healthy"), true)
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // Stream WINDOW_UPDATE(s1, 0) -> resets s1 with PROTOCOL_ERROR.
        let mut bad_wu0 = FrameHeader {
            length: 4,
            frame_type: FrameType::WindowUpdate as u8,
            flags: FrameFlags::EMPTY,
            stream_id: s1,
        }
        .encode()
        .to_vec();
        bad_wu0.extend_from_slice(&0u32.to_be_bytes());
        c_ev.clear();
        client.feed(Piece::from(bad_wu0), &mut c_ev).unwrap();
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H2Event::StreamReset {
                stream_id: 1,
                error: ProtocolError::ProtocolViolation,
                ..
            }
        )));

        // Stream WINDOW_UPDATE(s3, MAX_WINDOW_SIZE) -> overflows -> FLOW_CONTROL_ERROR.
        let mut enc = FrameEncoder::new();
        let mut over = PieceChain::empty();
        enc.encode_window_update(s3, MAX_WINDOW_SIZE, &mut over)
            .unwrap();
        c_ev.clear();
        for seg in over.iter() {
            client.feed(seg.clone(), &mut c_ev).unwrap();
        }
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H2Event::StreamReset {
                stream_id: 3,
                error: ProtocolError::FlowControlError,
                ..
            }
        )));

        // Sibling stream 5 stays healthy and completes cleanly.
        assert_eq!(
            client.stream_state(s5),
            Some(H2StreamState::HalfClosedLocal)
        );
        server
            .send_response(
                s5,
                &ResponseHead::new(200).with_version(Version::Http2),
                true,
            )
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H2Event::ResponseHeaders {
                stream_id: 5,
                end_stream: true,
                ..
            }
        )));
    }

    #[test]
    fn settings_initial_window_size_overflow_fails_connection_with_flow_control_error() {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        let s1 = client
            .open_request(&make_request(Method::Post, "/overflow-settings"), false)
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        // First increase s1's window via WINDOW_UPDATE so its send_window is near i32::MAX.
        let mut enc = FrameEncoder::new();
        let mut wire = PieceChain::empty();
        enc.encode_window_update(s1, MAX_WINDOW_SIZE - 65_535, &mut wire)
            .unwrap();
        // Now increase peer SETTINGS_INITIAL_WINDOW_SIZE by +1 -> delta +1 overflows i32::MAX!
        enc.encode_settings(
            &[Setting::known(SettingId::InitialWindowSize, 65_536)],
            &mut wire,
        )
        .unwrap();

        let mut err = None;
        for seg in wire.iter() {
            if let Err(e) = client.feed(seg.clone(), &mut c_ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::FlowControlError);
    }

    #[test]
    fn preface_mismatch_non_settings_first_frame_and_server_push_promise_fail_connection() {
        let mut srv = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut ev = Vec::new();
        let mut bad_preface = *CLIENT_PREFACE;
        bad_preface[10] = b'X';
        let err = srv
            .feed(Piece::from(bad_preface.to_vec()), &mut ev)
            .unwrap_err();
        assert_eq!(err.code, H2ErrorCode::ProtocolError);

        let mut srv2 = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut enc = FrameEncoder::new();
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_ping(false, [0; 8], &mut wire);
        let mut err2 = None;
        for seg in wire.iter() {
            if let Err(e) = srv2.feed(seg.clone(), &mut ev) {
                err2 = Some(e);
                break;
            }
        }
        assert_eq!(err2.unwrap().code, H2ErrorCode::ProtocolError);

        let mut srv3 = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut wire3 = PieceChain::empty();
        enc.encode_preface(&mut wire3);
        enc.encode_settings(&[], &mut wire3).unwrap();
        enc.encode_push_promise(1, 2, Piece::from_static(b"\x82"), true, &mut wire3)
            .unwrap();
        let mut err3 = None;
        for seg in wire3.iter() {
            if let Err(e) = srv3.feed(seg.clone(), &mut ev) {
                err3 = Some(e);
                break;
            }
        }
        assert_eq!(err3.unwrap().code, H2ErrorCode::ProtocolError);
    }

    #[test]
    fn pre_flush_stream_reset_avoids_idle_rst_and_preserves_hpack_sync() {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        let mut req1 = make_request(Method::Get, "/cancelled-before-wire");
        req1.headers.push(
            HeaderName::from_static("x-unique-cancelled").unwrap(),
            HeaderValue::from_static("never-sent").unwrap(),
        );
        let s1 = client.open_request(&req1, true).unwrap();
        // Cancel s1 BEFORE poll_write transmits its HEADERS: must NOT emit RST_STREAM on idle stream
        // and must NOT mutate HPACK dynamic table.
        client.reset_stream(s1, H2ErrorCode::Cancel).unwrap();

        let mut req3 = make_request(Method::Get, "/kept");
        req3.headers.push(
            HeaderName::from_static("x-kept").unwrap(),
            HeaderValue::from_static("still-valid").unwrap(),
        );
        let s3 = client.open_request(&req3, true).unwrap();
        assert_eq!(s3, 3);

        s_ev.clear();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H2Event::RequestHeaders { stream_id: 3, head, end_stream: true }
            if head.target.as_slice() == b"/kept"
                && head.headers.get_str("x-kept").map(HeaderValue::as_str) == Some("still-valid")
        )));
    }

    #[test]
    fn post_goaway_phase2_in_flight_frames_for_refused_streams_are_ignored_cleanly() {
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut s_ev = Vec::new();
        let mut enc = FrameEncoder::new();
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

        // Handshake + stream 1 open.
        let mut wire = PieceChain::empty();
        enc.encode_preface(&mut wire);
        enc.encode_settings(&[], &mut wire).unwrap();
        enc.encode_settings_ack(&mut wire);
        let h1 = hpack.encode_request(&make_request(Method::Post, "/active"));
        enc.encode_headers(1, h1, false, 16_384, &mut wire).unwrap();
        for seg in wire.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        let _ = drain_wire(&mut server, 65_536);

        // Complete two-phase GOAWAY (final last_stream_id = 1).
        server.start_graceful_shutdown();
        let out1 = drain_wire(&mut server, 65_536);
        let ping_opaque = parse_all_frames(&out1)
            .into_iter()
            .find_map(|f| match f {
                Frame::Ping { ack: false, opaque } => Some(opaque),
                _ => None,
            })
            .expect("graceful shutdown PING");
        let mut ack_wire = PieceChain::empty();
        enc.encode_ping(true, ping_opaque, &mut ack_wire);
        for seg in ack_wire.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        let _ = drain_wire(&mut server, 65_536);

        let conn_win_before = server.conn_recv_window();

        // Client had stream 3 in flight (HEADERS + DATA + WINDOW_UPDATE + trailers + RST_STREAM).
        let mut inflight = PieceChain::empty();
        let h3 = hpack.encode_request(&make_request(Method::Post, "/refused"));
        enc.encode_headers(3, h3, false, 16_384, &mut inflight)
            .unwrap();
        enc.encode_data(
            3,
            PieceChain::single(Piece::from_static(b"in-flight-body")),
            false,
            &mut inflight,
        )
        .unwrap();
        enc.encode_window_update(3, 1024, &mut inflight).unwrap();
        let trailers = HeaderList::new();
        let t3 = hpack.encode_trailers(&trailers);
        enc.encode_headers(3, t3, true, 16_384, &mut inflight)
            .unwrap();
        enc.encode_rst_stream(3, H2ErrorCode::Cancel as u32, &mut inflight)
            .unwrap();

        for seg in inflight.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        assert!(
            !server.is_closed(),
            "post-GOAWAY in-flight frames must not abort connection"
        );
        // Connection receive window MUST still account for the 14-byte DATA frame.
        assert_eq!(server.conn_recv_window(), conn_win_before - 14);

        // Stream 1 must remain healthy and able to finish.
        server
            .send_response(
                1,
                &ResponseHead::new(200).with_version(Version::Http2),
                true,
            )
            .unwrap();
        let mut finish1 = PieceChain::empty();
        enc.encode_data(1, PieceChain::empty(), true, &mut finish1)
            .unwrap();
        for seg in finish1.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        let _ = drain_wire(&mut server, 65_536);
        assert!(server.is_drained());
    }

    #[test]
    fn rfc_default_hpack_and_stream_window_apply_until_opening_settings_acked() {
        let cfg = H2Config {
            max_hpack_table_bytes: 128,
            initial_stream_window_bytes: 1024,
            stream_window_update_threshold: 512,
            ..H2Config::default()
        };
        let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut s_ev = Vec::new();
        let mut enc = FrameEncoder::new();
        // Client sends first-flight request using RFC default 4096-byte HPACK table and 4096-byte
        // DATA payload BEFORE acknowledging server's smaller opening SETTINGS.
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

        let mut req = make_request(Method::Post, "/first-flight");
        req.headers.push(
            HeaderName::from_static("x-big-first-flight").unwrap(),
            HeaderValue::from_bytes(&vec![b'a'; 256]).unwrap(),
        );
        let h1 = hpack.encode_request(&req);
        let mut req2 = make_request(Method::Post, "/first-flight-2");
        req2.headers.push(
            HeaderName::from_static("x-big-first-flight").unwrap(),
            HeaderValue::from_bytes(&vec![b'a'; 256]).unwrap(),
        );
        let h3 = hpack.encode_request(&req2);

        let mut flight1 = PieceChain::empty();
        enc.encode_preface(&mut flight1);
        enc.encode_settings(&[], &mut flight1).unwrap();
        enc.encode_headers(1, h1, false, 16_384, &mut flight1)
            .unwrap();
        enc.encode_data(
            1,
            PieceChain::single(Piece::from(vec![b'x'; 4096])),
            false,
            &mut flight1,
        )
        .unwrap();
        enc.encode_headers(3, h3, true, 16_384, &mut flight1)
            .unwrap();

        for seg in flight1.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        assert!(
            !server.is_closed(),
            "first-flight RFC-default HPACK and stream DATA must succeed before SETTINGS ACK"
        );
        assert_eq!(server.stream_recv_window(1), Some(65_535 - 4096));
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H2Event::RequestHeaders { stream_id: 3, head, .. }
            if head.headers.get_str("x-big-first-flight").map(|v| v.as_str().len()) == Some(256)
        )));

        // Now client acknowledges server's SETTINGS -> 1024-byte initial window delta applies to
        // existing stream 1 (making recv_window negative), and new stream 5 starts at 1024.
        let mut ack_and_s5 = PieceChain::empty();
        enc.encode_settings_ack(&mut ack_and_s5);
        hpack.update_max_table_size(128);
        let h5 = hpack.encode_request(&make_request(Method::Post, "/post-ack"));
        enc.encode_headers(5, h5, false, 16_384, &mut ack_and_s5)
            .unwrap();
        for seg in ack_and_s5.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        assert_eq!(server.stream_recv_window(1), Some(1024 - 4096));
        assert_eq!(server.stream_recv_window(5), Some(1024));

        // A legal 0-byte DATA(END_STREAM) on stream 1 with negative recv_window must succeed.
        let mut eos1 = PieceChain::empty();
        enc.encode_data(1, PieceChain::empty(), true, &mut eos1)
            .unwrap();
        for seg in eos1.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H2Event::Data {
                stream_id: 1,
                data,
                end_stream: true
            } if data.is_empty()
        )));

        // After SETTINGS ACK, a Dynamic Table Size Update > 128 MUST fail with COMPRESSION_ERROR.
        let mut bad_hpack = PieceChain::empty();
        // Raw HPACK Dynamic Table Size Update to 256 (exceeds acked 128).
        let mut bad_block = Vec::new();
        super::super::huffman::encode_prefix_int(0x20, 5, 256, &mut bad_block);
        enc.encode_headers(7, Piece::from(bad_block), true, 16_384, &mut bad_hpack)
            .unwrap();
        let mut err = None;
        for seg in bad_hpack.iter() {
            if let Err(e) = server.feed(seg.clone(), &mut s_ev) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err.unwrap().code, H2ErrorCode::CompressionError);
    }

    #[test]
    fn client_rejects_non_empty_data_on_204_and_304_responses() {
        for status in [204u16, 304u16] {
            let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
            let mut c_ev = Vec::new();
            let _ = drain_wire(&mut client, 65_536);

            let sid = client
                .open_request(&make_request(Method::Get, "/no-body"), true)
                .unwrap();
            let _ = drain_wire(&mut client, 65_536);

            let mut enc = FrameEncoder::new();
            let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
            let mut wire = PieceChain::empty();
            enc.encode_settings(&[], &mut wire).unwrap();
            enc.encode_settings_ack(&mut wire);
            let rblock =
                hpack.encode_response(&ResponseHead::new(status).with_version(Version::Http2));
            enc.encode_headers(sid, rblock, false, 16_384, &mut wire)
                .unwrap();
            enc.encode_data(
                sid,
                PieceChain::single(Piece::from_static(b"forbidden-body")),
                true,
                &mut wire,
            )
            .unwrap();

            for seg in wire.iter() {
                client.feed(seg.clone(), &mut c_ev).unwrap();
            }
            assert!(
                c_ev.iter().any(|e| matches!(
                    e,
                    H2Event::StreamReset { stream_id, raw_code, .. }
                    if *stream_id == sid && *raw_code == H2ErrorCode::ProtocolError as u32
                )),
                "status {status} with non-empty DATA must reset stream with PROTOCOL_ERROR"
            );
            assert!(
                !c_ev
                    .iter()
                    .any(|e| matches!(e, H2Event::Data { stream_id, .. } if *stream_id == sid)),
                "forbidden DATA for status {status} must not be delivered"
            );
        }
    }

    #[test]
    fn client_rejects_enable_push_1_malformed_initial_priority_and_caps_window_update() {
        // 1. Server SETTINGS_ENABLE_PUSH = 1 rejected by client with PROTOCOL_ERROR.
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut ev = Vec::new();
        let mut enc = FrameEncoder::new();
        let mut wire = PieceChain::empty();
        enc.encode_settings(&[Setting::known(SettingId::EnablePush, 1)], &mut wire)
            .unwrap();
        let err = client
            .feed(wire.iter().next().unwrap().clone(), &mut ev)
            .unwrap_err();
        assert_eq!(err.code, H2ErrorCode::ProtocolError);

        // 2. Malformed PRIORITY (len != 5) during AwaitingPeerSettings fails with PROTOCOL_ERROR.
        let mut client2 = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut bad_prio = FrameHeader {
            length: 4,
            frame_type: FrameType::Priority as u8,
            flags: 0,
            stream_id: 1,
        }
        .encode()
        .to_vec();
        bad_prio.extend_from_slice(&[0u8; 4]);
        let err2 = client2.feed(Piece::from(bad_prio), &mut ev).unwrap_err();
        assert_eq!(err2.code, H2ErrorCode::ProtocolError);

        // 3. Duplicate/excess credit_stream_recv caps WINDOW_UPDATE at MAX_WINDOW_SIZE - recv_window.
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut s_ev = Vec::new();
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
        let mut w3 = PieceChain::empty();
        enc.encode_preface(&mut w3);
        enc.encode_settings(&[], &mut w3).unwrap();
        enc.encode_settings_ack(&mut w3);
        let h1 = hpack.encode_request(&make_request(Method::Post, "/cap"));
        enc.encode_headers(1, h1, false, 16_384, &mut w3).unwrap();
        for seg in w3.iter() {
            server.feed(seg.clone(), &mut s_ev).unwrap();
        }
        let _ = drain_wire(&mut server, 65_536);

        server.credit_stream_recv(1, u32::MAX);
        assert_eq!(server.stream_recv_window(1), Some(MAX_WINDOW_SIZE as i32));
        let out1 = drain_wire(&mut server, 65_536);
        let frames1 = parse_all_frames(&out1);
        assert!(frames1.iter().any(|f| matches!(
            f,
            Frame::WindowUpdate { stream_id: 1, increment }
            if *increment == MAX_WINDOW_SIZE - DEFAULT_INITIAL_WINDOW_SIZE
        )));

        // Calling credit_stream_recv again at MAX_WINDOW_SIZE must emit NO WINDOW_UPDATE.
        server.credit_stream_recv(1, u32::MAX);
        assert_eq!(server.stream_recv_window(1), Some(MAX_WINDOW_SIZE as i32));
        let out2 = drain_wire(&mut server, 65_536);
        assert!(out2.is_empty());
    }
}
