//! Sans-IO HTTP/3 (RFC 9114) + QPACK (RFC 9204) + `quinn-proto` endpoint/connection/timer core
//! and `Alt-Svc` parser/policy hook.
//!
//! - [`frame`]: RFC 9000 varint codec, incremental 1-byte split-invariant RFC 9114 frame parser
//!   (rejecting reserved HTTP/2 frame types and forbidden/duplicate `SETTINGS`, skipping unknown
//!   and GREASE frames without buffering), and zero-copy [`PieceChain`] frame encoders.
//! - [`qpack`]: Complete 99-entry RFC 9204 Appendix A static table, shared [`crate::proto::huffman`]
//!   codec, static-only default mode (`max_table_capacity = 0`) + optional bounded dynamic table
//!   mode, never-indexed sensitive headers, and RFC 9114 section 4.3 header/trailer validation.
//! - [`H3Conn`]: HTTP/3 protocol state machine layered over [`quinn_proto::Connection`] with
//!   critical unidirectional stream enforcement (`H3_CLOSED_CRITICAL_STREAM`), demand-driven
//!   `RecvStream` backpressure, inclusive (`>=`) two-phase `GOAWAY`, and 0-RTT policy.
//! - [`H3EndpointCore`]: Sans-IO [`quinn_proto::Endpoint`] driver storing connections in
//!   `Vec<Option<...>>` indexed directly by [`quinn_proto::ConnectionHandle`] `.0`, pumping
//!   `poll_endpoint_events()` in lockstep for handle reclamation, and multiplexing all connection
//!   deadlines in a zero-allocation [`IndexedHeap<Instant>`].
//!
//! [`PieceChain`]: crate::piece::PieceChain

pub mod frame;
pub mod qpack;

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;
use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;
use std::time::Instant;

use bytes::{Bytes, BytesMut};
use euhedral_data_structures::collections::{IndexedHeap, ListHead, ListLink, Slab};
use quinn_proto::{
    ClientConfig as QuinnClientConfig, ConnectError, Connection as QuinnConnection,
    ConnectionHandle, DatagramEvent, Dir, EcnCodepoint, Endpoint as QuinnEndpoint,
    EndpointConfig as QuinnEndpointConfig, Event as QuinnEvent, ReadError,
    ServerConfig as QuinnServerConfig, StreamEvent, StreamId, WriteError as QuinnWriteError,
};

use crate::error::ProtocolError;
use crate::message::{
    HeaderList, HeaderValue, Method, RequestHead, ResponseHead, is_tchar, status_has_no_body,
};
use crate::piece::{Piece, PieceChain};

use self::frame::{
    DEFAULT_MAX_CONTROL_FRAME_BYTES, DEFAULT_MAX_UNKNOWN_FRAME_BYTES, H3ErrorCode, H3Frame,
    H3FrameEncoder, H3FrameParser, H3FrameParserConfig, H3Settings, H3UniStreamType, MAX_VARINT,
    VarIntDecoder,
};
use self::qpack::{
    QpackConfig, QpackDecodeStatus, QpackDecoder, QpackEncoder, QpackRawHeader,
    validate_request_headers, validate_response_headers, validate_trailers,
};

/// Largest valid client-initiated bidirectional QUIC stream ID (`(2^62 - 1) & !0x3 = 2^62 - 4`).
pub const MAX_CLIENT_BIDI_STREAM_ID: u64 = MAX_VARINT & !0x3;

/// Endpoint role of an [`H3Conn`] or [`H3EndpointCore`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H3Role {
    /// Initiates bidirectional request streams (`0, 4, 8, ...`).
    Client = 0,
    /// Accepts client-initiated bidirectional request streams (`0, 4, 8, ...`).
    Server = 1,
}

impl H3Role {
    /// Decodes an [`H3Role`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Client),
            1 => Some(Self::Server),
            _ => None,
        }
    }
}

// ============================================================================
// Alt-Svc Discovery Parser & Policy Hook (RFC 7838; No Silent Upgrade)
// ============================================================================

/// A single parsed RFC 7838 `Alt-Svc` alternative service record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AltSvcRecord {
    /// Protocol ALPN identifier (e.g., `"h3"`).
    pub alpn: Piece,
    /// Optional alternative host (None means same origin host as the response).
    pub host: Option<Piece>,
    /// Alternative port (`1..=65535`).
    pub port: u16,
    /// Optional freshness lifetime in seconds (`ma=...`).
    pub max_age: Option<u64>,
    /// Whether `persist=1` was specified.
    pub persist: bool,
}

/// Error returned when parsing a malformed `Alt-Svc` header value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AltSvcError {
    /// Header value was empty or contained an empty list entry.
    Empty,
    /// Missing `=` separator or invalid ALPN token.
    MalformedEntry,
    /// Authority was not a properly quoted `"[host]:port"` string.
    MalformedAuthority,
    /// Port was missing, `0`, non-numeric, or above `65535`.
    InvalidPort,
    /// Malformed parameter (e.g., non-numeric `ma`).
    InvalidParameter,
}

impl fmt::Display for AltSvcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for AltSvcError {}

/// Parses an RFC 7838 `Alt-Svc` header value into typed [`AltSvcRecord`] entries.
///
/// Returns an empty `Vec` for `Alt-Svc: clear`.
pub fn parse_alt_svc(value: &[u8]) -> Result<Vec<AltSvcRecord>, AltSvcError> {
    let s = std::str::from_utf8(value)
        .map_err(|_| AltSvcError::MalformedEntry)?
        .trim();
    if s.is_empty() {
        return Err(AltSvcError::Empty);
    }
    if s.eq_ignore_ascii_case("clear") {
        return Ok(Vec::new());
    }

    let mut records = Vec::new();
    for entry in split_unquoted(s, b',')? {
        let entry = entry.trim();
        if entry.is_empty() {
            return Err(AltSvcError::Empty);
        }
        let mut parts = split_unquoted(entry, b';')?.into_iter();
        let first = parts.next().ok_or(AltSvcError::MalformedEntry)?.trim();
        let (alpn_raw, auth_raw) = first.split_once('=').ok_or(AltSvcError::MalformedEntry)?;
        if alpn_raw.is_empty() || !alpn_raw.bytes().all(is_tchar) {
            return Err(AltSvcError::MalformedEntry);
        }
        let auth = unquote_alt_authority(auth_raw.trim())?;
        let (host, port) = parse_alt_authority(auth)?;

        let mut max_age: Option<u64> = None;
        let mut persist = false;
        for param in parts {
            let p = param.trim();
            if p.is_empty() {
                continue;
            }
            let (k, v) = p.split_once('=').ok_or(AltSvcError::InvalidParameter)?;
            let k = k.trim();
            let v = v.trim().trim_matches('"');
            if k.eq_ignore_ascii_case("ma") {
                let secs = v
                    .parse::<u64>()
                    .map_err(|_| AltSvcError::InvalidParameter)?;
                max_age = Some(secs);
            } else if k.eq_ignore_ascii_case("persist") && v == "1" {
                persist = true;
            }
        }

        records.push(AltSvcRecord {
            alpn: Piece::from(alpn_raw.as_bytes().to_vec()),
            host: host.map(|h| Piece::from(h.as_bytes().to_vec())),
            port,
            max_age,
            persist,
        });
    }
    Ok(records)
}

fn split_unquoted(input: &str, delim: u8) -> Result<Vec<&str>, AltSvcError> {
    let mut parts = Vec::new();
    let bytes = input.as_bytes();
    let mut in_quotes = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (i, &b) in bytes.iter().enumerate() {
        if escaped {
            escaped = false;
            continue;
        }
        if in_quotes && b == b'\\' {
            escaped = true;
            continue;
        }
        if b == b'"' {
            in_quotes = !in_quotes;
            continue;
        }
        if !in_quotes && b == delim {
            parts.push(&input[start..i]);
            start = i + 1;
        }
    }
    if in_quotes {
        return Err(AltSvcError::MalformedAuthority);
    }
    parts.push(&input[start..]);
    Ok(parts)
}

fn unquote_alt_authority(raw: &str) -> Result<&str, AltSvcError> {
    let inner = raw
        .strip_prefix('"')
        .and_then(|r| r.strip_suffix('"'))
        .ok_or(AltSvcError::MalformedAuthority)?;
    if inner.is_empty() {
        return Err(AltSvcError::MalformedAuthority);
    }
    Ok(inner)
}

fn parse_alt_authority(auth: &str) -> Result<(Option<&str>, u16), AltSvcError> {
    let (host_str, port_str) = if let Some(rest) = auth.strip_prefix('[') {
        let (ipv6, after) = rest
            .split_once(']')
            .ok_or(AltSvcError::MalformedAuthority)?;
        let port_s = after.strip_prefix(':').ok_or(AltSvcError::InvalidPort)?;
        if ipv6.is_empty() {
            return Err(AltSvcError::MalformedAuthority);
        }
        (Some(&auth[..ipv6.len() + 2]), port_s)
    } else {
        let (h, p) = auth.rsplit_once(':').ok_or(AltSvcError::InvalidPort)?;
        if h.is_empty() {
            (None, p)
        } else {
            (Some(h), p)
        }
    };
    if port_str.is_empty() || !port_str.bytes().all(|b| b.is_ascii_digit()) {
        return Err(AltSvcError::InvalidPort);
    }
    let port = port_str
        .parse::<u16>()
        .map_err(|_| AltSvcError::InvalidPort)?;
    if port == 0 {
        return Err(AltSvcError::InvalidPort);
    }
    Ok((host_str, port))
}

/// Caller policy decision for parsed `Alt-Svc` records.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum AltSvcDecision {
    /// Ignore `Alt-Svc` advertisements (default -- never silently switches protocols or ports).
    #[default]
    Ignore,
    /// Caller explicitly accepts a chosen [`AltSvcRecord`].
    Accept(AltSvcRecord),
}

/// Caller-supplied hook inspecting parsed `Alt-Svc` records.
pub trait AltSvcPolicy: Send + Sync + fmt::Debug {
    fn on_alt_svc(&self, records: &[AltSvcRecord]) -> AltSvcDecision;
}

/// Default [`AltSvcPolicy`] that ignores every `Alt-Svc` advertisement.
#[derive(Clone, Copy, Debug, Default)]
pub struct IgnoreAltSvcPolicy;

impl AltSvcPolicy for IgnoreAltSvcPolicy {
    #[inline]
    fn on_alt_svc(&self, _records: &[AltSvcRecord]) -> AltSvcDecision {
        AltSvcDecision::Ignore
    }
}

// ============================================================================
// H3Config & Errors
// ============================================================================

/// Validation error returned when constructing [`H3Conn`] or [`H3EndpointCore`] with invalid
/// [`H3Config`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H3ConfigError {
    /// `max_field_section_size` was `0`.
    ZeroMaxFieldSectionSize,
    /// `max_header_count` was `0`.
    ZeroMaxHeaderCount,
    /// `max_connections` was `0`.
    ZeroMaxConnections,
    /// `max_tracked_streams` was set to `Some(0)`.
    ZeroMaxTrackedStreams,
    /// `initial_stream_recv_credit_bytes` was `0`.
    ZeroInitialStreamRecvCredit,
    /// The configured stream storage could not be reserved.
    StreamCapacity(usize),
    /// The configured connection storage could not be reserved.
    ConnectionCapacity(usize),
}

impl fmt::Display for H3ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ZeroMaxFieldSectionSize => {
                f.write_str("max_field_section_size must be > 0, got 0")
            }
            Self::ZeroMaxHeaderCount => f.write_str("max_header_count must be > 0, got 0"),
            Self::ZeroMaxConnections => f.write_str("max_connections must be > 0, got 0"),
            Self::ZeroMaxTrackedStreams => f.write_str("max_tracked_streams must be > 0 when set"),
            Self::ZeroInitialStreamRecvCredit => {
                f.write_str("initial_stream_recv_credit_bytes must be > 0, got 0")
            }
            Self::StreamCapacity(limit) => write!(f, "cannot reserve {limit} HTTP/3 streams"),
            Self::ConnectionCapacity(limit) => write!(f, "cannot reserve {limit} QUIC connections"),
        }
    }
}

impl Error for H3ConfigError {}

/// An outbound QUIC connection could not be started.
#[derive(Debug)]
pub enum H3ConnectError {
    /// Local connection or stream storage could not be reserved.
    Capacity(H3ConfigError),
    /// The QUIC endpoint refused the connection.
    Transport(ConnectError),
}

impl fmt::Display for H3ConnectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Capacity(err) => fmt::Display::fmt(err, f),
            Self::Transport(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl Error for H3ConnectError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Capacity(err) => Some(err),
            Self::Transport(err) => Some(err),
        }
    }
}

/// Caller-configurable bounds and protocol settings for HTTP/3 (`H3Conn` and `H3EndpointCore`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct H3Config {
    /// `SETTINGS_QPACK_MAX_TABLE_CAPACITY` (default `0`: static-only, zero cross-stream HOL).
    pub qpack_max_table_capacity: usize,
    /// `SETTINGS_QPACK_BLOCKED_STREAMS` (default `0` in static-only mode).
    pub qpack_blocked_streams: usize,
    /// `SETTINGS_MAX_FIELD_SECTION_SIZE` (default 64 KiB).
    pub max_field_section_size: usize,
    /// Maximum header fields per request/response/trailer block (default 128).
    pub max_header_count: usize,
    /// Maximum unknown / GREASE frame payload bytes to skip (default 64 KiB).
    pub max_unknown_frame_bytes: u64,
    /// Maximum cumulative body bytes accepted per inbound stream (default 16 MiB).
    ///
    /// `u64::MAX` means no cap; the counter never wraps.
    pub max_body_bytes: u64,
    /// Maximum `1xx` interim responses accepted per client stream (default 4).
    pub max_interim_responses: usize,
    /// Maximum concurrent QUIC connections accepted by [`H3EndpointCore`] (default 1024).
    pub max_connections: usize,
    /// Maximum outbound connections tracked by a client endpoint. `None` permits growth.
    pub max_outbound_connections: Option<usize>,
    /// Maximum bidirectional streams tracked per connection. `None` permits growth.
    pub max_tracked_streams: Option<usize>,
    /// Initial per-stream receive credit bytes before downstream `credit_stream_recv` (default 64 KiB).
    pub initial_stream_recv_credit_bytes: usize,
    /// Whether 0-RTT early data is accepted for safe idempotent methods (default `false`).
    pub enable_0rtt: bool,
    /// Optional `Alt-Svc` header value configured by the caller.
    pub alt_svc: Option<HeaderValue>,
}

impl Default for H3Config {
    fn default() -> Self {
        Self {
            qpack_max_table_capacity: 0,
            qpack_blocked_streams: 0,
            max_field_section_size: 64 * 1024,
            max_header_count: 128,
            max_unknown_frame_bytes: DEFAULT_MAX_UNKNOWN_FRAME_BYTES,
            max_body_bytes: 16 * 1024 * 1024,
            max_interim_responses: 4,
            max_connections: 1024,
            max_outbound_connections: None,
            max_tracked_streams: None,
            initial_stream_recv_credit_bytes: 64 * 1024,
            enable_0rtt: false,
            alt_svc: None,
        }
    }
}

impl H3Config {
    /// Validates every configuration bound at entry.
    pub fn validate(&self) -> Result<(), H3ConfigError> {
        if self.max_field_section_size == 0 {
            return Err(H3ConfigError::ZeroMaxFieldSectionSize);
        }
        if self.max_header_count == 0 {
            return Err(H3ConfigError::ZeroMaxHeaderCount);
        }
        if self.max_connections == 0 {
            return Err(H3ConfigError::ZeroMaxConnections);
        }
        if self.max_tracked_streams == Some(0) {
            return Err(H3ConfigError::ZeroMaxTrackedStreams);
        }
        if self.initial_stream_recv_credit_bytes == 0 {
            return Err(H3ConfigError::ZeroInitialStreamRecvCredit);
        }
        Ok(())
    }

    fn local_settings(&self) -> H3Settings {
        H3Settings {
            qpack_max_table_capacity: self.qpack_max_table_capacity as u64,
            max_field_section_size: Some(self.max_field_section_size as u64),
            qpack_blocked_streams: self.qpack_blocked_streams as u64,
        }
    }

    fn qpack_config(&self) -> QpackConfig {
        QpackConfig {
            max_table_capacity: self.qpack_max_table_capacity,
            max_blocked_streams: self.qpack_blocked_streams,
            max_field_section_size: self.max_field_section_size,
            max_header_count: self.max_header_count,
        }
    }

    fn frame_parser_config(&self) -> H3FrameParserConfig {
        H3FrameParserConfig {
            max_headers_frame_bytes: self.max_field_section_size,
            max_control_frame_bytes: DEFAULT_MAX_CONTROL_FRAME_BYTES,
            max_unknown_frame_bytes: self.max_unknown_frame_bytes,
        }
    }
}

/// Refusal returned by outbound HTTP/3 stream operations on [`H3Conn`] / [`H3EndpointCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H3SendError {
    /// Operation is invalid for this [`H3Role`].
    WrongRole,
    /// Connection is closed, draining, or not found.
    ConnectionClosed,
    /// Peer QUIC bidirectional stream concurrency limit exhausted.
    StreamsExhausted,
    /// Local stream tracking storage is full or could not be reserved.
    LocalStreamCapacity,
    /// Target stream does not exist or is closed.
    StreamNotFound(u64),
    /// Target stream cannot accept this operation in its current state.
    InvalidStreamState(u64),
    /// Invalid response status (e.g., `101` or wrong interim/final range).
    InvalidStatus(u16),
}

impl fmt::Display for H3SendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for H3SendError {}

/// Protocol event emitted by [`H3Conn`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum H3Event {
    /// Peer sent its initial validated `SETTINGS` frame on its control stream.
    RemoteSettings(H3Settings),
    /// Server received validated request headers on `stream_id`.
    RequestHeaders { stream_id: u64, head: RequestHead },
    /// Client received an informational `1xx` response head (`status != 101`).
    InterimResponse { stream_id: u64, head: ResponseHead },
    /// Client received final response headers on `stream_id`.
    ResponseHeaders { stream_id: u64, head: ResponseHead },
    /// Received zero-copy `DATA` payload slice on `stream_id`.
    Data { stream_id: u64, data: Piece },
    /// Received validated trailing headers on `stream_id`.
    Trailers {
        stream_id: u64,
        trailers: HeaderList,
    },
    /// Remote half of `stream_id` finished cleanly (QUIC FIN after valid framing and
    /// `content-length` verification).
    StreamFinished { stream_id: u64 },
    /// Peer sent `STOP_SENDING` for `stream_id`: local send half has been stopped, while the
    /// receive half remains open so the peer's response (for example `413`) can still arrive.
    SendStopped {
        stream_id: u64,
        error: ProtocolError,
        raw_code: u64,
    },
    /// Stream was reset or rejected. `guaranteed_unprocessed` is `true` when caused by inclusive
    /// HTTP/3 `GOAWAY` (`stream_id >= goaway_id`) or `H3_REQUEST_REJECTED`.
    StreamReset {
        stream_id: u64,
        error: ProtocolError,
        raw_code: u64,
        guaranteed_unprocessed: bool,
    },
    /// Peer sent `GOAWAY(id)` (RFC 9114 section 5.2: streams `>= id` are unprocessed).
    GoAway { id: u64 },
    /// Connection closed due to an HTTP/3 or QPACK protocol error.
    ConnectionClosed { error: ProtocolError, raw_code: u64 },
}

// ============================================================================
// Sans-IO H3Conn Layered Over quinn_proto::Connection
// ============================================================================

#[derive(Debug)]
struct PendingUniStream {
    decoder: VarIntDecoder,
}

#[derive(Debug)]
struct H3Stream {
    stream_id: StreamId,
    recv_parser: H3FrameParser,
    recv_credit_bytes: usize,
    recv_finished: bool,
    final_head_received: bool,
    trailers_received: bool,
    remaining_content_length: Option<u64>,
    received_body_bytes: u64,
    is_head_request: bool,
    no_body_expected: bool,
    is_early_data: bool,
    interim_responses_seen: usize,
    local_head_sent: bool,
    local_end_stream_queued: bool,
    local_finished: bool,
    outbound: PieceChain,
    outbound_consumed: u64,
    blocked_header_block: Option<Piece>,
    blocked_required_ic: u64,
    blocked_link: ListLink,
}

impl H3Stream {
    fn new(
        stream_id: StreamId,
        parser_cfg: H3FrameParserConfig,
        recv_credit_bytes: usize,
        is_head_request: bool,
        is_early_data: bool,
    ) -> Self {
        Self {
            stream_id,
            recv_parser: H3FrameParser::new(parser_cfg).expect("validated config"),
            recv_credit_bytes,
            recv_finished: false,
            final_head_received: false,
            trailers_received: false,
            remaining_content_length: None,
            received_body_bytes: 0,
            is_head_request,
            no_body_expected: is_head_request,
            is_early_data,
            interim_responses_seen: 0,
            local_head_sent: false,
            local_end_stream_queued: false,
            local_finished: false,
            outbound: PieceChain::empty(),
            outbound_consumed: 0,
            blocked_header_block: None,
            blocked_required_ic: 0,
            blocked_link: ListLink::new(),
        }
    }

    #[inline]
    fn is_fully_closed(&self) -> bool {
        self.recv_finished && self.local_finished
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum H3GoAwayPhase {
    None,
    Phase1Sent,
    Phase2FinalSent { reject_ge_id: u64 },
}

/// Sans-IO HTTP/3 protocol state machine driven over a [`quinn_proto::Connection`].
#[derive(Debug)]
pub struct H3Conn {
    role: H3Role,
    config: H3Config,
    frame_enc: H3FrameEncoder,
    qpack_enc: QpackEncoder,
    qpack_dec: QpackDecoder,
    raw_headers_scratch: Vec<QpackRawHeader>,
    qpack_enc_stream_scratch: Vec<u8>,
    qpack_dec_stream_scratch: Vec<u8>,

    // Local critical unidirectional streams.
    local_control: Option<StreamId>,
    local_control_out: PieceChain,
    local_qpack_enc: Option<StreamId>,
    local_qpack_enc_out: PieceChain,
    local_qpack_dec: Option<StreamId>,
    local_qpack_dec_out: PieceChain,

    // Peer unidirectional streams.
    peer_uni_pending: HashMap<StreamId, PendingUniStream>,
    peer_control: Option<StreamId>,
    peer_control_parser: H3FrameParser,
    peer_settings_received: bool,
    peer_settings: H3Settings,
    peer_qpack_enc: Option<StreamId>,
    peer_qpack_dec: Option<StreamId>,

    // Bidirectional HTTP/3 request/response streams.
    streams: Slab<H3Stream>,
    stream_map: HashMap<u64, usize>,
    blocked_streams: ListHead,

    // Inclusive GOAWAY tracking.
    highest_accepted_client_bidi: Option<u64>,
    goaway_phase: H3GoAwayPhase,
    peer_goaway_id: Option<u64>,
    closed_error: Option<H3ErrorCode>,
    // HTTP stream state can retire before QUIC acknowledges the response FIN.
    unacked_responses: HashSet<StreamId>,
    close_after_responses: bool,
}

impl H3Conn {
    /// Creates a new HTTP/3 state machine after validating `config`.
    pub fn new(role: H3Role, config: H3Config) -> Result<Self, H3ConfigError> {
        config.validate()?;
        let mut streams = Slab::new();
        let mut stream_map = HashMap::new();
        let mut unacked_responses = HashSet::new();
        if let Some(limit) = config.max_tracked_streams {
            streams
                .reserve(limit)
                .map_err(|_| H3ConfigError::StreamCapacity(limit))?;
            if role == H3Role::Server {
                unacked_responses
                    .try_reserve(limit)
                    .map_err(|_| H3ConfigError::StreamCapacity(limit))?;
            }
            // Leave room to recycle deleted buckets without growing a bounded index.
            stream_map
                .try_reserve(
                    limit
                        .checked_mul(2)
                        .ok_or(H3ConfigError::StreamCapacity(limit))?,
                )
                .map_err(|_| H3ConfigError::StreamCapacity(limit))?;
        }
        let peer_control_parser = H3FrameParser::new(config.frame_parser_config())
            .expect("validated H3Config yields valid parser config");
        Ok(Self {
            role,
            frame_enc: H3FrameEncoder::new(),
            qpack_enc: QpackEncoder::new(config.qpack_max_table_capacity),
            qpack_dec: QpackDecoder::new(config.qpack_config()),
            raw_headers_scratch: Vec::with_capacity(32),
            qpack_enc_stream_scratch: Vec::new(),
            qpack_dec_stream_scratch: Vec::new(),
            local_control: None,
            local_control_out: PieceChain::empty(),
            local_qpack_enc: None,
            local_qpack_enc_out: PieceChain::empty(),
            local_qpack_dec: None,
            local_qpack_dec_out: PieceChain::empty(),
            peer_uni_pending: HashMap::new(),
            peer_control: None,
            peer_control_parser,
            peer_settings_received: false,
            peer_settings: H3Settings::default(),
            peer_qpack_enc: None,
            peer_qpack_dec: None,
            streams,
            stream_map,
            blocked_streams: ListHead::new(),
            highest_accepted_client_bidi: None,
            goaway_phase: H3GoAwayPhase::None,
            peer_goaway_id: None,
            closed_error: None,
            unacked_responses,
            close_after_responses: false,
            config,
        })
    }

    /// Returns this connection's [`H3Role`].
    #[inline]
    pub const fn role(&self) -> H3Role {
        self.role
    }

    /// Returns `true` when the peer's opening `SETTINGS` frame has been received and validated.
    #[inline]
    pub const fn peer_settings_received(&self) -> bool {
        self.peer_settings_received
    }

    /// Returns the peer's validated [`H3Settings`].
    #[inline]
    pub const fn peer_settings(&self) -> H3Settings {
        self.peer_settings
    }

    /// Returns the number of active bidirectional HTTP/3 streams.
    #[inline]
    pub fn active_stream_count(&self) -> usize {
        self.streams.len()
    }

    /// Returns the peer's most recent `GOAWAY` stream ID, if received.
    #[inline]
    pub const fn peer_goaway_id(&self) -> Option<u64> {
        self.peer_goaway_id
    }

    /// Returns `true` if this HTTP/3 connection has closed due to a protocol error.
    #[inline]
    pub const fn is_closed(&self) -> bool {
        self.closed_error.is_some()
    }

    /// Ensures the three local critical unidirectional streams (`Control` + `SETTINGS`,
    /// `QPACK Encoder`, `QPACK Decoder`) are opened once QUIC permits unidirectional streams.
    pub fn ensure_critical_streams(&mut self, quic: &mut QuinnConnection) {
        if self.closed_error.is_some() || quic.is_closed() {
            return;
        }
        if self.local_control.is_none()
            && let Some(id) = quic.streams().open(Dir::Uni)
        {
            self.local_control = Some(id);
            let _ = self.frame_enc.encode_uni_stream_type(
                H3UniStreamType::Control as u64,
                &mut self.local_control_out,
            );
            let settings = self.config.local_settings();
            let _ = self
                .frame_enc
                .encode_settings(&settings, &mut self.local_control_out);
        }
        if self.local_qpack_enc.is_none()
            && let Some(id) = quic.streams().open(Dir::Uni)
        {
            self.local_qpack_enc = Some(id);
            let _ = self.frame_enc.encode_uni_stream_type(
                H3UniStreamType::QpackEncoder as u64,
                &mut self.local_qpack_enc_out,
            );
        }
        if self.local_qpack_dec.is_none()
            && let Some(id) = quic.streams().open(Dir::Uni)
        {
            self.local_qpack_dec = Some(id);
            let _ = self.frame_enc.encode_uni_stream_type(
                H3UniStreamType::QpackDecoder as u64,
                &mut self.local_qpack_dec_out,
            );
        }
        self.flush_critical_streams(quic);
    }

    /// Client-only: opens a new bidirectional HTTP/3 request stream and queues encoded `HEADERS`.
    pub fn open_request(
        &mut self,
        quic: &mut QuinnConnection,
        head: &RequestHead,
        end_stream: bool,
    ) -> Result<u64, H3SendError> {
        if self.role != H3Role::Client {
            return Err(H3SendError::WrongRole);
        }
        if self.closed_error.is_some()
            || quic.is_closed()
            || self.peer_goaway_id.is_some()
            || !matches!(self.goaway_phase, H3GoAwayPhase::None)
        {
            return Err(H3SendError::ConnectionClosed);
        }
        if quic.is_handshaking()
            && (!self.config.enable_0rtt
                || !matches!(head.method, Method::Get | Method::Head | Method::Options))
        {
            return Err(H3SendError::InvalidStreamState(0));
        }
        if !self.reserve_stream_slot() {
            return Err(H3SendError::LocalStreamCapacity);
        }

        self.ensure_critical_streams(quic);
        let id = quic
            .streams()
            .open(Dir::Bi)
            .ok_or(H3SendError::StreamsExhausted)?;

        self.qpack_enc_stream_scratch.clear();
        let header_block =
            self.qpack_enc
                .encode_request(id.into(), head, &mut self.qpack_enc_stream_scratch);
        self.push_qpack_encoder_bytes();

        let is_head = head.method.as_str() == "HEAD";
        let mut stream = H3Stream::new(
            id,
            self.config.frame_parser_config(),
            self.config.initial_stream_recv_credit_bytes,
            is_head,
            false,
        );
        stream.local_head_sent = true;
        stream.local_end_stream_queued = end_stream;
        let _ = self
            .frame_enc
            .encode_headers(header_block, &mut stream.outbound);

        let Ok(slot) = self.streams.insert(stream) else {
            self.reject_request_stream(quic, id);
            return Err(H3SendError::LocalStreamCapacity);
        };
        self.stream_map.insert(id.into(), slot);
        self.flush_critical_streams(quic);
        self.flush_bidi_stream(quic, id);
        Ok(id.into())
    }

    fn reserve_stream_slot(&mut self) -> bool {
        let slab_has_space = self.streams.len() < self.streams.capacity();
        if !slab_has_space && self.config.max_tracked_streams.is_some() {
            return false;
        }
        self.stream_map.try_reserve(1).is_ok()
            && (slab_has_space || self.streams.reserve(1).is_ok())
    }

    fn reject_request_stream(&mut self, quic: &mut QuinnConnection, id: StreamId) {
        let code = H3ErrorCode::RequestRejected.to_varint();
        let _ = quic.send_stream(id).reset(code);
        let _ = quic.recv_stream(id).stop(code);
        self.emit_qpack_stream_cancellation(quic, id.into());
    }

    /// Server-only: queues an informational `1xx` (`status != 101`) response head on `stream_id`.
    pub fn send_interim_response(
        &mut self,
        quic: &mut QuinnConnection,
        stream_id: u64,
        head: &ResponseHead,
    ) -> Result<(), H3SendError> {
        if self.role != H3Role::Server {
            return Err(H3SendError::WrongRole);
        }
        if self.closed_error.is_some() || quic.is_closed() {
            return Err(H3SendError::ConnectionClosed);
        }
        if !(100..200).contains(&head.status) || head.status == 101 {
            return Err(H3SendError::InvalidStatus(head.status));
        }
        let &slot = self
            .stream_map
            .get(&stream_id)
            .ok_or(H3SendError::StreamNotFound(stream_id))?;
        let sid = {
            let stream = self
                .streams
                .get(slot)
                .ok_or(H3SendError::StreamNotFound(stream_id))?;
            if stream.local_head_sent {
                return Err(H3SendError::InvalidStreamState(stream_id));
            }
            stream.stream_id
        };

        self.qpack_enc_stream_scratch.clear();
        let block =
            self.qpack_enc
                .encode_response(stream_id, head, &mut self.qpack_enc_stream_scratch);
        self.push_qpack_encoder_bytes();

        let stream = self.streams.get_mut(slot).expect("slot exists");
        let _ = self.frame_enc.encode_headers(block, &mut stream.outbound);
        self.flush_critical_streams(quic);
        self.flush_bidi_stream(quic, sid);
        Ok(())
    }

    /// Server-only: queues a final (`200..600`) response head on `stream_id`.
    pub fn send_response(
        &mut self,
        quic: &mut QuinnConnection,
        stream_id: u64,
        head: &ResponseHead,
        end_stream: bool,
    ) -> Result<(), H3SendError> {
        if self.role != H3Role::Server {
            return Err(H3SendError::WrongRole);
        }
        if self.closed_error.is_some() || quic.is_closed() {
            return Err(H3SendError::ConnectionClosed);
        }
        if !(200..600).contains(&head.status) {
            return Err(H3SendError::InvalidStatus(head.status));
        }
        let &slot = self
            .stream_map
            .get(&stream_id)
            .ok_or(H3SendError::StreamNotFound(stream_id))?;
        let (sid, effective_end) = {
            let stream = self.streams.get(slot).expect("slot exists");
            if stream.local_head_sent {
                return Err(H3SendError::InvalidStreamState(stream_id));
            }
            (
                stream.stream_id,
                end_stream || stream.is_head_request || status_has_no_body(head.status),
            )
        };

        self.qpack_enc_stream_scratch.clear();
        let block =
            self.qpack_enc
                .encode_response(stream_id, head, &mut self.qpack_enc_stream_scratch);
        self.push_qpack_encoder_bytes();

        let stream = self.streams.get_mut(slot).expect("slot exists");
        stream.local_head_sent = true;
        stream.local_end_stream_queued = effective_end;
        let _ = self.frame_enc.encode_headers(block, &mut stream.outbound);
        self.flush_critical_streams(quic);
        self.flush_bidi_stream(quic, sid);
        Ok(())
    }

    /// Returns the monotonic end offset of bytes queued onto `stream_id`'s HTTP/3 outbound buffer,
    /// or `None` if the stream is not active.
    #[inline]
    pub fn stream_outbound_end(&self, stream_id: u64) -> Option<u64> {
        let &slot = self.stream_map.get(&stream_id)?;
        self.streams.get(slot).map(|s| {
            s.outbound_consumed
                .saturating_add(s.outbound.len_bytes() as u64)
        })
    }

    /// Returns the monotonic count of bytes already handed off from `stream_id`'s HTTP/3 outbound
    /// buffer into the QUIC send stream, or `None` if the stream is not active.
    #[inline]
    pub fn stream_outbound_consumed(&self, stream_id: u64) -> Option<u64> {
        let &slot = self.stream_map.get(&stream_id)?;
        self.streams.get(slot).map(|s| s.outbound_consumed)
    }

    /// Queues zero-copy outbound `DATA` payload pieces and optional `end_stream` on `stream_id`.
    pub fn send_data(
        &mut self,
        quic: &mut QuinnConnection,
        stream_id: u64,
        data: PieceChain,
        end_stream: bool,
    ) -> Result<(), H3SendError> {
        if self.closed_error.is_some() || quic.is_closed() {
            return Err(H3SendError::ConnectionClosed);
        }
        let &slot = self
            .stream_map
            .get(&stream_id)
            .ok_or(H3SendError::StreamNotFound(stream_id))?;
        let stream = self.streams.get_mut(slot).expect("slot exists");
        if !stream.local_head_sent || stream.local_end_stream_queued {
            return Err(H3SendError::InvalidStreamState(stream_id));
        }
        let sid = stream.stream_id;
        if !data.is_empty() {
            let _ = self.frame_enc.encode_data(data, &mut stream.outbound);
        }
        if end_stream {
            stream.local_end_stream_queued = true;
        }
        self.flush_bidi_stream(quic, sid);
        Ok(())
    }

    /// Queues outbound trailing headers (and finishes the local send stream) on `stream_id`.
    pub fn send_trailers(
        &mut self,
        quic: &mut QuinnConnection,
        stream_id: u64,
        trailers: &HeaderList,
    ) -> Result<(), H3SendError> {
        if self.closed_error.is_some() || quic.is_closed() {
            return Err(H3SendError::ConnectionClosed);
        }
        let &slot = self
            .stream_map
            .get(&stream_id)
            .ok_or(H3SendError::StreamNotFound(stream_id))?;
        let sid = {
            let stream = self
                .streams
                .get(slot)
                .ok_or(H3SendError::StreamNotFound(stream_id))?;
            if !stream.local_head_sent || stream.local_end_stream_queued {
                return Err(H3SendError::InvalidStreamState(stream_id));
            }
            stream.stream_id
        };
        self.qpack_enc_stream_scratch.clear();
        let block =
            self.qpack_enc
                .encode_trailers(stream_id, trailers, &mut self.qpack_enc_stream_scratch);
        self.push_qpack_encoder_bytes();

        let stream = self.streams.get_mut(slot).expect("slot exists");
        let _ = self.frame_enc.encode_headers(block, &mut stream.outbound);
        stream.local_end_stream_queued = true;
        self.flush_critical_streams(quic);
        self.flush_bidi_stream(quic, sid);
        Ok(())
    }

    /// Locally resets both halves of an active HTTP/3 request stream (`RESET_STREAM` +
    /// `STOP_SENDING`) with `code` and removes it from the connection stream table.
    pub fn reset_stream(
        &mut self,
        quic: &mut QuinnConnection,
        stream_id: u64,
        code: H3ErrorCode,
    ) -> Result<(), H3SendError> {
        if self.closed_error.is_some() {
            return Err(H3SendError::ConnectionClosed);
        }
        let slot = *self
            .stream_map
            .get(&stream_id)
            .ok_or(H3SendError::StreamNotFound(stream_id))?;
        let (id, recv_finished) = self
            .streams
            .get(slot)
            .map(|s| (s.stream_id, s.recv_finished))
            .ok_or(H3SendError::StreamNotFound(stream_id))?;
        let varint = code.to_varint();
        self.unacked_responses.remove(&id);
        let _ = quic.send_stream(id).reset(varint);
        let _ = quic.recv_stream(id).stop(varint);
        if !recv_finished {
            self.emit_qpack_stream_cancellation(quic, stream_id);
        }
        self.remove_stream(id);
        Ok(())
    }

    /// Stops the inbound receive half of an active HTTP/3 request stream with `STOP_SENDING(code)`
    /// (RFC 9114 section 4.1) while leaving any outbound response `FIN` intact.
    pub fn stop_recv(
        &mut self,
        quic: &mut QuinnConnection,
        stream_id: u64,
        code: H3ErrorCode,
    ) -> Result<(), H3SendError> {
        if self.closed_error.is_some() {
            return Err(H3SendError::ConnectionClosed);
        }
        let Some(&slot) = self.stream_map.get(&stream_id) else {
            return Ok(());
        };
        let (id, fully_closed) = {
            let s = self
                .streams
                .get_mut(slot)
                .ok_or(H3SendError::StreamNotFound(stream_id))?;
            if s.recv_finished {
                return Ok(());
            }
            s.recv_finished = true;
            s.blocked_header_block = None;
            s.blocked_required_ic = 0;
            (s.stream_id, s.is_fully_closed())
        };
        self.blocked_streams
            .unlink(&mut self.streams, slot, |s| &mut s.blocked_link);
        let _ = quic.recv_stream(id).stop(code.to_varint());
        self.emit_qpack_stream_cancellation(quic, stream_id);
        if fully_closed {
            self.remove_stream(id);
        }
        Ok(())
    }

    /// Returns the IDs of all currently active HTTP/3 request streams on this connection.
    pub fn active_stream_ids(&self) -> Vec<u64> {
        self.stream_map.keys().copied().collect()
    }

    /// Replenishes demand-driven read credit for `stream_id` and immediately resumes reading from
    /// `quinn_proto::RecvStream` (emitting `MAX_STREAM_DATA` only as bytes are actually read).
    pub fn credit_stream_recv(
        &mut self,
        quic: &mut QuinnConnection,
        stream_id: u64,
        bytes: usize,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        if bytes == 0 || self.closed_error.is_some() {
            return;
        }
        let Some(&slot) = self.stream_map.get(&stream_id) else {
            return;
        };
        let Some(stream) = self.streams.get_mut(slot) else {
            return;
        };
        stream.recv_credit_bytes = stream.recv_credit_bytes.saturating_add(bytes);
        let sid = stream.stream_id;
        self.read_bidi_stream(quic, sid, now, events);
    }

    /// Initiates Phase 1 of RFC 9114 section 5.2 two-phase graceful `GOAWAY` (`>=` semantics).
    ///
    /// Server sends `GOAWAY(MAX_CLIENT_BIDI_STREAM_ID)` (idempotent). Follow with
    /// [`finalize_graceful_shutdown`](Self::finalize_graceful_shutdown) to freeze the final
    /// `GOAWAY(next_unaccepted_id)` boundary.
    pub fn start_graceful_shutdown(&mut self, quic: &mut QuinnConnection) {
        if self.closed_error.is_some() || !matches!(self.goaway_phase, H3GoAwayPhase::None) {
            return;
        }
        self.ensure_critical_streams(quic);
        let phase1_id = match self.role {
            H3Role::Server => MAX_CLIENT_BIDI_STREAM_ID,
            H3Role::Client => 0,
        };
        let _ = self
            .frame_enc
            .encode_goaway(phase1_id, &mut self.local_control_out);
        self.goaway_phase = H3GoAwayPhase::Phase1Sent;
        self.flush_critical_streams(quic);
    }

    /// Completes Phase 2 of graceful `GOAWAY`: sends the final `GOAWAY(reject_ge_id)` and rejects
    /// all subsequent client streams with `stream_id >= reject_ge_id` using `H3_REQUEST_REJECTED`.
    pub fn finalize_graceful_shutdown(&mut self, quic: &mut QuinnConnection) -> u64 {
        if let H3GoAwayPhase::Phase2FinalSent { reject_ge_id } = self.goaway_phase {
            return reject_ge_id;
        }
        self.ensure_critical_streams(quic);
        let reject_ge_id = match self.role {
            H3Role::Server => match self.highest_accepted_client_bidi {
                Some(hi) => hi.saturating_add(4),
                None => 0,
            },
            H3Role::Client => 0,
        };
        let _ = self
            .frame_enc
            .encode_goaway(reject_ge_id, &mut self.local_control_out);
        self.goaway_phase = H3GoAwayPhase::Phase2FinalSent { reject_ge_id };
        self.flush_critical_streams(quic);
        reject_ge_id
    }

    /// Processes a [`quinn_proto::StreamEvent`] on `quic` and appends resulting [`H3Event`]s.
    pub fn handle_stream_event(
        &mut self,
        quic: &mut QuinnConnection,
        event: StreamEvent,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        if self.closed_error.is_some() {
            return;
        }
        match event {
            StreamEvent::Opened { dir: Dir::Uni } => {
                while let Some(id) = quic.streams().accept(Dir::Uni) {
                    self.peer_uni_pending.insert(
                        id,
                        PendingUniStream {
                            decoder: VarIntDecoder::new(),
                        },
                    );
                    self.read_uni_stream(quic, id, now, events);
                    if self.closed_error.is_some() {
                        return;
                    }
                }
            }
            StreamEvent::Opened { dir: Dir::Bi } => {
                while let Some(id) = quic.streams().accept(Dir::Bi) {
                    if self.role == H3Role::Client {
                        // RFC 9114 s6.1: servers MUST NOT initiate bidirectional streams.
                        self.close_with_error(quic, now, H3ErrorCode::StreamCreationError, events);
                        return;
                    }
                    let raw_id: u64 = id.into();
                    if matches!(self.goaway_phase, H3GoAwayPhase::Phase2FinalSent { reject_ge_id } if raw_id >= reject_ge_id)
                        || !self.reserve_stream_slot()
                    {
                        self.reject_request_stream(quic, id);
                        continue;
                    }
                    let is_early_data = quic.is_handshaking();
                    let stream = H3Stream::new(
                        id,
                        self.config.frame_parser_config(),
                        self.config.initial_stream_recv_credit_bytes,
                        false,
                        is_early_data,
                    );
                    let Ok(slot) = self.streams.insert(stream) else {
                        self.reject_request_stream(quic, id);
                        continue;
                    };
                    self.highest_accepted_client_bidi = Some(
                        self.highest_accepted_client_bidi
                            .map_or(raw_id, |prev| prev.max(raw_id)),
                    );
                    self.stream_map.insert(id.into(), slot);
                    self.read_bidi_stream(quic, id, now, events);
                    if self.closed_error.is_some() {
                        return;
                    }
                }
            }
            StreamEvent::Readable { id } => {
                if id.dir() == Dir::Uni {
                    self.read_uni_stream(quic, id, now, events);
                } else {
                    self.read_bidi_stream(quic, id, now, events);
                }
            }
            StreamEvent::Writable { id } => {
                if id.dir() == Dir::Uni {
                    self.flush_critical_streams(quic);
                } else {
                    self.flush_bidi_stream(quic, id);
                }
            }
            StreamEvent::Stopped { id, error_code } => {
                self.unacked_responses.remove(&id);
                if self.is_local_critical_stream(id) {
                    self.close_with_error(quic, now, H3ErrorCode::ClosedCriticalStream, events);
                    return;
                }
                // RFC 9114 s4.1: STOP_SENDING stops only our local send half; keep the receive
                // half open so an early server response (e.g. 413 with H3_NO_ERROR) can still be
                // received cleanly.
                if let Some(&slot) = self.stream_map.get(&u64::from(id)) {
                    let raw_code = error_code.into_inner();
                    let err = ProtocolError::from_h3_code(raw_code)
                        .unwrap_or(ProtocolError::ProtocolViolation);
                    let fully_closed = {
                        let stream = self.streams.get_mut(slot).expect("slot exists");
                        stream.outbound = PieceChain::empty();
                        stream.local_end_stream_queued = true;
                        stream.local_finished = true;
                        stream.is_fully_closed()
                    };
                    let _ = quic.send_stream(id).reset(error_code);
                    if fully_closed {
                        self.remove_stream(id);
                    }
                    events.push(H3Event::SendStopped {
                        stream_id: id.into(),
                        error: err,
                        raw_code,
                    });
                }
            }
            StreamEvent::Finished { id } => {
                self.unacked_responses.remove(&id);
                self.ensure_critical_streams(quic);
            }
            StreamEvent::Available { .. } => {
                self.ensure_critical_streams(quic);
            }
        }
    }

    // ------------------------------------------------------------------------
    // Internal uni-stream & critical-stream processing
    // ------------------------------------------------------------------------

    #[inline]
    fn is_local_critical_stream(&self, id: StreamId) -> bool {
        self.local_control == Some(id)
            || self.local_qpack_enc == Some(id)
            || self.local_qpack_dec == Some(id)
    }

    fn read_uni_stream(
        &mut self,
        quic: &mut QuinnConnection,
        id: StreamId,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        if self.peer_uni_pending.contains_key(&id) {
            let mut decoded_type: Option<u64> = None;
            let mut leftover = Vec::new();
            let mut stream_closed = false;

            {
                let mut rs = quic.recv_stream(id);
                let Ok(mut chunks) = rs.read(true) else {
                    return;
                };
                let pending = self
                    .peer_uni_pending
                    .get_mut(&id)
                    .expect("checked contains_key");
                loop {
                    match chunks.next(4096) {
                        Ok(Some(chunk)) => {
                            let bytes = chunk.bytes.as_ref();
                            let mut idx = 0usize;
                            while idx < bytes.len() && decoded_type.is_none() {
                                if let Some(ty) = pending.decoder.feed_byte(bytes[idx]) {
                                    decoded_type = Some(ty);
                                }
                                idx += 1;
                            }
                            if decoded_type.is_some() {
                                if idx < bytes.len() {
                                    leftover.extend_from_slice(&bytes[idx..]);
                                }
                                break;
                            }
                        }
                        Ok(None) => {
                            stream_closed = true;
                            break;
                        }
                        Err(ReadError::Blocked) => break,
                        Err(ReadError::Reset(_)) => {
                            stream_closed = true;
                            break;
                        }
                    }
                }
            }

            let Some(ty) = decoded_type else {
                if stream_closed {
                    self.peer_uni_pending.remove(&id);
                }
                return;
            };
            self.peer_uni_pending.remove(&id);

            match H3UniStreamType::from_u64(ty) {
                Some(H3UniStreamType::Control) => {
                    if self.peer_control.is_some() {
                        self.close_with_error(quic, now, H3ErrorCode::StreamCreationError, events);
                        return;
                    }
                    self.peer_control = Some(id);
                    if !leftover.is_empty() {
                        self.peer_control_parser.push(Piece::from(leftover));
                        self.drain_control_parser(quic, now, events);
                        if self.closed_error.is_some() {
                            return;
                        }
                    }
                    if stream_closed {
                        self.close_with_error(quic, now, H3ErrorCode::ClosedCriticalStream, events);
                        return;
                    }
                }
                Some(H3UniStreamType::QpackEncoder) => {
                    if self.peer_qpack_enc.is_some() {
                        self.close_with_error(quic, now, H3ErrorCode::StreamCreationError, events);
                        return;
                    }
                    self.peer_qpack_enc = Some(id);
                    if !leftover.is_empty() {
                        self.feed_qpack_encoder_bytes(quic, &leftover, now, events);
                        if self.closed_error.is_some() {
                            return;
                        }
                    }
                    if stream_closed {
                        self.close_with_error(quic, now, H3ErrorCode::ClosedCriticalStream, events);
                        return;
                    }
                }
                Some(H3UniStreamType::QpackDecoder) => {
                    if self.peer_qpack_dec.is_some() {
                        self.close_with_error(quic, now, H3ErrorCode::StreamCreationError, events);
                        return;
                    }
                    self.peer_qpack_dec = Some(id);
                    if !leftover.is_empty()
                        && self.qpack_enc.feed_decoder_stream(&leftover).is_err()
                    {
                        self.close_with_error(
                            quic,
                            now,
                            H3ErrorCode::QpackDecoderStreamError,
                            events,
                        );
                        return;
                    }
                    if stream_closed {
                        self.close_with_error(quic, now, H3ErrorCode::ClosedCriticalStream, events);
                        return;
                    }
                }
                Some(H3UniStreamType::Push) => {
                    let code = if self.role == H3Role::Server {
                        H3ErrorCode::StreamCreationError
                    } else {
                        H3ErrorCode::IdError
                    };
                    self.close_with_error(quic, now, code, events);
                    return;
                }
                None => {
                    // RFC 9114 s6.2.3: unknown / GREASE uni streams are aborted via STOP_SENDING
                    // without closing the connection.
                    let _ = quic
                        .recv_stream(id)
                        .stop(H3ErrorCode::StreamCreationError.to_varint());
                    return;
                }
            }
        }

        // Continue draining known critical uni stream.
        if self.peer_control == Some(id) {
            let mut closed_critical = false;
            loop {
                let next_chunk = {
                    let mut rs = quic.recv_stream(id);
                    let Ok(mut chunks) = rs.read(true) else {
                        break;
                    };
                    chunks.next(16_384)
                };
                match next_chunk {
                    Ok(Some(chunk)) => {
                        self.peer_control_parser
                            .push(Piece::from_bytes(chunk.bytes));
                        self.drain_control_parser(quic, now, events);
                        if self.closed_error.is_some() {
                            return;
                        }
                    }
                    Ok(None) | Err(ReadError::Reset(_)) => {
                        closed_critical = true;
                        break;
                    }
                    Err(ReadError::Blocked) => break,
                }
            }
            if closed_critical {
                self.close_with_error(quic, now, H3ErrorCode::ClosedCriticalStream, events);
            }
        } else if self.peer_qpack_enc == Some(id) {
            let mut closed_critical = false;
            loop {
                let next_chunk = {
                    let mut rs = quic.recv_stream(id);
                    let Ok(mut chunks) = rs.read(true) else {
                        break;
                    };
                    chunks.next(16_384)
                };
                match next_chunk {
                    Ok(Some(chunk)) => {
                        self.feed_qpack_encoder_bytes(quic, chunk.bytes.as_ref(), now, events);
                        if self.closed_error.is_some() {
                            return;
                        }
                    }
                    Ok(None) | Err(ReadError::Reset(_)) => {
                        closed_critical = true;
                        break;
                    }
                    Err(ReadError::Blocked) => break,
                }
            }
            if closed_critical {
                self.close_with_error(quic, now, H3ErrorCode::ClosedCriticalStream, events);
            }
        } else if self.peer_qpack_dec == Some(id) {
            let mut closed_critical = false;
            loop {
                let next_chunk = {
                    let mut rs = quic.recv_stream(id);
                    let Ok(mut chunks) = rs.read(true) else {
                        break;
                    };
                    chunks.next(16_384)
                };
                match next_chunk {
                    Ok(Some(chunk)) => {
                        if self
                            .qpack_enc
                            .feed_decoder_stream(chunk.bytes.as_ref())
                            .is_err()
                        {
                            self.close_with_error(
                                quic,
                                now,
                                H3ErrorCode::QpackDecoderStreamError,
                                events,
                            );
                            return;
                        }
                    }
                    Ok(None) | Err(ReadError::Reset(_)) => {
                        closed_critical = true;
                        break;
                    }
                    Err(ReadError::Blocked) => break,
                }
            }
            if closed_critical {
                self.close_with_error(quic, now, H3ErrorCode::ClosedCriticalStream, events);
            }
        }
    }

    fn drain_control_parser(
        &mut self,
        quic: &mut QuinnConnection,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        loop {
            let frame = match self.peer_control_parser.next_frame() {
                Ok(Some(f)) => f,
                Ok(None) => return,
                Err(err) => {
                    self.close_with_error(quic, now, err.code, events);
                    return;
                }
            };

            if !self.peer_settings_received {
                match frame {
                    H3Frame::Settings(settings) => {
                        self.peer_settings_received = true;
                        self.peer_settings = settings;
                        self.qpack_enc_stream_scratch.clear();
                        self.qpack_enc.set_peer_settings(
                            settings.qpack_max_table_capacity as usize,
                            settings.qpack_blocked_streams as usize,
                            &mut self.qpack_enc_stream_scratch,
                        );
                        self.push_qpack_encoder_bytes();
                        self.flush_critical_streams(quic);
                        events.push(H3Event::RemoteSettings(settings));
                        continue;
                    }
                    _ => {
                        self.close_with_error(quic, now, H3ErrorCode::MissingSettings, events);
                        return;
                    }
                }
            }

            match frame {
                H3Frame::Settings(_)
                | H3Frame::Data { .. }
                | H3Frame::Headers(_)
                | H3Frame::PushPromise { .. } => {
                    self.close_with_error(quic, now, H3ErrorCode::FrameUnexpected, events);
                    return;
                }
                H3Frame::GoAway(id) => {
                    if self.role == H3Role::Client && !id.is_multiple_of(4) {
                        self.close_with_error(quic, now, H3ErrorCode::IdError, events);
                        return;
                    }
                    if let Some(prev) = self.peer_goaway_id
                        && id > prev
                    {
                        self.close_with_error(quic, now, H3ErrorCode::IdError, events);
                        return;
                    }
                    self.peer_goaway_id = Some(id);
                    if self.role == H3Role::Client {
                        let aborted: Vec<(StreamId, bool)> = self
                            .streams
                            .iter()
                            .filter(|(_, s)| u64::from(s.stream_id) >= id)
                            .map(|(_, s)| (s.stream_id, s.recv_finished))
                            .collect();
                        let cancel_code = H3ErrorCode::RequestCanceled.to_varint();
                        for (sid, recv_finished) in aborted {
                            let _ = quic.send_stream(sid).reset(cancel_code);
                            let _ = quic.recv_stream(sid).stop(cancel_code);
                            if !recv_finished {
                                self.emit_qpack_stream_cancellation(quic, sid.into());
                            }
                            self.remove_stream(sid);
                            events.push(H3Event::StreamReset {
                                stream_id: sid.into(),
                                error: ProtocolError::RefusedStream,
                                raw_code: H3ErrorCode::RequestRejected as u64,
                                guaranteed_unprocessed: true,
                            });
                        }
                    }
                    events.push(H3Event::GoAway { id });
                }
                H3Frame::MaxPushId(_) => {
                    if self.role == H3Role::Client {
                        self.close_with_error(quic, now, H3ErrorCode::FrameUnexpected, events);
                        return;
                    }
                }
                H3Frame::CancelPush(_) | H3Frame::Unknown { .. } => {}
            }
        }
    }

    fn feed_qpack_encoder_bytes(
        &mut self,
        quic: &mut QuinnConnection,
        bytes: &[u8],
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        self.qpack_dec_stream_scratch.clear();
        if let Err(err) = self
            .qpack_dec
            .feed_encoder_stream(bytes, &mut self.qpack_dec_stream_scratch)
        {
            self.close_with_error(quic, now, err.h3_error_code(), events);
            return;
        }
        self.push_qpack_decoder_bytes();
        self.flush_critical_streams(quic);

        // Unblock any parked streams whose required insert count has now been met.
        let current_ic = self.qpack_dec.insert_count();
        let mut ready_slots = Vec::new();
        for (slot, stream) in self.streams.iter() {
            if stream.blocked_header_block.is_some() && stream.blocked_required_ic <= current_ic {
                ready_slots.push((slot, stream.stream_id));
            }
        }
        for (slot, sid) in ready_slots {
            self.blocked_streams
                .unlink(&mut self.streams, slot, |s| &mut s.blocked_link);
            let block = self
                .streams
                .get_mut(slot)
                .and_then(|s| s.blocked_header_block.take());
            if let Some(b) = block {
                self.process_headers_block(quic, sid, b, now, events);
                if self.closed_error.is_some() {
                    return;
                }
                // Drain any frames already buffered in `recv_parser` behind the blocked HEADERS
                // before reading further QUIC stream chunks or EOF.
                self.drain_bidi_parser(quic, sid, now, events);
                if self.closed_error.is_some() {
                    return;
                }
                self.read_bidi_stream(quic, sid, now, events);
                if self.closed_error.is_some() {
                    return;
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // Internal bidirectional stream processing (demand-driven reading)
    // ------------------------------------------------------------------------

    fn read_bidi_stream(
        &mut self,
        quic: &mut QuinnConnection,
        id: StreamId,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        loop {
            let Some(&slot) = self.stream_map.get(&u64::from(id)) else {
                return;
            };
            let (credit, is_blocked, recv_finished) = {
                let s = self.streams.get(slot).expect("slot exists");
                (
                    s.recv_credit_bytes,
                    s.blocked_header_block.is_some(),
                    s.recv_finished,
                )
            };
            if is_blocked || recv_finished || credit == 0 {
                return;
            }

            let next_chunk = {
                let mut rs = quic.recv_stream(id);
                let Ok(mut chunks) = rs.read(true) else {
                    return;
                };
                chunks.next(credit)
            };

            match next_chunk {
                Ok(Some(chunk)) => {
                    let len = chunk.bytes.len();
                    if let Some(s) = self.streams.get_mut(slot) {
                        s.recv_credit_bytes = s.recv_credit_bytes.saturating_sub(len);
                        s.recv_parser.push(Piece::from_bytes(chunk.bytes));
                    }
                    self.drain_bidi_parser(quic, id, now, events);
                    if self.closed_error.is_some() {
                        return;
                    }
                }
                Ok(None) => {
                    self.handle_bidi_fin(quic, id, now, events);
                    return;
                }
                Err(ReadError::Blocked) => return,
                Err(ReadError::Reset(code)) => {
                    let raw_code = code.into_inner();
                    let err = ProtocolError::from_h3_code(raw_code)
                        .unwrap_or(ProtocolError::ProtocolViolation);
                    let guaranteed_unprocessed = raw_code == H3ErrorCode::RequestRejected as u64;
                    self.emit_qpack_stream_cancellation(quic, id.into());
                    self.remove_stream(id);
                    events.push(H3Event::StreamReset {
                        stream_id: id.into(),
                        error: err,
                        raw_code,
                        guaranteed_unprocessed,
                    });
                    return;
                }
            }
        }
    }

    fn drain_bidi_parser(
        &mut self,
        quic: &mut QuinnConnection,
        id: StreamId,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        loop {
            let Some(&slot) = self.stream_map.get(&u64::from(id)) else {
                return;
            };
            if self
                .streams
                .get(slot)
                .is_none_or(|s| s.blocked_header_block.is_some())
            {
                return;
            }
            let frame = match self
                .streams
                .get_mut(slot)
                .expect("slot exists")
                .recv_parser
                .next_frame()
            {
                Ok(Some(f)) => f,
                Ok(None) => return,
                Err(err) => {
                    self.close_with_error(quic, now, err.code, events);
                    return;
                }
            };

            match frame {
                H3Frame::Headers(block) => {
                    self.process_headers_block(quic, id, block, now, events);
                    if self.closed_error.is_some() {
                        return;
                    }
                }
                H3Frame::Data { data, .. } => {
                    let check = {
                        let s = self.streams.get_mut(slot).expect("slot exists");
                        if !s.final_head_received || s.trailers_received {
                            Err(H3ErrorCode::FrameUnexpected)
                        } else {
                            let next_body = s.received_body_bytes.saturating_add(data.len() as u64);
                            if next_body > self.config.max_body_bytes {
                                Err(H3ErrorCode::ExcessiveLoad)
                            } else if self.role == H3Role::Client
                                && s.no_body_expected
                                && !data.is_empty()
                            {
                                Err(H3ErrorCode::MessageError)
                            } else if let Some(rem) = &mut s.remaining_content_length {
                                let plen = data.len() as u64;
                                if plen > *rem {
                                    Err(H3ErrorCode::MessageError)
                                } else {
                                    *rem -= plen;
                                    s.received_body_bytes = next_body;
                                    Ok(())
                                }
                            } else {
                                s.received_body_bytes = next_body;
                                Ok(())
                            }
                        }
                    };
                    match check {
                        Ok(()) => {
                            if !data.is_empty() {
                                events.push(H3Event::Data {
                                    stream_id: id.into(),
                                    data,
                                });
                            }
                        }
                        Err(H3ErrorCode::FrameUnexpected) => {
                            self.close_with_error(quic, now, H3ErrorCode::FrameUnexpected, events);
                            return;
                        }
                        Err(code) => {
                            self.reset_bidi_stream(quic, id, code, false, events);
                            return;
                        }
                    }
                }
                H3Frame::Settings(_)
                | H3Frame::GoAway(_)
                | H3Frame::CancelPush(_)
                | H3Frame::MaxPushId(_)
                | H3Frame::PushPromise { .. } => {
                    self.close_with_error(quic, now, H3ErrorCode::FrameUnexpected, events);
                    return;
                }
                H3Frame::Unknown { .. } => {}
            }
        }
    }

    fn process_headers_block(
        &mut self,
        quic: &mut QuinnConnection,
        id: StreamId,
        block: Piece,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        let Some(&slot) = self.stream_map.get(&u64::from(id)) else {
            return;
        };
        if self.streams.get(slot).is_some_and(|s| s.trailers_received) {
            self.close_with_error(quic, now, H3ErrorCode::FrameUnexpected, events);
            return;
        }

        self.raw_headers_scratch.clear();
        self.qpack_dec_stream_scratch.clear();
        let blocked_count = self.blocked_streams.len();
        match self.qpack_dec.decode_field_section(
            id.into(),
            block.as_slice(),
            blocked_count,
            &mut self.raw_headers_scratch,
            &mut self.qpack_dec_stream_scratch,
        ) {
            Ok(QpackDecodeStatus::Blocked {
                required_insert_count,
            }) => {
                let s = self.streams.get_mut(slot).expect("slot exists");
                s.blocked_header_block = Some(block);
                s.blocked_required_ic = required_insert_count;
                self.blocked_streams
                    .push_back(&mut self.streams, slot, |s| &mut s.blocked_link);
                return;
            }
            Ok(QpackDecodeStatus::Decoded { .. }) => {
                self.push_qpack_decoder_bytes();
                self.flush_critical_streams(quic);
            }
            Err(err) => {
                self.close_with_error(quic, now, err.h3_error_code(), events);
                return;
            }
        }

        let already_got_final = self
            .streams
            .get(slot)
            .is_some_and(|s| s.final_head_received);
        if already_got_final {
            match validate_trailers(&self.raw_headers_scratch) {
                Ok(trailers) => {
                    if let Some(s) = self.streams.get_mut(slot) {
                        s.trailers_received = true;
                    }
                    events.push(H3Event::Trailers {
                        stream_id: id.into(),
                        trailers,
                    });
                }
                Err(_) => {
                    self.reset_bidi_stream(quic, id, H3ErrorCode::MessageError, false, events);
                }
            }
            return;
        }

        match self.role {
            H3Role::Server => match validate_request_headers(&self.raw_headers_scratch) {
                Ok(mut validated) => {
                    let is_early_data = self.streams.get(slot).is_some_and(|s| s.is_early_data);
                    if is_early_data {
                        if !self.config.enable_0rtt
                            || !matches!(
                                validated.head.method,
                                Method::Get | Method::Head | Method::Options
                            )
                        {
                            self.reset_bidi_stream(
                                quic,
                                id,
                                H3ErrorCode::RequestRejected,
                                true,
                                events,
                            );
                            return;
                        }
                        validated.head.early_data = true;
                    }
                    let is_head = validated.head.method.as_str() == "HEAD";
                    let s = self.streams.get_mut(slot).expect("slot exists");
                    s.final_head_received = true;
                    s.is_head_request = is_head;
                    s.remaining_content_length = validated.content_length;
                    events.push(H3Event::RequestHeaders {
                        stream_id: id.into(),
                        head: validated.head,
                    });
                }
                Err(_) => {
                    self.reset_bidi_stream(quic, id, H3ErrorCode::MessageError, false, events);
                }
            },
            H3Role::Client => match validate_response_headers(&self.raw_headers_scratch) {
                Ok(validated) => {
                    if (100..200).contains(&validated.head.status) {
                        let over = {
                            let s = self.streams.get_mut(slot).expect("slot exists");
                            s.interim_responses_seen += 1;
                            s.interim_responses_seen > self.config.max_interim_responses
                        };
                        if over {
                            self.reset_bidi_stream(
                                quic,
                                id,
                                H3ErrorCode::MessageError,
                                false,
                                events,
                            );
                            return;
                        }
                        events.push(H3Event::InterimResponse {
                            stream_id: id.into(),
                            head: validated.head,
                        });
                        return;
                    }

                    let s = self.streams.get_mut(slot).expect("slot exists");
                    let no_body = s.is_head_request || status_has_no_body(validated.head.status);
                    s.final_head_received = true;
                    s.no_body_expected = no_body;
                    s.remaining_content_length = if no_body {
                        None
                    } else {
                        validated.content_length
                    };
                    events.push(H3Event::ResponseHeaders {
                        stream_id: id.into(),
                        head: validated.head,
                    });
                }
                Err(_) => {
                    self.reset_bidi_stream(quic, id, H3ErrorCode::MessageError, false, events);
                }
            },
        }
    }

    fn handle_bidi_fin(
        &mut self,
        quic: &mut QuinnConnection,
        id: StreamId,
        now: Instant,
        events: &mut Vec<H3Event>,
    ) {
        let Some(&slot) = self.stream_map.get(&u64::from(id)) else {
            return;
        };
        let eof_res = self
            .streams
            .get_mut(slot)
            .expect("slot exists")
            .recv_parser
            .finish_eof();
        if let Err(err) = eof_res {
            self.close_with_error(quic, now, err.code, events);
            return;
        }

        let (has_final, cl_mismatch, fully_closed) = {
            let s = self.streams.get_mut(slot).expect("slot exists");
            s.recv_finished = true;
            let cl_bad = s.remaining_content_length.is_some_and(|rem| rem != 0);
            (s.final_head_received, cl_bad, s.is_fully_closed())
        };

        if !has_final {
            self.reset_bidi_stream(quic, id, H3ErrorCode::RequestIncomplete, false, events);
            return;
        }
        if cl_mismatch {
            self.reset_bidi_stream(quic, id, H3ErrorCode::MessageError, false, events);
            return;
        }
        if fully_closed {
            self.remove_stream(id);
        }
        events.push(H3Event::StreamFinished {
            stream_id: id.into(),
        });
    }

    // ------------------------------------------------------------------------
    // Outbound flushing & teardown helpers
    // ------------------------------------------------------------------------

    fn push_qpack_encoder_bytes(&mut self) {
        if !self.qpack_enc_stream_scratch.is_empty() {
            self.local_qpack_enc_out.push(Piece::from(std::mem::take(
                &mut self.qpack_enc_stream_scratch,
            )));
        }
    }

    fn push_qpack_decoder_bytes(&mut self) {
        if !self.qpack_dec_stream_scratch.is_empty() {
            self.local_qpack_dec_out.push(Piece::from(std::mem::take(
                &mut self.qpack_dec_stream_scratch,
            )));
        }
    }

    fn emit_qpack_stream_cancellation(&mut self, quic: &mut QuinnConnection, stream_id: u64) {
        if self.config.qpack_max_table_capacity > 0 {
            self.qpack_dec_stream_scratch.clear();
            QpackDecoder::encode_stream_cancellation(stream_id, &mut self.qpack_dec_stream_scratch);
            self.push_qpack_decoder_bytes();
            self.flush_critical_streams(quic);
        }
    }

    fn flush_critical_streams(&mut self, quic: &mut QuinnConnection) {
        if let Some(id) = self.local_control {
            flush_chain_to_quic(quic, id, &mut self.local_control_out);
        }
        if let Some(id) = self.local_qpack_enc {
            flush_chain_to_quic(quic, id, &mut self.local_qpack_enc_out);
        }
        if let Some(id) = self.local_qpack_dec {
            flush_chain_to_quic(quic, id, &mut self.local_qpack_dec_out);
        }
    }

    fn flush_bidi_stream(&mut self, quic: &mut QuinnConnection, id: StreamId) {
        let Some(&slot) = self.stream_map.get(&u64::from(id)) else {
            return;
        };
        let (done_sending, fully_closed) = {
            let s = self.streams.get_mut(slot).expect("slot exists");
            let flushed = flush_chain_to_quic(quic, id, &mut s.outbound);
            s.outbound_consumed = s.outbound_consumed.saturating_add(flushed as u64);
            if s.outbound.is_empty() && s.local_end_stream_queued && !s.local_finished {
                if quic.send_stream(id).finish().is_ok() && self.role == H3Role::Server {
                    self.unacked_responses.insert(id);
                }
                s.local_finished = true;
            }
            (s.local_finished, s.is_fully_closed())
        };
        let _ = done_sending;
        if fully_closed {
            self.remove_stream(id);
        }
    }

    fn remove_stream(&mut self, id: StreamId) {
        let Some(slot) = self.stream_map.remove(&u64::from(id)) else {
            return;
        };
        self.blocked_streams
            .unlink(&mut self.streams, slot, |s| &mut s.blocked_link);
        let _ = self.streams.remove(slot);
    }

    fn reset_bidi_stream(
        &mut self,
        quic: &mut QuinnConnection,
        id: StreamId,
        code: H3ErrorCode,
        guaranteed_unprocessed: bool,
        events: &mut Vec<H3Event>,
    ) {
        let recv_finished = self
            .stream_map
            .get(&u64::from(id))
            .and_then(|&slot| self.streams.get(slot))
            .is_none_or(|s| s.recv_finished);
        let varint = code.to_varint();
        self.unacked_responses.remove(&id);
        let _ = quic.send_stream(id).reset(varint);
        let _ = quic.recv_stream(id).stop(varint);
        if !recv_finished {
            self.emit_qpack_stream_cancellation(quic, id.into());
        }
        self.remove_stream(id);
        events.push(H3Event::StreamReset {
            stream_id: id.into(),
            error: code.to_protocol_error(),
            raw_code: code as u64,
            guaranteed_unprocessed,
        });
    }

    #[cold]
    #[inline(never)]
    fn close_with_error(
        &mut self,
        quic: &mut QuinnConnection,
        now: Instant,
        code: H3ErrorCode,
        events: &mut Vec<H3Event>,
    ) {
        if self.closed_error.is_some() {
            return;
        }
        self.closed_error = Some(code);
        quic.close(now, code.to_varint(), Bytes::from_static(b"http3 error"));
        events.push(H3Event::ConnectionClosed {
            error: code.to_protocol_error(),
            raw_code: code as u64,
        });
    }
}

fn flush_chain_to_quic(quic: &mut QuinnConnection, id: StreamId, chain: &mut PieceChain) -> usize {
    let mut drained = 0usize;
    while !chain.is_empty() {
        let first_slice_len = {
            let seg = chain.iter().next().expect("non-empty chain");
            match quic.send_stream(id).write(seg.as_slice()) {
                Ok(n) => n,
                Err(QuinnWriteError::Blocked) => break,
                Err(_) => {
                    drained = drained.saturating_add(chain.len_bytes());
                    chain.clear();
                    break;
                }
            }
        };
        if first_slice_len == 0 {
            break;
        }
        chain.advance(first_slice_len);
        drained = drained.saturating_add(first_slice_len);
    }
    drained
}

// ============================================================================
// Sans-IO H3EndpointCore (quinn_proto::Endpoint + Direct Handle Indexing + IndexedHeap Timers)
// ============================================================================

/// Outbound UDP datagram batch produced by [`H3EndpointCore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct H3Transmit {
    pub destination: SocketAddr,
    pub ecn: Option<EcnCodepoint>,
    pub src_ip: Option<IpAddr>,
    pub segment_size: Option<usize>,
    pub payload: Bytes,
}

/// Event emitted by [`H3EndpointCore`] for a specific [`ConnectionHandle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum H3EndpointEvent {
    /// QUIC handshake reached 1-RTT (`Connected`) for `handle`.
    Connected { handle: ConnectionHandle },
    /// HTTP/3 protocol event on `handle`.
    H3 {
        handle: ConnectionHandle,
        event: H3Event,
    },
    /// QUIC transport lost `handle` (peer close, idle timeout, or transport error).
    ConnectionLost {
        handle: ConnectionHandle,
        reason: String,
    },
    /// `EndpointEvent::is_drained()` fired: `handle.0` was removed from `conns` and `timers` in
    /// lockstep with `quinn_proto::Endpoint`.
    ConnectionDrained { handle: ConnectionHandle },
}

#[derive(Debug)]
struct H3QuicSlot {
    quic: QuinnConnection,
    h3: H3Conn,
}

/// Sans-IO QUIC + HTTP/3 endpoint engine managing [`quinn_proto::Endpoint`], direct
/// `ConnectionHandle.0`-indexed connection slots, mandatory `poll_endpoint_events()` reclamation,
/// and a single zero-allocation [`IndexedHeap<Instant>`] deadline multiplexer.
#[derive(Debug)]
pub struct H3EndpointCore {
    role: H3Role,
    endpoint: QuinnEndpoint,
    server_config: Option<Arc<QuinnServerConfig>>,
    h3_config: H3Config,
    /// Indexed DIRECTLY by `quinn_proto::ConnectionHandle(usize).0` so out-of-order close and
    /// slot reuse stay in exact lockstep with `quinn_proto::Endpoint`'s internal slab.
    conns: Vec<Option<H3QuicSlot>>,
    /// Zero-allocation multiplexed deadline heap keyed by `ConnectionHandle.0`.
    timers: IndexedHeap<Instant>,
    active_conns: usize,
    outbound_conns: usize,
    draining: bool,
    tx_scratch: Vec<u8>,
    resp_scratch: Vec<u8>,
    h3_event_scratch: Vec<H3Event>,
}

impl H3EndpointCore {
    /// Constructs a new sans-IO HTTP/3 endpoint core after validating `h3_config`.
    pub fn new(
        role: H3Role,
        endpoint_config: Arc<QuinnEndpointConfig>,
        server_config: Option<Arc<QuinnServerConfig>>,
        h3_config: H3Config,
        allow_mtud: bool,
        rng_seed: Option<[u8; 32]>,
    ) -> Result<Self, H3ConfigError> {
        h3_config.validate()?;
        let tracks_inbound = role == H3Role::Server || server_config.is_some();
        let inbound = if tracks_inbound {
            h3_config.max_connections
        } else {
            0
        };
        let outbound = h3_config.max_outbound_connections.unwrap_or_else(|| {
            if role == H3Role::Client {
                h3_config.max_connections.min(256)
            } else {
                0
            }
        });
        let cap = inbound
            .checked_add(outbound)
            .ok_or(H3ConfigError::ConnectionCapacity(usize::MAX))?;
        let mut conns = Vec::new();
        let mut timers = IndexedHeap::new();
        conns
            .try_reserve_exact(cap)
            .map_err(|_| H3ConfigError::ConnectionCapacity(cap))?;
        timers
            .reserve_slots(cap)
            .map_err(|_| H3ConfigError::ConnectionCapacity(cap))?;
        let endpoint =
            QuinnEndpoint::new(endpoint_config, server_config.clone(), allow_mtud, rng_seed);
        Ok(Self {
            role,
            endpoint,
            server_config,
            h3_config,
            conns,
            timers,
            active_conns: 0,
            outbound_conns: 0,
            draining: false,
            tx_scratch: Vec::with_capacity(64 * 1024),
            resp_scratch: Vec::with_capacity(2048),
            h3_event_scratch: Vec::with_capacity(16),
        })
    }

    /// Returns this endpoint's [`H3Role`].
    #[inline]
    pub const fn role(&self) -> H3Role {
        self.role
    }

    /// Returns the number of currently active QUIC connections.
    #[inline]
    pub const fn active_connections(&self) -> usize {
        self.active_conns
    }

    /// Returns `true` if `handle` currently occupies a live slot in `conns`.
    #[inline]
    pub fn contains_handle(&self, handle: ConnectionHandle) -> bool {
        self.conns.get(handle.0).is_some_and(Option::is_some)
    }

    /// Returns the earliest pending QUIC timeout across all active connections (O(1) heap peek) so
    /// callers can arm at most one shared timer.
    #[inline]
    pub fn next_timeout(&self) -> Option<Instant> {
        self.timers.peek().map(|(_, &deadline)| deadline)
    }

    /// Borrows the [`H3Conn`] state for `handle`, if active.
    #[inline]
    pub fn h3_conn(&self, handle: ConnectionHandle) -> Option<&H3Conn> {
        self.conns.get(handle.0)?.as_ref().map(|s| &s.h3)
    }

    /// Mutably borrows the raw [`quinn_proto::Connection`] for `handle` (primarily for testing).
    #[inline]
    pub fn quic_conn_mut(&mut self, handle: ConnectionHandle) -> Option<&mut QuinnConnection> {
        self.conns.get_mut(handle.0)?.as_mut().map(|s| &mut s.quic)
    }

    /// Initiates a client QUIC + HTTP/3 connection to `remote` / `server_name`.
    #[allow(clippy::too_many_arguments)]
    pub fn connect(
        &mut self,
        now: Instant,
        client_config: QuinnClientConfig,
        remote: SocketAddr,
        server_name: &str,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<ConnectionHandle, H3ConnectError> {
        let h3 = self.prepare_outbound(0)?;
        self.connect_prepared(
            now,
            client_config,
            remote,
            server_name,
            h3,
            events,
            transmits,
        )
        .map_err(H3ConnectError::Transport)
    }

    /// `pending` includes every preparation held by the client source for this endpoint.
    pub(crate) fn prepare_outbound(&mut self, pending: usize) -> Result<H3Conn, H3ConnectError> {
        self.prepare_connection(H3Role::Client, pending)
            .map_err(H3ConnectError::Capacity)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn connect_prepared(
        &mut self,
        now: Instant,
        client_config: QuinnClientConfig,
        remote: SocketAddr,
        server_name: &str,
        h3: H3Conn,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<ConnectionHandle, ConnectError> {
        let (handle, quic) = self
            .endpoint
            .connect(now, client_config, remote, server_name)?;
        self.install_slot(handle, quic, h3);
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(handle)
    }

    /// Feeds one inbound UDP datagram into `quinn_proto::Endpoint`, drives the affected
    /// connection, pumps endpoint events, drains outbound transmits, and updates `IndexedHeap`.
    #[allow(clippy::too_many_arguments)]
    pub fn handle_datagram(
        &mut self,
        now: Instant,
        remote: SocketAddr,
        local_ip: Option<IpAddr>,
        ecn: Option<EcnCodepoint>,
        data: BytesMut,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        self.resp_scratch.clear();
        let Some(dg_ev) =
            self.endpoint
                .handle(now, remote, local_ip, ecn, data, &mut self.resp_scratch)
        else {
            return;
        };

        match dg_ev {
            DatagramEvent::Response(t) => {
                self.push_transmit(t, true, transmits);
            }
            DatagramEvent::NewConnection(incoming) => {
                if self.draining {
                    self.resp_scratch.clear();
                    let t = self.endpoint.refuse(incoming, &mut self.resp_scratch);
                    self.push_transmit(t, true, transmits);
                    return;
                }
                let Ok(h3) = self.prepare_connection(H3Role::Server, 0) else {
                    self.resp_scratch.clear();
                    let t = self.endpoint.refuse(incoming, &mut self.resp_scratch);
                    self.push_transmit(t, true, transmits);
                    return;
                };
                self.resp_scratch.clear();
                match self.endpoint.accept(
                    incoming,
                    now,
                    &mut self.resp_scratch,
                    self.server_config.clone(),
                ) {
                    Ok((handle, quic)) => {
                        self.install_slot(handle, quic, h3);
                        self.drive_connection(handle, now, 1, events, transmits);
                    }
                    Err(accept_err) => {
                        if let Some(t) = accept_err.response {
                            self.push_transmit(t, true, transmits);
                        }
                    }
                }
            }
            DatagramEvent::ConnectionEvent(handle, conn_ev) => {
                let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) else {
                    return;
                };
                slot.quic.handle_event(conn_ev);
                self.drive_connection(handle, now, 1, events, transmits);
            }
        }
    }

    /// Fires all connections whose deadline in [`IndexedHeap<Instant>`] is `<= now`.
    pub fn handle_timeouts(
        &mut self,
        now: Instant,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        while let Some((slot_idx, &deadline)) = self.timers.peek() {
            if deadline > now {
                break;
            }
            let _ = self.timers.pop();
            let handle = ConnectionHandle(slot_idx);
            if let Some(slot) = self.conns.get_mut(slot_idx).and_then(Option::as_mut) {
                slot.quic.handle_timeout(now);
                self.drive_connection(handle, now, 1, events, transmits);
            }
        }
    }

    /// Drains pending transmits across all active connections (supporting UDP GSO batching via
    /// `max_gso_datagrams`).
    pub fn poll_transmits(
        &mut self,
        now: Instant,
        max_gso_datagrams: usize,
        transmits: &mut Vec<H3Transmit>,
    ) {
        let max_gso = max_gso_datagrams.max(1);
        for slot_idx in 0..self.conns.len() {
            if self.conns[slot_idx].is_none() {
                continue;
            }
            self.drain_slot_transmits(ConnectionHandle(slot_idx), now, max_gso, transmits);
            self.sync_slot_timer(ConnectionHandle(slot_idx));
        }
    }

    /// Client-only: opens a new HTTP/3 request stream on `handle` and flushes outbound packets.
    #[allow(clippy::too_many_arguments)]
    pub fn open_request(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        head: &RequestHead,
        end_stream: bool,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<u64, H3SendError> {
        let slot = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .ok_or(H3SendError::ConnectionClosed)?;
        let sid = slot.h3.open_request(&mut slot.quic, head, end_stream)?;
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(sid)
    }

    /// Server-only: queues a `1xx` interim response on `(handle, stream_id)`.
    #[allow(clippy::too_many_arguments)]
    pub fn send_interim_response(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        stream_id: u64,
        head: &ResponseHead,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<(), H3SendError> {
        let slot = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .ok_or(H3SendError::ConnectionClosed)?;
        slot.h3
            .send_interim_response(&mut slot.quic, stream_id, head)?;
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(())
    }

    /// Server-only: queues a final (`200..600`) response on `(handle, stream_id)`.
    #[allow(clippy::too_many_arguments)]
    pub fn send_response(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        stream_id: u64,
        head: &ResponseHead,
        end_stream: bool,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<(), H3SendError> {
        let slot = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .ok_or(H3SendError::ConnectionClosed)?;
        slot.h3
            .send_response(&mut slot.quic, stream_id, head, end_stream)?;
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(())
    }

    /// Queues outbound body `DATA` pieces on `(handle, stream_id)` and flushes transmits.
    #[allow(clippy::too_many_arguments)]
    pub fn send_data(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        stream_id: u64,
        data: PieceChain,
        end_stream: bool,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<(), H3SendError> {
        let slot = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .ok_or(H3SendError::ConnectionClosed)?;
        slot.h3
            .send_data(&mut slot.quic, stream_id, data, end_stream)?;
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(())
    }

    /// Queues outbound trailers on `(handle, stream_id)` and flushes transmits.
    #[allow(clippy::too_many_arguments)]
    pub fn send_trailers(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        stream_id: u64,
        trailers: &HeaderList,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<(), H3SendError> {
        let slot = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .ok_or(H3SendError::ConnectionClosed)?;
        slot.h3.send_trailers(&mut slot.quic, stream_id, trailers)?;
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(())
    }

    /// Replenishes demand-driven receive credit for `(handle, stream_id)` and pumps new reads.
    #[allow(clippy::too_many_arguments)]
    pub fn credit_stream_recv(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        stream_id: u64,
        bytes: usize,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        self.h3_event_scratch.clear();
        if let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) {
            slot.h3.credit_stream_recv(
                &mut slot.quic,
                stream_id,
                bytes,
                now,
                &mut self.h3_event_scratch,
            );
        }
        for ev in self.h3_event_scratch.drain(..) {
            events.push(H3EndpointEvent::H3 { handle, event: ev });
        }
        self.drive_connection(handle, now, 1, events, transmits);
    }

    /// Returns the monotonic end offset of bytes queued onto `(handle, stream_id)`'s HTTP/3
    /// outbound buffer, or `None` if absent.
    #[inline]
    pub fn stream_outbound_end(&self, handle: ConnectionHandle, stream_id: u64) -> Option<u64> {
        self.conns
            .get(handle.0)
            .and_then(Option::as_ref)
            .and_then(|slot| slot.h3.stream_outbound_end(stream_id))
    }

    /// Returns the monotonic count of bytes handed off from `(handle, stream_id)`'s HTTP/3
    /// outbound buffer into QUIC, or `None` if absent.
    #[inline]
    pub fn stream_outbound_consumed(
        &self,
        handle: ConnectionHandle,
        stream_id: u64,
    ) -> Option<u64> {
        self.conns
            .get(handle.0)
            .and_then(Option::as_ref)
            .and_then(|slot| slot.h3.stream_outbound_consumed(stream_id))
    }

    /// Stops accepting new incoming QUIC connections without modifying active connections.
    #[inline]
    pub fn stop_accepting(&mut self) {
        self.draining = true;
    }

    /// Starts endpoint-wide graceful shutdown (refusing new connections and emitting Phase 1
    /// `GOAWAY` on every active connection).
    pub fn start_graceful_shutdown(
        &mut self,
        now: Instant,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        self.draining = true;
        for idx in 0..self.conns.len() {
            if let Some(slot) = self.conns[idx].as_mut() {
                slot.h3.start_graceful_shutdown(&mut slot.quic);
                self.drive_connection(ConnectionHandle(idx), now, 1, events, transmits);
            }
        }
    }

    /// Finalizes Phase 2 `GOAWAY` (`>=`) on `handle`, returning the inclusive rejection threshold.
    pub fn finalize_graceful_shutdown(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Option<u64> {
        let reject_ge_id = {
            let slot = self.conns.get_mut(handle.0)?.as_mut()?;
            slot.h3.finalize_graceful_shutdown(&mut slot.quic)
        };
        self.drive_connection(handle, now, 1, events, transmits);
        Some(reject_ge_id)
    }

    /// Updates the QUIC [`quinn_proto::ServerConfig`] used for future accepted connections while
    /// leaving existing connections untouched (`ES-7`).
    pub fn set_server_config(&mut self, server_config: Option<Arc<QuinnServerConfig>>) {
        self.endpoint.set_server_config(server_config.clone());
        self.server_config = server_config;
    }

    /// Returns all currently active [`ConnectionHandle`]s.
    pub fn active_handles(&self) -> Vec<ConnectionHandle> {
        self.conns
            .iter()
            .enumerate()
            .filter_map(|(idx, slot)| slot.as_ref().map(|_| ConnectionHandle(idx)))
            .collect()
    }

    /// Locally resets one HTTP/3 request stream on `handle` with `code` and flushes transmits.
    #[allow(clippy::too_many_arguments)]
    pub fn reset_stream(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        stream_id: u64,
        code: H3ErrorCode,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<(), H3SendError> {
        let slot = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .ok_or(H3SendError::ConnectionClosed)?;
        slot.h3.reset_stream(&mut slot.quic, stream_id, code)?;
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(())
    }

    /// Stops the inbound receive half of `stream_id` on `handle` with `STOP_SENDING(code)` and
    /// flushes transmits.
    #[allow(clippy::too_many_arguments)]
    pub fn stop_recv(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        stream_id: u64,
        code: H3ErrorCode,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) -> Result<(), H3SendError> {
        let slot = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .ok_or(H3SendError::ConnectionClosed)?;
        slot.h3.stop_recv(&mut slot.quic, stream_id, code)?;
        self.drive_connection(handle, now, 1, events, transmits);
        Ok(())
    }

    /// A server stop must keep UDP open for pending response acknowledgments.
    pub(crate) fn draining_responses(&self) -> bool {
        self.conns
            .iter()
            .flatten()
            .any(|slot| slot.h3.close_after_responses && !slot.quic.is_closed())
    }

    /// Stop admission and keep driving QUIC through flow control and FIN acknowledgment.
    pub(crate) fn close_after_responses(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        if let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) {
            slot.h3.close_after_responses = true;
            slot.h3.finalize_graceful_shutdown(&mut slot.quic);
        }
        self.drive_connection(handle, now, 1, events, transmits);
    }

    /// Explicitly closes a QUIC connection with an HTTP/3 error code and drives its drain.
    #[allow(clippy::too_many_arguments)]
    pub fn close_connection(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        code: H3ErrorCode,
        reason: Bytes,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        if let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) {
            slot.quic.close(now, code.to_varint(), reason);
        }
        self.drive_connection(handle, now, 1, events, transmits);
    }

    /// Drives one connection: pumps `poll_endpoint_events()`, polls QUIC + HTTP/3 events,
    /// drains outbound transmits, and updates `IndexedHeap<Instant>`.
    pub fn drive_connection(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        max_gso_datagrams: usize,
        events: &mut Vec<H3EndpointEvent>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        if self.pump_endpoint_events(handle, events) {
            return;
        }

        // Poll QUIC connection events and route stream events into H3Conn.
        loop {
            let quic_ev = {
                let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) else {
                    return;
                };
                slot.quic.poll()
            };
            let Some(ev) = quic_ev else {
                break;
            };
            match ev {
                QuinnEvent::HandshakeDataReady => {
                    if let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) {
                        slot.h3.ensure_critical_streams(&mut slot.quic);
                    }
                }
                QuinnEvent::Connected => {
                    if let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) {
                        slot.h3.ensure_critical_streams(&mut slot.quic);
                    }
                    events.push(H3EndpointEvent::Connected { handle });
                }
                QuinnEvent::Stream(sev) => {
                    self.h3_event_scratch.clear();
                    if let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) {
                        slot.h3.handle_stream_event(
                            &mut slot.quic,
                            sev,
                            now,
                            &mut self.h3_event_scratch,
                        );
                    }
                    for h3_ev in self.h3_event_scratch.drain(..) {
                        events.push(H3EndpointEvent::H3 {
                            handle,
                            event: h3_ev,
                        });
                    }
                }
                QuinnEvent::ConnectionLost { reason } => {
                    events.push(H3EndpointEvent::ConnectionLost {
                        handle,
                        reason: reason.to_string(),
                    });
                }
                QuinnEvent::DatagramReceived | QuinnEvent::DatagramsUnblocked => {}
            }
        }

        if let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut)
            && slot.h3.close_after_responses
            && slot.h3.unacked_responses.is_empty()
            && !slot
                .h3
                .streams
                .iter()
                .any(|(_, s)| s.local_end_stream_queued && !s.local_finished)
        {
            slot.h3.close_after_responses = false;
            slot.quic.close(
                now,
                H3ErrorCode::NoError.to_varint(),
                Bytes::from_static(b"closed-by-service"),
            );
        }

        // Re-pump endpoint events in case HTTP/3 actions closed the connection or generated CIDs.
        if self.pump_endpoint_events(handle, events) {
            return;
        }

        self.drain_slot_transmits(handle, now, max_gso_datagrams.max(1), transmits);

        // One final endpoint-event check after transmit (draining closes can complete here).
        if self.pump_endpoint_events(handle, events) {
            return;
        }

        self.sync_slot_timer(handle);
    }

    fn prepare_connection(
        &mut self,
        role: H3Role,
        pending: usize,
    ) -> Result<H3Conn, H3ConfigError> {
        let (active, limit) = match role {
            H3Role::Server => (
                self.active_conns - self.outbound_conns,
                Some(self.h3_config.max_connections),
            ),
            H3Role::Client => (self.outbound_conns, self.h3_config.max_outbound_connections),
        };
        if let Some(limit) = limit
            && pending >= limit.saturating_sub(active)
        {
            return Err(H3ConfigError::ConnectionCapacity(limit));
        }
        let required = self
            .endpoint
            .open_connections()
            .checked_add(pending)
            .and_then(|slots| slots.checked_add(1))
            .ok_or(H3ConfigError::ConnectionCapacity(usize::MAX))?;
        if required > self.timers.slot_capacity() {
            self.conns
                .try_reserve(required.saturating_sub(self.conns.len()))
                .map_err(|_| H3ConfigError::ConnectionCapacity(required))?;
            self.timers
                .reserve_slots(required)
                .map_err(|_| H3ConfigError::ConnectionCapacity(required))?;
        }
        H3Conn::new(role, self.h3_config.clone())
    }

    fn install_slot(&mut self, handle: ConnectionHandle, quic: QuinnConnection, h3: H3Conn) {
        if handle.0 >= self.conns.len() {
            self.conns.resize_with(handle.0 + 1, || None);
        }
        debug_assert!(
            self.conns[handle.0].is_none(),
            "ConnectionHandle {} collided with live slot",
            handle.0
        );
        self.outbound_conns += usize::from(h3.role == H3Role::Client);
        self.conns[handle.0] = Some(H3QuicSlot { quic, h3 });
        self.active_conns += 1;
    }

    /// Mandatory `poll_endpoint_events()` pump. Returns `true` if `handle` drained and was
    /// removed from `conns` and `timers`.
    fn pump_endpoint_events(
        &mut self,
        handle: ConnectionHandle,
        events: &mut Vec<H3EndpointEvent>,
    ) -> bool {
        loop {
            let ep_ev = {
                let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) else {
                    return true;
                };
                slot.quic.poll_endpoint_events()
            };
            let Some(ep_ev) = ep_ev else {
                return false;
            };
            let drained = ep_ev.is_drained();
            let conn_ev = self.endpoint.handle_event(handle, ep_ev);
            if drained {
                if let Some(slot) = self.conns[handle.0].take()
                    && slot.h3.role == H3Role::Client
                {
                    self.outbound_conns -= 1;
                }
                let _ = self.timers.remove(handle.0);
                self.active_conns = self.active_conns.saturating_sub(1);
                events.push(H3EndpointEvent::ConnectionDrained { handle });
                return true;
            }
            if let Some(cev) = conn_ev
                && let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut)
            {
                slot.quic.handle_event(cev);
            }
        }
    }

    fn drain_slot_transmits(
        &mut self,
        handle: ConnectionHandle,
        now: Instant,
        max_gso: usize,
        transmits: &mut Vec<H3Transmit>,
    ) {
        loop {
            self.tx_scratch.clear();
            let transmit = {
                let Some(slot) = self.conns.get_mut(handle.0).and_then(Option::as_mut) else {
                    return;
                };
                slot.quic.poll_transmit(now, max_gso, &mut self.tx_scratch)
            };
            let Some(t) = transmit else {
                break;
            };
            self.push_transmit(t, false, transmits);
        }
    }

    fn push_transmit(
        &mut self,
        t: quinn_proto::Transmit,
        from_resp_scratch: bool,
        out: &mut Vec<H3Transmit>,
    ) {
        let src = if from_resp_scratch {
            &self.resp_scratch[..t.size]
        } else {
            &self.tx_scratch[..t.size]
        };
        out.push(H3Transmit {
            destination: t.destination,
            ecn: t.ecn,
            src_ip: t.src_ip,
            segment_size: t.segment_size,
            payload: Bytes::copy_from_slice(src),
        });
    }

    fn sync_slot_timer(&mut self, handle: ConnectionHandle) {
        let timeout = self
            .conns
            .get_mut(handle.0)
            .and_then(Option::as_mut)
            .and_then(|s| s.quic.poll_timeout());
        match timeout {
            Some(deadline) => {
                let indexed = self.timers.set(handle.0, deadline);
                debug_assert!(
                    indexed.is_ok(),
                    "live QUIC connection index must fit the heap"
                );
            }
            None => {
                let _ = self.timers.remove(handle.0);
            }
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/proto/h3.rs"]
pub(crate) mod tests;
