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

use std::collections::HashMap;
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
    /// `initial_stream_recv_credit_bytes` was `0`.
    ZeroInitialStreamRecvCredit,
}

impl fmt::Display for H3ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ZeroMaxFieldSectionSize => {
                f.write_str("max_field_section_size must be > 0, got 0")
            }
            Self::ZeroMaxHeaderCount => f.write_str("max_header_count must be > 0, got 0"),
            Self::ZeroMaxConnections => f.write_str("max_connections must be > 0, got 0"),
            Self::ZeroInitialStreamRecvCredit => {
                f.write_str("initial_stream_recv_credit_bytes must be > 0, got 0")
            }
        }
    }
}

impl Error for H3ConfigError {}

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
    pub max_body_bytes: u64,
    /// Maximum `1xx` interim responses accepted per client stream (default 4).
    pub max_interim_responses: usize,
    /// Maximum concurrent QUIC connections accepted by [`H3EndpointCore`] (default 1024).
    pub max_connections: usize,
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
}

impl H3Conn {
    /// Creates a new HTTP/3 state machine after validating `config`.
    pub fn new(role: H3Role, config: H3Config) -> Result<Self, H3ConfigError> {
        config.validate()?;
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
            streams: Slab::new(),
            stream_map: HashMap::new(),
            blocked_streams: ListHead::new(),
            highest_accepted_client_bidi: None,
            goaway_phase: H3GoAwayPhase::None,
            peer_goaway_id: None,
            closed_error: None,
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

        let slot = self.streams.insert(stream);
        self.stream_map.insert(id.into(), slot);
        self.flush_critical_streams(quic);
        self.flush_bidi_stream(quic, id);
        Ok(id.into())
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
        let id = self
            .streams
            .get(slot)
            .ok_or(H3SendError::StreamNotFound(stream_id))?
            .stream_id;
        let varint = code.to_varint();
        let _ = quic.send_stream(id).reset(varint);
        let _ = quic.recv_stream(id).stop(varint);
        self.remove_stream(id);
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
                    if let H3GoAwayPhase::Phase2FinalSent { reject_ge_id } = self.goaway_phase
                        && raw_id >= reject_ge_id
                    {
                        let code = H3ErrorCode::RequestRejected.to_varint();
                        let _ = quic.send_stream(id).reset(code);
                        let _ = quic.recv_stream(id).stop(code);
                        continue;
                    }
                    self.highest_accepted_client_bidi = Some(
                        self.highest_accepted_client_bidi
                            .map_or(raw_id, |prev| prev.max(raw_id)),
                    );
                    let is_early_data = quic.is_handshaking();
                    let stream = H3Stream::new(
                        id,
                        self.config.frame_parser_config(),
                        self.config.initial_stream_recv_credit_bytes,
                        false,
                        is_early_data,
                    );
                    let slot = self.streams.insert(stream);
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
            StreamEvent::Finished { .. } | StreamEvent::Available { .. } => {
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
                        let aborted: Vec<StreamId> = self
                            .streams
                            .iter()
                            .filter(|(_, s)| u64::from(s.stream_id) >= id)
                            .map(|(_, s)| s.stream_id)
                            .collect();
                        for sid in aborted {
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
                    if self.config.qpack_max_table_capacity > 0 {
                        self.qpack_dec_stream_scratch.clear();
                        QpackDecoder::encode_stream_cancellation(
                            id.into(),
                            &mut self.qpack_dec_stream_scratch,
                        );
                        self.push_qpack_decoder_bytes();
                        self.flush_critical_streams(quic);
                    }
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
            flush_chain_to_quic(quic, id, &mut s.outbound);
            if s.outbound.is_empty() && s.local_end_stream_queued && !s.local_finished {
                let _ = quic.send_stream(id).finish();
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
        let varint = code.to_varint();
        let _ = quic.send_stream(id).reset(varint);
        let _ = quic.recv_stream(id).stop(varint);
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

fn flush_chain_to_quic(quic: &mut QuinnConnection, id: StreamId, chain: &mut PieceChain) {
    while !chain.is_empty() {
        let first_slice_len = {
            let seg = chain.iter().next().expect("non-empty chain");
            match quic.send_stream(id).write(seg.as_slice()) {
                Ok(n) => n,
                Err(QuinnWriteError::Blocked) => break,
                Err(_) => {
                    chain.clear();
                    break;
                }
            }
        };
        if first_slice_len == 0 {
            break;
        }
        chain.advance(first_slice_len);
    }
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
        let cap = h3_config.max_connections;
        let endpoint =
            QuinnEndpoint::new(endpoint_config, server_config.clone(), allow_mtud, rng_seed);
        Ok(Self {
            role,
            endpoint,
            server_config,
            h3_config,
            conns: Vec::with_capacity(cap.min(256)),
            timers: IndexedHeap::with_capacity(cap.min(256)),
            active_conns: 0,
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
    ) -> Result<ConnectionHandle, ConnectError> {
        let (handle, quic) = self
            .endpoint
            .connect(now, client_config, remote, server_name)?;
        self.install_slot(handle, quic, H3Role::Client);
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
                if self.draining || self.active_conns >= self.h3_config.max_connections {
                    self.resp_scratch.clear();
                    let t = self.endpoint.refuse(incoming, &mut self.resp_scratch);
                    self.push_transmit(t, true, transmits);
                    return;
                }
                self.resp_scratch.clear();
                match self.endpoint.accept(
                    incoming,
                    now,
                    &mut self.resp_scratch,
                    self.server_config.clone(),
                ) {
                    Ok((handle, quic)) => {
                        self.install_slot(handle, quic, H3Role::Server);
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

    fn install_slot(&mut self, handle: ConnectionHandle, quic: QuinnConnection, role: H3Role) {
        if handle.0 >= self.conns.len() {
            self.conns.resize_with(handle.0 + 1, || None);
        }
        debug_assert!(
            self.conns[handle.0].is_none(),
            "ConnectionHandle {} collided with live slot",
            handle.0
        );
        let h3 = H3Conn::new(role, self.h3_config.clone()).expect("validated H3Config");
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
                self.conns[handle.0] = None;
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
                let _ = self.timers.set(handle.0, deadline);
            }
            None => {
                let _ = self.timers.remove(handle.0);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;
    use std::net::{IpAddr, Ipv4Addr, SocketAddr};
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    use aws_lc_rs::signature::{Ed25519KeyPair, KeyPair};
    use bytes::{Bytes, BytesMut};
    use quinn_proto::crypto::rustls::{QuicClientConfig, QuicServerConfig};
    use quinn_proto::{
        ClientConfig as QuinnClientConfig, Dir, EndpointConfig, ServerConfig as QuinnServerConfig,
        TransportConfig,
    };
    use rustls::RootCertStore;
    use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};

    use crate::error::ProtocolError;
    use crate::message::{
        Authority, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead,
        ResponseHead, Scheme, Version,
    };
    use crate::piece::{Piece, PieceChain};
    use crate::tls::provider;

    use super::H3SendError;
    use super::frame::{H3ErrorCode, H3FrameEncoder, H3UniStreamType, encode_varint};
    use super::qpack::QpackEncoder;
    use super::{
        AltSvcDecision, AltSvcError, AltSvcPolicy, AltSvcRecord, H3Config, H3ConfigError,
        H3EndpointCore, H3EndpointEvent, H3Event, H3Role, H3Transmit, IgnoreAltSvcPolicy,
        parse_alt_svc,
    };

    // Minimal deterministic DER builder for a self-signed Ed25519 X.509 v3 certificate with
    // SAN = DNS:localhost valid 2020-01-01 to 2099-01-01 (zero extra dev-dependencies).
    fn der_wrap(tag: u8, content: &[u8]) -> Vec<u8> {
        let mut out = vec![tag];
        let len = content.len();
        if len < 0x80 {
            out.push(len as u8);
        } else if len <= 0xff {
            out.push(0x81);
            out.push(len as u8);
        } else {
            out.push(0x82);
            out.push((len >> 8) as u8);
            out.push((len & 0xff) as u8);
        }
        out.extend_from_slice(content);
        out
    }

    fn der_seq(parts: &[Vec<u8>]) -> Vec<u8> {
        let mut body = Vec::new();
        for p in parts {
            body.extend_from_slice(p);
        }
        der_wrap(0x30, &body)
    }

    fn der_bit_string(bytes: &[u8]) -> Vec<u8> {
        let mut body = Vec::with_capacity(bytes.len() + 1);
        body.push(0x00);
        body.extend_from_slice(bytes);
        der_wrap(0x03, &body)
    }

    fn make_test_ca_and_leaf_cert() -> (
        CertificateDer<'static>,
        CertificateDer<'static>,
        PrivateKeyDer<'static>,
    ) {
        let ca_kp = Ed25519KeyPair::from_seed_unchecked(&[0x11u8; 32]).expect("ca seed");
        let leaf_kp = Ed25519KeyPair::from_seed_unchecked(&[0x22u8; 32]).expect("leaf seed");
        let leaf_pkcs8 = leaf_kp.to_pkcs8v1().expect("pkcs8 v1");

        // OID 1.3.101.112 (id-Ed25519)
        let ed25519_alg = der_seq(&[der_wrap(0x06, &[0x2b, 0x65, 0x70])]);
        let version = der_wrap(0xa0, &der_wrap(0x02, &[0x02])); // v3
        let validity = der_seq(&[
            der_wrap(0x17, b"200101000000Z"),
            der_wrap(0x17, b"491231235959Z"),
        ]);

        let make_name = |cn: &[u8]| {
            let attr = der_seq(&[der_wrap(0x06, &[0x55, 0x04, 0x03]), der_wrap(0x0c, cn)]);
            der_seq(&[der_wrap(0x31, &attr)])
        };
        let ca_name = make_name(b"EuhedralTestCA");
        let leaf_name = make_name(b"localhost");

        // CA cert: BasicConstraints(CA=TRUE) + KeyUsage(keyCertSign=bit 5 -> 0x04, 2 unused bits -> [0x02, 0x04])
        let ca_spki = der_seq(&[
            ed25519_alg.clone(),
            der_bit_string(ca_kp.public_key().as_ref()),
        ]);
        let bc_ca_val = der_seq(&[der_wrap(0x01, &[0xff])]);
        let bc_ca_ext = der_seq(&[
            der_wrap(0x06, &[0x55, 0x1d, 0x13]),
            der_wrap(0x01, &[0xff]),
            der_wrap(0x04, &bc_ca_val),
        ]);
        let ku_ca_val = der_wrap(0x03, &[0x02, 0x04]); // keyCertSign
        let ku_ca_ext = der_seq(&[
            der_wrap(0x06, &[0x55, 0x1d, 0x0f]),
            der_wrap(0x01, &[0xff]),
            der_wrap(0x04, &ku_ca_val),
        ]);
        let ca_exts = der_wrap(0xa3, &der_seq(&[bc_ca_ext, ku_ca_ext]));
        let ca_tbs = der_seq(&[
            version.clone(),
            der_wrap(0x02, &[0x01]),
            ed25519_alg.clone(),
            ca_name.clone(),
            validity.clone(),
            ca_name.clone(),
            ca_spki,
            ca_exts,
        ]);
        let ca_sig = ca_kp.sign(&ca_tbs);
        let ca_der = der_seq(&[ca_tbs, ed25519_alg.clone(), der_bit_string(ca_sig.as_ref())]);

        // Leaf cert signed by CA: BasicConstraints(CA=FALSE), KeyUsage(digitalSignature), SAN=DNS:localhost
        let leaf_spki = der_seq(&[
            ed25519_alg.clone(),
            der_bit_string(leaf_kp.public_key().as_ref()),
        ]);
        let bc_leaf_val = der_seq(&[]);
        let bc_leaf_ext = der_seq(&[
            der_wrap(0x06, &[0x55, 0x1d, 0x13]),
            der_wrap(0x01, &[0xff]),
            der_wrap(0x04, &bc_leaf_val),
        ]);
        let ku_leaf_val = der_wrap(0x03, &[0x07, 0x80]); // digitalSignature
        let ku_leaf_ext = der_seq(&[
            der_wrap(0x06, &[0x55, 0x1d, 0x0f]),
            der_wrap(0x01, &[0xff]),
            der_wrap(0x04, &ku_leaf_val),
        ]);
        let san_val = der_seq(&[der_wrap(0x82, b"localhost")]);
        let san_ext = der_seq(&[
            der_wrap(0x06, &[0x55, 0x1d, 0x11]),
            der_wrap(0x04, &san_val),
        ]);
        let leaf_exts = der_wrap(0xa3, &der_seq(&[bc_leaf_ext, ku_leaf_ext, san_ext]));
        let leaf_tbs = der_seq(&[
            version,
            der_wrap(0x02, &[0x02]),
            ed25519_alg.clone(),
            ca_name,
            validity,
            leaf_name,
            leaf_spki,
            leaf_exts,
        ]);
        let leaf_sig = ca_kp.sign(&leaf_tbs);
        let leaf_der = der_seq(&[leaf_tbs, ed25519_alg, der_bit_string(leaf_sig.as_ref())]);

        (
            CertificateDer::from(ca_der),
            CertificateDer::from(leaf_der),
            PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_pkcs8.as_ref().to_vec())),
        )
    }

    fn make_quic_pair(
        client_h3_cfg: H3Config,
        server_h3_cfg: H3Config,
    ) -> (H3EndpointCore, H3EndpointCore, QuinnClientConfig) {
        let (ca_cert, leaf_cert, key) = make_test_ca_and_leaf_cert();

        let mut server_tls = rustls::ServerConfig::builder_with_provider(provider().clone())
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap()
            .with_no_client_auth()
            .with_single_cert(vec![leaf_cert, ca_cert.clone()], key)
            .unwrap();
        server_tls.alpn_protocols = vec![b"h3".to_vec()];
        let quic_server_crypto = QuicServerConfig::try_from(server_tls).unwrap();
        let mut server_cfg = QuinnServerConfig::with_crypto(Arc::new(quic_server_crypto));
        let mut transport = TransportConfig::default();
        transport.max_idle_timeout(Some(Duration::from_secs(30).try_into().unwrap()));
        server_cfg.transport_config(Arc::new(transport));

        let mut roots = RootCertStore::empty();
        roots.add(ca_cert).unwrap();
        let mut client_tls = rustls::ClientConfig::builder_with_provider(provider().clone())
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap()
            .with_root_certificates(roots)
            .with_no_client_auth();
        client_tls.alpn_protocols = vec![b"h3".to_vec()];
        let quic_client_crypto = QuicClientConfig::try_from(client_tls).unwrap();
        let client_cfg = QuinnClientConfig::new(Arc::new(quic_client_crypto));

        let client_ep = H3EndpointCore::new(
            H3Role::Client,
            Arc::new(EndpointConfig::default()),
            None,
            client_h3_cfg,
            false,
            Some([1u8; 32]),
        )
        .unwrap();
        let server_ep = H3EndpointCore::new(
            H3Role::Server,
            Arc::new(EndpointConfig::default()),
            Some(Arc::new(server_cfg)),
            server_h3_cfg,
            false,
            Some([2u8; 32]),
        )
        .unwrap();

        (client_ep, server_ep, client_cfg)
    }

    const CLIENT_ADDR: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 40_001);
    const SERVER_ADDR: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4433);

    #[allow(clippy::too_many_arguments)]
    fn pump_udp(
        client: &mut H3EndpointCore,
        server: &mut H3EndpointCore,
        now: &mut Instant,
        c_tx: &mut Vec<H3Transmit>,
        s_tx: &mut Vec<H3Transmit>,
        c_ev: &mut Vec<H3EndpointEvent>,
        s_ev: &mut Vec<H3EndpointEvent>,
        drop_every_n: Option<usize>,
        reorder_pairs: bool,
    ) {
        let mut pkt_counter = 0usize;
        for _ in 0..400 {
            let mut progressed = false;

            if !c_tx.is_empty() {
                let mut batch: VecDeque<H3Transmit> = c_tx.drain(..).collect();
                if reorder_pairs && batch.len() >= 2 {
                    batch.swap(0, 1);
                }
                while let Some(t) = batch.pop_front() {
                    progressed = true;
                    pkt_counter += 1;
                    if drop_every_n.is_some_and(|n| pkt_counter.is_multiple_of(n)) {
                        continue;
                    }
                    server.handle_datagram(
                        *now,
                        CLIENT_ADDR,
                        None,
                        t.ecn,
                        BytesMut::from(t.payload.as_ref()),
                        s_ev,
                        s_tx,
                    );
                }
            }

            if !s_tx.is_empty() {
                let mut batch: VecDeque<H3Transmit> = s_tx.drain(..).collect();
                if reorder_pairs && batch.len() >= 2 {
                    batch.swap(0, 1);
                }
                while let Some(t) = batch.pop_front() {
                    progressed = true;
                    pkt_counter += 1;
                    if drop_every_n.is_some_and(|n| pkt_counter.is_multiple_of(n)) {
                        continue;
                    }
                    client.handle_datagram(
                        *now,
                        SERVER_ADDR,
                        None,
                        t.ecn,
                        BytesMut::from(t.payload.as_ref()),
                        c_ev,
                        c_tx,
                    );
                }
            }

            if !progressed {
                // Step virtual clock to next timeout if packet loss occurred and retransmits are pending.
                let next_t = match (client.next_timeout(), server.next_timeout()) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                };
                if drop_every_n.is_some()
                    && let Some(t) = next_t
                    && t.saturating_duration_since(*now) <= Duration::from_secs(5)
                {
                    *now = t.max(*now + Duration::from_millis(1));
                    client.handle_timeouts(*now, c_ev, c_tx);
                    server.handle_timeouts(*now, s_ev, s_tx);
                    if !c_tx.is_empty() || !s_tx.is_empty() {
                        continue;
                    }
                }
                break;
            }
        }
    }

    fn make_h3_request(method: Method, path: &'static str) -> RequestHead {
        RequestHead::new(method, Piece::from_static(path.as_bytes()))
            .with_version(Version::Http3)
            .with_scheme(Scheme::Https)
            .with_authority(Authority::parse_static("localhost").unwrap())
    }

    #[test]
    fn role_discriminants_config_validation_and_alt_svc_parser() {
        for r in [H3Role::Client, H3Role::Server] {
            assert_eq!(H3Role::from_u8(r as u8), Some(r));
        }
        assert_eq!(H3Role::from_u8(2), None);

        assert_eq!(
            H3Config {
                max_connections: 0,
                ..H3Config::default()
            }
            .validate(),
            Err(H3ConfigError::ZeroMaxConnections)
        );
        assert_eq!(
            H3Config {
                max_field_section_size: 0,
                ..H3Config::default()
            }
            .validate(),
            Err(H3ConfigError::ZeroMaxFieldSectionSize)
        );

        assert_eq!(parse_alt_svc(b"clear"), Ok(Vec::new()));
        let parsed =
            parse_alt_svc(br#"h3=":443"; ma=86400; persist=1, h3-29="[::1]:8443"; ma=3600"#)
                .unwrap();
        assert_eq!(
            parsed,
            vec![
                AltSvcRecord {
                    alpn: Piece::from_static(b"h3"),
                    host: None,
                    port: 443,
                    max_age: Some(86_400),
                    persist: true,
                },
                AltSvcRecord {
                    alpn: Piece::from_static(b"h3-29"),
                    host: Some(Piece::from_static(b"[::1]")),
                    port: 8443,
                    max_age: Some(3600),
                    persist: false,
                },
            ]
        );
        assert_eq!(
            IgnoreAltSvcPolicy.on_alt_svc(&parsed),
            AltSvcDecision::Ignore
        );
        assert_eq!(parse_alt_svc(b""), Err(AltSvcError::Empty));
        assert_eq!(parse_alt_svc(b"h3=\":0\""), Err(AltSvcError::InvalidPort));
        assert_eq!(
            parse_alt_svc(b"h3=\"unclosed"),
            Err(AltSvcError::MalformedAuthority)
        );
    }

    #[test]
    fn h3_endpoint_loopback_multiplexed_four_shapes_and_trailers() {
        let (mut client, mut server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .expect("server connected");
        assert!(client.h3_conn(ch).unwrap().peer_settings_received());
        assert!(server.h3_conn(sh).unwrap().peer_settings_received());
        c_ev.clear();
        s_ev.clear();

        // 1. Unary GET.
        let s0 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Get, "/unary"),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        // 2. Bidi POST with streaming body + trailers.
        let s4 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Post, "/bidi"),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        client
            .send_data(
                ch,
                now,
                s4,
                PieceChain::single(Piece::from_static(b"client-chunk-1")),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        let mut req_tr = HeaderList::new();
        req_tr.push(
            HeaderName::from_static("x-req-tr").unwrap(),
            HeaderValue::from_static("done").unwrap(),
        );
        client
            .send_trailers(ch, now, s4, &req_tr, &mut c_ev, &mut c_tx)
            .unwrap();

        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::RequestHeaders { stream_id: 0, .. },
                ..
            }
        )));
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::Trailers { stream_id: 4, trailers },
                ..
            } if trailers.get_str("x-req-tr").map(HeaderValue::as_str) == Some("done")
        )));

        // Server sends 100 interim + 200 final + body + trailers on s0, and 201 + body on s4.
        server
            .send_interim_response(
                sh,
                now,
                s0,
                &ResponseHead::new(100).with_version(Version::Http3),
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        server
            .send_response(
                sh,
                now,
                s0,
                &ResponseHead::new(200).with_version(Version::Http3),
                false,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        server
            .send_data(
                sh,
                now,
                s0,
                PieceChain::single(Piece::from_static(b"server-stream-payload")),
                false,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        let mut resp_tr = HeaderList::new();
        resp_tr.push(
            HeaderName::from_static("grpc-status").unwrap(),
            HeaderValue::from_static("0").unwrap(),
        );
        server
            .send_trailers(sh, now, s0, &resp_tr, &mut s_ev, &mut s_tx)
            .unwrap();

        server
            .send_response(
                sh,
                now,
                s4,
                &ResponseHead::new(201).with_version(Version::Http3),
                false,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        server
            .send_data(
                sh,
                now,
                s4,
                PieceChain::single(Piece::from_static(b"bidi-reply")),
                true,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();

        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::InterimResponse { stream_id: 0, head },
                ..
            } if head.status == 100
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::Trailers { stream_id: 0, trailers },
                ..
            } if trailers.get_str("grpc-status").map(HeaderValue::as_str) == Some("0")
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamFinished { stream_id: 4 },
                ..
            }
        )));
    }

    #[test]
    fn simulated_packet_loss_and_reorder_complete_via_indexed_heap_virtual_timers() {
        let (mut client, mut server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        assert!(client.next_timeout().is_some());

        // Drop every 5th UDP packet and swap packet pairs while stepping virtual `Instant` via
        // `IndexedHeap<Instant>` PTO timers.
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            Some(5),
            true,
        );

        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .expect("handshake must survive packet loss + reorder");

        let sid = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Post, "/lossy"),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        let big_body = vec![0x55u8; 8192];
        client
            .send_data(
                ch,
                now,
                sid,
                PieceChain::single(Piece::from(big_body.clone())),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();

        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            Some(5),
            true,
        );

        let mut received = Vec::new();
        for ev in &s_ev {
            if let H3EndpointEvent::H3 {
                event: H3Event::Data { stream_id, data },
                ..
            } = ev
                && *stream_id == sid
            {
                received.extend_from_slice(data.as_slice());
            }
        }
        assert_eq!(received, big_body);
        server
            .send_response(
                sh,
                now,
                sid,
                &ResponseHead::new(200).with_version(Version::Http3),
                true,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            Some(5),
            true,
        );
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamFinished { stream_id },
                ..
            } if *stream_id == sid
        )));
    }

    #[test]
    fn out_of_order_connection_close_reclaims_handles_in_lockstep_with_endpoint() {
        let (mut client, mut server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        // Open 3 connections concurrently.
        let mut handles = Vec::new();
        for i in 0..3 {
            let h = client
                .connect(
                    now,
                    client_cfg.clone(),
                    SERVER_ADDR,
                    "localhost",
                    &mut c_ev,
                    &mut c_tx,
                )
                .unwrap();
            assert_eq!(h.0, i);
            handles.push(h);
            pump_udp(
                &mut client,
                &mut server,
                &mut now,
                &mut c_tx,
                &mut s_tx,
                &mut c_ev,
                &mut s_ev,
                None,
                false,
            );
        }
        assert_eq!(client.active_connections(), 3);
        assert_eq!(server.active_connections(), 3);

        // Close out-of-order: #1 first, then #0, then #2, advancing virtual time through drain!
        for &h in &[handles[1], handles[0], handles[2]] {
            client.close_connection(
                h,
                now,
                H3ErrorCode::NoError,
                Bytes::from_static(b"bye"),
                &mut c_ev,
                &mut c_tx,
            );
            pump_udp(
                &mut client,
                &mut server,
                &mut now,
                &mut c_tx,
                &mut s_tx,
                &mut c_ev,
                &mut s_ev,
                None,
                false,
            );
            // Step virtual clock until `h` drains cleanly via `poll_endpoint_events()`.
            for _ in 0..10 {
                if !client.contains_handle(h) {
                    break;
                }
                if let Some(t) = client.next_timeout() {
                    now = t.max(now + Duration::from_millis(1));
                    client.handle_timeouts(now, &mut c_ev, &mut c_tx);
                    server.handle_timeouts(now, &mut s_ev, &mut s_tx);
                }
            }
            assert!(!client.contains_handle(h), "handle {} must drain", h.0);
        }
        assert_eq!(client.active_connections(), 0);

        // Open a 4th connection: must reuse reclaimed slot without colliding or panicking!
        let h4 = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        assert!(h4.0 < 3, "Endpoint reused reclaimed slot: got {}", h4.0);
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        assert!(client.contains_handle(h4));
        assert_eq!(client.active_connections(), 1);
    }

    #[test]
    fn inclusive_goaway_critical_stream_close_and_content_length_mismatch() {
        let (mut client, mut server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg.clone(),
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .unwrap();

        // 1. Content-length mismatch on stream 0 -> H3_MESSAGE_ERROR reset without StreamFinished.
        let mut bad_cl_req = make_h3_request(Method::Post, "/bad-cl");
        bad_cl_req.headers.push(
            KnownHeader::ContentLength,
            HeaderValue::from_static("10").unwrap(),
        );
        let s0 = client
            .open_request(ch, now, &bad_cl_req, false, &mut c_ev, &mut c_tx)
            .unwrap();
        client
            .send_data(
                ch,
                now,
                s0,
                PieceChain::single(Piece::from_static(b"short")),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        s_ev.clear();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamReset {
                    stream_id: 0,
                    error: ProtocolError::MessageError,
                    ..
                },
                ..
            }
        )));
        assert!(!s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamFinished { stream_id: 0 },
                ..
            }
        )));

        // 2. Two-phase GOAWAY (>=): server freezes GOAWAY(4) after stream 0.
        server.start_graceful_shutdown(now, &mut s_ev, &mut s_tx);
        let reject_ge = server
            .finalize_graceful_shutdown(sh, now, &mut s_ev, &mut s_tx)
            .unwrap();
        assert_eq!(reject_ge, 4);

        // Client opens stream 4 BEFORE seeing GOAWAY(4) -> server rejects stream 4 (>= 4) with
        // H3_REQUEST_REJECTED and client sees guaranteed_unprocessed == true!
        let s4 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Get, "/rejected"),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        assert_eq!(s4, 4);
        c_ev.clear();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::GoAway { id: 4 },
                ..
            }
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamReset {
                    stream_id: 4,
                    error: ProtocolError::RefusedStream,
                    guaranteed_unprocessed: true,
                    ..
                },
                ..
            }
        )));

        // 3. Peer closing critical control stream -> H3_CLOSED_CRITICAL_STREAM (0x0104).
        let (mut c2, mut s2, cfg2) = make_quic_pair(H3Config::default(), H3Config::default());
        let mut c2_tx = Vec::new();
        let mut s2_tx = Vec::new();
        let mut c2_ev = Vec::new();
        let mut s2_ev = Vec::new();
        let ch2 = c2
            .connect(now, cfg2, SERVER_ADDR, "localhost", &mut c2_ev, &mut c2_tx)
            .unwrap();
        pump_udp(
            &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
        );
        // Client closes its own control uni stream (StreamId(2) on client) -> server MUST close
        // with H3_CLOSED_CRITICAL_STREAM!
        let ctrl_id = c2.h3_conn(ch2).unwrap().local_control.unwrap();
        c2.quic_conn_mut(ch2)
            .unwrap()
            .send_stream(ctrl_id)
            .finish()
            .unwrap();
        c2.drive_connection(ch2, now, 1, &mut c2_ev, &mut c2_tx);
        s2_ev.clear();
        pump_udp(
            &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
        );
        assert!(s2_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::ConnectionClosed {
                    error: ProtocolError::ClosedCriticalStream,
                    raw_code: 0x0104,
                },
                ..
            }
        )));
    }

    #[test]
    fn duplicate_critical_stream_grease_uni_stream_and_missing_settings_enforced() {
        let (mut client, mut server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .unwrap();

        // 1. Unknown/GREASE uni stream (0x21) from client is stopped cleanly WITHOUT closing conn.
        let grease_id = client
            .quic_conn_mut(ch)
            .unwrap()
            .streams()
            .open(Dir::Uni)
            .unwrap();
        let mut grease_bytes = Vec::new();
        encode_varint(0x21, &mut grease_bytes).unwrap();
        grease_bytes.extend_from_slice(b"grease-stream-data");
        client
            .quic_conn_mut(ch)
            .unwrap()
            .send_stream(grease_id)
            .write(&grease_bytes)
            .unwrap();
        client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        assert!(!server.h3_conn(sh).unwrap().is_closed());

        // 2. Duplicate Control uni stream (0x00) -> H3_STREAM_CREATION_ERROR (0x0103).
        let dup_ctrl = client
            .quic_conn_mut(ch)
            .unwrap()
            .streams()
            .open(Dir::Uni)
            .unwrap();
        let mut enc = H3FrameEncoder::new();
        let mut chain = PieceChain::empty();
        enc.encode_uni_stream_type(H3UniStreamType::Control as u64, &mut chain)
            .unwrap();
        let bytes: Vec<u8> = chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect();
        client
            .quic_conn_mut(ch)
            .unwrap()
            .send_stream(dup_ctrl)
            .write(&bytes)
            .unwrap();
        client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
        s_ev.clear();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::ConnectionClosed {
                    error: ProtocolError::StreamCreationError,
                    raw_code: 0x0103,
                },
                ..
            }
        )));
    }

    #[test]
    fn missing_initial_settings_and_data_before_headers_close_with_exact_h3_errors() {
        let mut now = Instant::now();

        // 1. Missing initial SETTINGS on control stream -> H3_MISSING_SETTINGS (0x010a).
        // Use a raw quinn_proto client endpoint so we can open Control(0x00) and send GOAWAY first.
        let (ca_cert, _, _) = make_test_ca_and_leaf_cert();
        let (_, mut server, client_cfg) = make_quic_pair(H3Config::default(), H3Config::default());
        let _ = ca_cert;
        let mut raw_client = quinn_proto::Endpoint::new(
            Arc::new(EndpointConfig::default()),
            None,
            false,
            Some([9u8; 32]),
        );
        let (ch, mut c_conn) = raw_client
            .connect(now, client_cfg, SERVER_ADDR, "localhost")
            .unwrap();
        let mut s_ev = Vec::new();
        let mut s_tx = Vec::new();
        let mut buf = Vec::new();
        let mut sent_bad_ctrl = false;

        for _ in 0..40 {
            while let Some(ep_ev) = c_conn.poll_endpoint_events() {
                if let Some(cev) = raw_client.handle_event(ch, ep_ev) {
                    c_conn.handle_event(cev);
                }
            }
            while let Some(ev) = c_conn.poll() {
                if matches!(ev, quinn_proto::Event::Connected) && !sent_bad_ctrl {
                    sent_bad_ctrl = true;
                    let ctrl = c_conn.streams().open(Dir::Uni).unwrap();
                    let mut enc = H3FrameEncoder::new();
                    let mut chain = PieceChain::empty();
                    enc.encode_uni_stream_type(H3UniStreamType::Control as u64, &mut chain)
                        .unwrap();
                    // Send GOAWAY before SETTINGS!
                    enc.encode_goaway(0, &mut chain).unwrap();
                    let raw: Vec<u8> = chain
                        .iter()
                        .flat_map(|p| p.as_slice().iter().copied())
                        .collect();
                    c_conn.send_stream(ctrl).write(&raw).unwrap();
                }
            }
            let mut progressed = false;
            while let Some(t) = {
                buf.clear();
                c_conn.poll_transmit(now, 1, &mut buf)
            } {
                progressed = true;
                server.handle_datagram(
                    now,
                    CLIENT_ADDR,
                    None,
                    t.ecn,
                    BytesMut::from(&buf[..t.size]),
                    &mut s_ev,
                    &mut s_tx,
                );
            }
            for t in s_tx.drain(..) {
                progressed = true;
                let mut resp = Vec::new();
                if let Some(quinn_proto::DatagramEvent::ConnectionEvent(_, cev)) = raw_client
                    .handle(
                        now,
                        SERVER_ADDR,
                        None,
                        t.ecn,
                        BytesMut::from(t.payload.as_ref()),
                        &mut resp,
                    )
                {
                    c_conn.handle_event(cev);
                }
            }
            if !progressed {
                break;
            }
        }
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::ConnectionClosed {
                    error: ProtocolError::MissingSettings,
                    raw_code: 0x010a,
                },
                ..
            }
        )));

        // 2. DATA before HEADERS on a request stream -> H3_FRAME_UNEXPECTED (0x0105).
        let (mut c2, mut s2, cfg2) = make_quic_pair(H3Config::default(), H3Config::default());
        let mut c2_tx = Vec::new();
        let mut s2_tx = Vec::new();
        let mut c2_ev = Vec::new();
        let mut s2_ev = Vec::new();
        let ch2 = c2
            .connect(now, cfg2, SERVER_ADDR, "localhost", &mut c2_ev, &mut c2_tx)
            .unwrap();
        pump_udp(
            &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
        );
        let raw_bi = c2
            .quic_conn_mut(ch2)
            .unwrap()
            .streams()
            .open(Dir::Bi)
            .unwrap();
        let mut enc = H3FrameEncoder::new();
        let mut chain = PieceChain::empty();
        enc.encode_data(PieceChain::single(Piece::from_static(b"early")), &mut chain)
            .unwrap();
        let data_wire: Vec<u8> = chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect();
        c2.quic_conn_mut(ch2)
            .unwrap()
            .send_stream(raw_bi)
            .write(&data_wire)
            .unwrap();
        c2.drive_connection(ch2, now, 1, &mut c2_ev, &mut c2_tx);
        s2_ev.clear();
        pump_udp(
            &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
        );
        assert!(s2_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::ConnectionClosed {
                    error: ProtocolError::FrameUnexpected,
                    raw_code: 0x0105,
                },
                ..
            }
        )));
    }

    #[test]
    fn demand_driven_recv_credit_and_dynamic_qpack_work_end_to_end_over_quic() {
        let cfg = H3Config {
            qpack_max_table_capacity: 4096,
            qpack_blocked_streams: 4,
            initial_stream_recv_credit_bytes: 64,
            ..H3Config::default()
        };
        let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .unwrap();
        s_ev.clear();

        // Client sends a 512-byte body with custom header (inserted into dynamic QPACK table).
        let mut req = make_h3_request(Method::Post, "/credit-test");
        req.headers.push(
            HeaderName::from_static("x-dyn-quic").unwrap(),
            HeaderValue::from_static("hello-dynamic-qpack").unwrap(),
        );
        let s0 = client
            .open_request(ch, now, &req, false, &mut c_ev, &mut c_tx)
            .unwrap();
        let payload = vec![b'q'; 512];
        client
            .send_data(
                ch,
                now,
                s0,
                PieceChain::single(Piece::from(payload.clone())),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();

        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        // Because initial_stream_recv_credit_bytes == 64, server MUST NOT have finished reading
        // the 512-byte body yet!
        assert!(!s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamFinished { stream_id: 0 },
                ..
            }
        )));

        // Replenish receive credit -> server resumes reading from quinn_proto::RecvStream and finishes!
        server.credit_stream_recv(sh, now, s0, 2048, &mut s_ev, &mut s_tx);
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::RequestHeaders { stream_id: 0, head },
                ..
            } if head.headers.get_str("x-dyn-quic").map(HeaderValue::as_str) == Some("hello-dynamic-qpack")
        )));
        let mut got_body = Vec::new();
        for ev in &s_ev {
            if let H3EndpointEvent::H3 {
                event: H3Event::Data { stream_id: 0, data },
                ..
            } = ev
            {
                got_body.extend_from_slice(data.as_slice());
            }
        }
        assert_eq!(got_body, payload);
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamFinished { stream_id: 0 },
                ..
            }
        )));
    }

    #[test]
    fn qpack_unblock_drains_buffered_data_and_trailers_before_reading_fin() {
        let cfg = H3Config {
            qpack_max_table_capacity: 4096,
            qpack_blocked_streams: 4,
            ..H3Config::default()
        };
        let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        s_ev.clear();

        // Build a QPACK-blocked request header block (RIC=1) + DATA + trailers using a standalone
        // encoder, and transmit the entire bidi stream BEFORE sending the QPACK encoder stream
        // bytes so `DATA` and `trailers` sit buffered in `recv_parser` behind the blocked HEADERS.
        let mut qenc = QpackEncoder::new(4096);
        let mut qenc_stream_bytes = Vec::new();
        qenc.set_peer_settings(4096, 4, &mut qenc_stream_bytes);
        let mut req = make_h3_request(Method::Post, "/unblock-buffered");
        req.headers.push(
            HeaderName::from_static("x-unblock-hdr").unwrap(),
            HeaderValue::from_static("arrived-late").unwrap(),
        );
        let raw_bi = client
            .quic_conn_mut(ch)
            .unwrap()
            .streams()
            .open(Dir::Bi)
            .unwrap();
        let hblock = qenc.encode_request(raw_bi.into(), &req, &mut qenc_stream_bytes);
        let mut tr = HeaderList::new();
        tr.push(
            HeaderName::from_static("x-tail").unwrap(),
            HeaderValue::from_static("ok").unwrap(),
        );
        let tblock = qenc.encode_trailers(raw_bi.into(), &tr, &mut qenc_stream_bytes);

        let mut fenc = H3FrameEncoder::new();
        let mut chain = PieceChain::empty();
        fenc.encode_headers(hblock, &mut chain).unwrap();
        fenc.encode_data(
            PieceChain::single(Piece::from_static(b"buffered-behind-blocked")),
            &mut chain,
        )
        .unwrap();
        fenc.encode_headers(tblock, &mut chain).unwrap();
        let wire: Vec<u8> = chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect();

        {
            let q = client.quic_conn_mut(ch).unwrap();
            q.send_stream(raw_bi).write(&wire).unwrap();
            q.send_stream(raw_bi).finish().unwrap();
        }
        client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        // Server must be blocked on QPACK and have NOT delivered RequestHeaders or Data yet.
        assert!(!s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::RequestHeaders { .. }
                    | H3Event::Data { .. }
                    | H3Event::ConnectionClosed { .. },
                ..
            }
        )));

        // Now deliver the QPACK encoder stream bytes on the client's QPACK encoder uni stream.
        let qenc_id = client.h3_conn(ch).unwrap().local_qpack_enc.unwrap();
        client
            .quic_conn_mut(ch)
            .unwrap()
            .send_stream(qenc_id)
            .write(&qenc_stream_bytes)
            .unwrap();
        client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        let sid: u64 = raw_bi.into();
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::RequestHeaders { stream_id, head },
                ..
            } if *stream_id == sid
                && head.headers.get_str("x-unblock-hdr").map(HeaderValue::as_str) == Some("arrived-late")
        )));
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::Data { stream_id, data },
                ..
            } if *stream_id == sid && data.as_slice() == b"buffered-behind-blocked"
        )));
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::Trailers { stream_id, trailers },
                ..
            } if *stream_id == sid && trailers.get_str("x-tail").map(HeaderValue::as_str) == Some("ok")
        )));
        assert!(s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamFinished { stream_id },
                ..
            } if *stream_id == sid
        )));
        assert!(!s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::ConnectionClosed { .. },
                ..
            }
        )));
    }

    #[test]
    fn stop_sending_stops_only_send_half_and_preserves_early_413_response() {
        let (mut client, mut server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .unwrap();
        c_ev.clear();
        s_ev.clear();

        // Client starts streaming upload (end_stream = false).
        let s0 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Post, "/upload"),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        client
            .send_data(
                ch,
                now,
                s0,
                PieceChain::single(Piece::from_static(b"partial-upload")),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        // Server rejects upload early: sends STOP_SENDING(H3_NO_ERROR) on recv half PLUS a 413
        // response + body on send half!
        let srv_stream_id = {
            let h3 = server.h3_conn(sh).unwrap();
            let slot = *h3.stream_map.get(&s0).unwrap();
            h3.streams.get(slot).unwrap().stream_id
        };
        server
            .quic_conn_mut(sh)
            .unwrap()
            .recv_stream(srv_stream_id)
            .stop(H3ErrorCode::NoError.to_varint())
            .unwrap();
        server
            .send_response(
                sh,
                now,
                s0,
                &ResponseHead::new(413).with_version(Version::Http3),
                false,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        server
            .send_data(
                sh,
                now,
                s0,
                PieceChain::single(Piece::from_static(b"payload too large")),
                true,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();

        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        // Client MUST report SendStopped AND still receive the complete 413 response + body + FIN!
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::SendStopped {
                    stream_id,
                    raw_code: 0x0100,
                    ..
                },
                ..
            } if *stream_id == s0
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::ResponseHeaders { stream_id, head },
                ..
            } if *stream_id == s0 && head.status == 413
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::Data { stream_id, data },
                ..
            } if *stream_id == s0 && data.as_slice() == b"payload too large"
        )));
        assert!(c_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamFinished { stream_id },
                ..
            } if *stream_id == s0
        )));
    }

    #[test]
    fn client_rejects_non_empty_data_on_204_and_304_responses() {
        for status in [204u16, 304u16] {
            let (mut client, mut server, client_cfg) =
                make_quic_pair(H3Config::default(), H3Config::default());
            let mut now = Instant::now();
            let mut c_tx = Vec::new();
            let mut s_tx = Vec::new();
            let mut c_ev = Vec::new();
            let mut s_ev = Vec::new();

            let ch = client
                .connect(
                    now,
                    client_cfg,
                    SERVER_ADDR,
                    "localhost",
                    &mut c_ev,
                    &mut c_tx,
                )
                .unwrap();
            pump_udp(
                &mut client,
                &mut server,
                &mut now,
                &mut c_tx,
                &mut s_tx,
                &mut c_ev,
                &mut s_ev,
                None,
                false,
            );
            let sh = s_ev
                .iter()
                .find_map(|e| match e {
                    H3EndpointEvent::Connected { handle } => Some(*handle),
                    _ => None,
                })
                .unwrap();
            c_ev.clear();

            let s0 = client
                .open_request(
                    ch,
                    now,
                    &make_h3_request(Method::Get, "/no-body"),
                    true,
                    &mut c_ev,
                    &mut c_tx,
                )
                .unwrap();
            pump_udp(
                &mut client,
                &mut server,
                &mut now,
                &mut c_tx,
                &mut s_tx,
                &mut c_ev,
                &mut s_ev,
                None,
                false,
            );

            // Server writes raw 204/304 HEADERS + illegal non-empty DATA directly onto the stream.
            let srv_stream_id = {
                let h3 = server.h3_conn(sh).unwrap();
                let slot = *h3.stream_map.get(&s0).unwrap();
                h3.streams.get(slot).unwrap().stream_id
            };
            let mut qenc = QpackEncoder::new(0);
            let mut enc_out = Vec::new();
            let rblock = qenc.encode_response(
                s0,
                &ResponseHead::new(status).with_version(Version::Http3),
                &mut enc_out,
            );
            let mut fenc = H3FrameEncoder::new();
            let mut chain = PieceChain::empty();
            fenc.encode_headers(rblock, &mut chain).unwrap();
            fenc.encode_data(
                PieceChain::single(Piece::from_static(b"forbidden-body")),
                &mut chain,
            )
            .unwrap();
            let wire: Vec<u8> = chain
                .iter()
                .flat_map(|p| p.as_slice().iter().copied())
                .collect();
            {
                let q = server.quic_conn_mut(sh).unwrap();
                q.send_stream(srv_stream_id).write(&wire).unwrap();
                q.send_stream(srv_stream_id).finish().unwrap();
            }
            server.drive_connection(sh, now, 1, &mut s_ev, &mut s_tx);
            pump_udp(
                &mut client,
                &mut server,
                &mut now,
                &mut c_tx,
                &mut s_tx,
                &mut c_ev,
                &mut s_ev,
                None,
                false,
            );

            assert!(
                c_ev.iter().any(|e| matches!(
                    e,
                    H3EndpointEvent::H3 {
                        event: H3Event::StreamReset {
                            stream_id,
                            raw_code,
                            ..
                        },
                        ..
                    } if *stream_id == s0 && *raw_code == H3ErrorCode::MessageError as u64
                )),
                "status {status} with non-empty DATA must reset stream with H3_MESSAGE_ERROR"
            );
            assert!(
                !c_ev.iter().any(|e| matches!(
                    e,
                    H3EndpointEvent::H3 {
                        event: H3Event::Data { stream_id, .. },
                        ..
                    } if *stream_id == s0
                )),
                "forbidden DATA for status {status} must not be delivered"
            );
        }
    }

    #[test]
    fn open_request_rejected_while_handshaking_when_0rtt_disabled() {
        let (mut client, _server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let now = Instant::now();
        let mut c_tx = Vec::new();
        let mut c_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        assert!(client.quic_conn_mut(ch).unwrap().is_handshaking());
        assert_eq!(
            client.open_request(
                ch,
                now,
                &make_h3_request(Method::Get, "/before-handshake"),
                true,
                &mut c_ev,
                &mut c_tx,
            ),
            Err(H3SendError::InvalidStreamState(0))
        );
    }
}
