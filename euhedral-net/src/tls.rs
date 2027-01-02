//! TLS 1.2/1.3 configuration, sans-IO handshake driver, race-free Linux kTLS (`SOL_TLS`)
//! cutover state machine, post-handshake control-record handling, and QUIC crypto bridges.
//!
//! Higher layers obtain the process-wide immutable [`CryptoProvider`] through [`provider`].
//! All trust anchors, ALPN protocols, protocol versions, offload modes, and retirement budgets
//! are explicitly supplied by the caller (`ES-5`, `ES-11`): this module ships zero implicit root
//! certificates and zero hidden security policy.

use std::error::Error;
use std::fmt;
use std::io::{self, Cursor, Read, Write};
use std::mem::replace;
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use bytes::{Buf, Bytes, BytesMut};
#[cfg(any(target_os = "linux", target_os = "android", windows))]
use euhedral_io::{AsyncIo, KtlsCipherInfo, KtlsProbe, KtlsSock, OwnedSock, TlsRecordType};
#[cfg(feature = "http3")]
pub use quinn_proto::crypto::rustls::{QuicClientConfig, QuicServerConfig};
use rustls::client::Resumption;
use rustls::client::danger::ServerCertVerifier;
use rustls::crypto::{CryptoProvider, aws_lc_rs};
use rustls::server::ResolvesServerCert;
use rustls::server::danger::ClientCertVerifier;
use rustls::{
    CipherSuite, ClientConfig, ClientConnection, Connection, ConnectionTrafficSecrets,
    ExtractedSecrets, ProtocolVersion, RootCertStore, ServerConfig, ServerConnection,
    SupportedCipherSuite, SupportedProtocolVersion,
};
use rustls_pki_types::{CertificateDer, PrivateKeyDer, ServerName};

use crate::piece::Piece;
use crate::proto::TlsCloseKind;

/// Two-byte TLS alert payload for graceful `close_notify` (`[level=warning(1), desc=close_notify(0)]`).
pub const CLOSE_NOTIFY_ALERT: [u8; 2] = [1, 0];

/// Two-byte TLS alert payload for fatal `unexpected_message` (`[level=fatal(2), desc=unexpected_message(10)]`).
pub const UNEXPECTED_MESSAGE_ALERT: [u8; 2] = [2, 10];

/// Default maximum post-handshake TLS 1.3 `NewSessionTicket` messages accepted per connection.
pub const DEFAULT_MAX_POST_HANDSHAKE_TICKETS: usize = 8;

/// Default proactive TX record retirement threshold for kTLS (`2^23`), staying well below
/// RFC 8446 section 5.5's `2^24.5` AES-GCM confidentiality limit.
pub const DEFAULT_KTLS_TX_REKEY_RETIRE_RECORDS: u64 = 1 << 23;

/// Maximum permitted `ktls_tx_rekey_retire_records` value (`2^24 - 1`, strictly `< 2^24`).
pub const MAX_KTLS_TX_REKEY_RETIRE_RECORDS: u64 = (1 << 24) - 1;

const TLS_RECORD_HEADER_LEN: usize = 5;
const MAX_TLS_RECORD_PAYLOAD: usize = 16_384 + 2_048;

const TLS13_HANDSHAKE_NEW_SESSION_TICKET: u8 = 4;
const TLS13_HANDSHAKE_KEY_UPDATE: u8 = 24;

/// Process-wide immutable TLS cryptographic provider.
///
/// Initialized once on first call via `OnceLock` and never mutated afterward; subsequent reads are
/// a single acquire load with no locks or heap allocations.
static PROVIDER: OnceLock<Arc<CryptoProvider>> = OnceLock::new();

/// Returns the shared process-wide [`CryptoProvider`] for TLS 1.2 and TLS 1.3 connections.
///
/// Thread-safe and lock-free after first initialization. Does not panic or allocate on steady-state
/// calls.
#[inline]
pub fn provider() -> &'static Arc<CryptoProvider> {
    PROVIDER.get_or_init(|| Arc::new(aws_lc_rs::default_provider()))
}

/// Hardware/kernel TLS offload policy for TCP TLS connections.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TlsOffloadMode {
    /// Attempt bidirectional Linux kTLS (`TLS_TX` + `TLS_RX`) when kernel and cipher support it;
    /// fall back seamlessly per socket to userspace `rustls`.
    #[default]
    Auto = 0,
    /// Require bidirectional Linux kTLS on every TCP TLS connection; fail the handshake with
    /// [`TlsError::KtlsUnavailable`] if the kernel or negotiated cipher cannot enable kTLS.
    RequireKtls = 1,
    /// Always run TLS record encryption and decryption in userspace via `rustls` (supports live
    /// mid-stream TLS 1.3 `KeyUpdate` without connection retirement).
    UserspaceOnly = 2,
}

impl TlsOffloadMode {
    /// Decodes a [`TlsOffloadMode`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Auto),
            1 => Some(Self::RequireKtls),
            2 => Some(Self::UserspaceOnly),
            _ => None,
        }
    }
}

/// Application-Layer Protocol Negotiation (ALPN) protocol identifier.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AlpnProtocol {
    /// HTTP/3 over QUIC (`b"h3"`).
    Http3 = 0,
    /// HTTP/2 over TCP TLS (`b"h2"`).
    Http2 = 1,
    /// HTTP/1.1 over TCP TLS (`b"http/1.1"`).
    Http11 = 2,
}

impl AlpnProtocol {
    /// Decodes an [`AlpnProtocol`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Http3),
            1 => Some(Self::Http2),
            2 => Some(Self::Http11),
            _ => None,
        }
    }

    /// Returns the exact ALPN wire protocol bytes (`b"h3"`, `b"h2"`, or `b"http/1.1"`).
    #[inline]
    pub const fn as_wire_bytes(self) -> &'static [u8] {
        match self {
            Self::Http3 => b"h3",
            Self::Http2 => b"h2",
            Self::Http11 => b"http/1.1",
        }
    }

    /// Parses an ALPN wire token into an [`AlpnProtocol`].
    #[inline]
    pub fn from_wire_bytes(wire: &[u8]) -> Option<Self> {
        match wire {
            b"h3" => Some(Self::Http3),
            b"h2" => Some(Self::Http2),
            b"http/1.1" => Some(Self::Http11),
            _ => None,
        }
    }
}

impl From<AlpnProtocol> for Bytes {
    fn from(protocol: AlpnProtocol) -> Self {
        Self::from_static(protocol.as_wire_bytes())
    }
}

/// Supported TLS protocol versions configurable on [`TlsClientOptions`] and [`TlsServerOptions`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TlsProtocolVersion {
    /// TLS 1.2 (TCP only).
    Tls12 = 0,
    /// TLS 1.3 (TCP and QUIC).
    Tls13 = 1,
}

impl TlsProtocolVersion {
    /// Decodes a [`TlsProtocolVersion`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Tls12),
            1 => Some(Self::Tls13),
            _ => None,
        }
    }

    #[inline]
    const fn to_rustls(self) -> &'static SupportedProtocolVersion {
        match self {
            Self::Tls12 => &rustls::version::TLS12,
            Self::Tls13 => &rustls::version::TLS13,
        }
    }
}

/// Explicit caller-supplied trust verification for [`TlsClientConfig`].
///
/// No default or implicit OS/bundled root store is provided.
#[derive(Clone, Debug)]
pub enum ClientTrust {
    /// Verify server certificates against a caller-constructed [`RootCertStore`].
    RootStore(Arc<RootCertStore>),
    /// Verify server certificates using a custom [`ServerCertVerifier`].
    CustomVerifier(Arc<dyn ServerCertVerifier>),
}

/// Optional mTLS client certificate chain and private key.
pub struct ClientIdentity {
    pub certs: Vec<CertificateDer<'static>>,
    pub key: PrivateKeyDer<'static>,
}

impl fmt::Debug for ClientIdentity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientIdentity")
            .field("cert_count", &self.certs.len())
            .field("key", &"[REDACTED]")
            .finish()
    }
}

/// Certificate and private key source for [`TlsServerConfig`].
pub enum ServerCertSource {
    /// Single certificate chain and private key for all handshakes.
    Single {
        certs: Vec<CertificateDer<'static>>,
        key: PrivateKeyDer<'static>,
    },
    /// Dynamic SNI-aware certificate resolver.
    Resolver(Arc<dyn ResolvesServerCert>),
}

impl fmt::Debug for ServerCertSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Single { certs, .. } => f
                .debug_struct("Single")
                .field("cert_count", &certs.len())
                .field("key", &"[REDACTED]")
                .finish(),
            Self::Resolver(_) => f.write_str("Resolver([ResolvesServerCert])"),
        }
    }
}

/// Validation error returned when building [`TlsClientConfig`] or [`TlsServerConfig`].
#[derive(Debug)]
pub enum TlsConfigError {
    /// HTTP configurations must contain at least one protocol.
    EmptyAlpnProtocols,
    /// A TCP wire identifier must contain 1 to 255 bytes.
    InvalidAlpnLength(usize),
    /// Duplicate identifier in a TCP wire offer.
    DuplicateWireAlpn(Bytes),
    /// The encoded ALPN extension would exceed its two-byte length field.
    AlpnListTooLong(usize),
    /// `alpn_protocols` listed the same protocol more than once.
    DuplicateAlpnProtocol(AlpnProtocol),
    /// `AlpnProtocol::Http3` is only valid on QUIC/UDP configs, not TCP TLS configs.
    Http3NotAllowedOnTcp,
    /// QUIC TLS configs accept only `AlpnProtocol::Http3`.
    NonHttp3NotAllowedOnQuic(AlpnProtocol),
    /// `tls_versions` must contain at least one protocol version.
    EmptyTlsVersions,
    /// QUIC TLS requires TLS 1.3 exclusively.
    QuicRequiresTls13Only,
    /// `ktls_tx_rekey_retire_records` must lie in `1..=MAX_KTLS_TX_REKEY_RETIRE_RECORDS`.
    InvalidKtlsTxRetireRecords(u64),
    /// Underlying `rustls` configuration builder rejected the certificates or parameters.
    Rustls(rustls::Error),
    /// Underlying QUIC crypto configuration error.
    #[cfg(feature = "http3")]
    QuicCrypto(String),
}

impl fmt::Display for TlsConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyAlpnProtocols => f.write_str("alpn_protocols must not be empty"),
            Self::InvalidAlpnLength(n) => write!(f, "ALPN identifier length {n} outside 1..=255"),
            Self::DuplicateWireAlpn(token) => write!(f, "duplicate ALPN identifier {token:?}"),
            Self::AlpnListTooLong(n) => write!(f, "ALPN extension length {n} exceeds 65535"),
            Self::DuplicateAlpnProtocol(p) => {
                write!(f, "duplicate ALPN protocol in configuration: {p:?}")
            }
            Self::Http3NotAllowedOnTcp => {
                f.write_str("AlpnProtocol::Http3 is not valid on a TCP TLS config")
            }
            Self::NonHttp3NotAllowedOnQuic(p) => {
                write!(f, "non-HTTP/3 ALPN protocol {p:?} is not valid on QUIC")
            }
            Self::EmptyTlsVersions => f.write_str("tls_versions must not be empty"),
            Self::QuicRequiresTls13Only => {
                f.write_str("QUIC requires TlsProtocolVersion::Tls13 only")
            }
            Self::InvalidKtlsTxRetireRecords(v) => write!(
                f,
                "ktls_tx_rekey_retire_records must be in 1..={MAX_KTLS_TX_REKEY_RETIRE_RECORDS}, got {v}"
            ),
            Self::Rustls(err) => write!(f, "rustls configuration error: {err}"),
            #[cfg(feature = "http3")]
            Self::QuicCrypto(msg) => write!(f, "QUIC TLS configuration error: {msg}"),
        }
    }
}

impl Error for TlsConfigError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Rustls(err) => Some(err),
            _ => None,
        }
    }
}

/// Errors produced during sans-IO TLS handshakes, kTLS cutover, or post-handshake record handling.
#[derive(Debug)]
pub enum TlsError {
    /// Protocol or cryptographic failure reported by `rustls`.
    Rustls(rustls::Error),
    /// Underlying I/O error.
    Io(io::Error),
    /// Kernel TLS was required (`TlsOffloadMode::RequireKtls`) or failed after secret extraction.
    KtlsUnavailable(String),
    /// Incoming 5-byte TLS record header advertised an out-of-range length.
    InvalidRecordHeader { length: u16 },
    /// Negotiated ALPN wire token was not among the configured allowed ALPN protocols.
    UnconfiguredAlpn(Vec<u8>),
    /// A peer omitted ALPN when the TCP application required negotiation.
    MissingAlpn,
    /// Peer sent a non-`close_notify` TLS alert with description code `desc`.
    Alert(u8),
    /// Peer exceeded `max_post_handshake_tickets` `NewSessionTicket` messages.
    TooManyTlsTickets { max: usize },
    /// Unexpected TLS record type arrived on a kTLS socket.
    UnexpectedTlsRecord(u8),
    /// Operation is invalid in the driver's current [`TlsPhase`].
    InvalidState(&'static str),
}

impl fmt::Display for TlsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rustls(err) => write!(f, "TLS error: {err}"),
            Self::Io(err) => write!(f, "TLS I/O error: {err}"),
            Self::KtlsUnavailable(msg) => write!(f, "kTLS unavailable: {msg}"),
            Self::InvalidRecordHeader { length } => {
                write!(
                    f,
                    "invalid TLS record length {length} (max {MAX_TLS_RECORD_PAYLOAD})"
                )
            }
            Self::MissingAlpn => f.write_str("peer did not negotiate a required ALPN protocol"),
            Self::UnconfiguredAlpn(raw) => write!(f, "unconfigured ALPN protocol: {raw:?}"),
            Self::Alert(desc) => write!(f, "peer sent TLS alert description {desc}"),
            Self::TooManyTlsTickets { max } => {
                write!(f, "peer exceeded max_post_handshake_tickets ({max})")
            }
            Self::UnexpectedTlsRecord(ty) => write!(f, "unexpected TLS record content type {ty}"),
            Self::InvalidState(msg) => write!(f, "invalid TLS state: {msg}"),
        }
    }
}

impl Error for TlsError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Rustls(err) => Some(err),
            Self::Io(err) => Some(err),
            _ => None,
        }
    }
}

fn validate_http_alpn(
    alpn_protocols: &[AlpnProtocol],
    for_quic: bool,
) -> Result<(), TlsConfigError> {
    if alpn_protocols.is_empty() {
        return Err(TlsConfigError::EmptyAlpnProtocols);
    }
    for (idx, &proto) in alpn_protocols.iter().enumerate() {
        if alpn_protocols[..idx].contains(&proto) {
            return Err(TlsConfigError::DuplicateAlpnProtocol(proto));
        }
        if for_quic {
            if proto != AlpnProtocol::Http3 {
                return Err(TlsConfigError::NonHttp3NotAllowedOnQuic(proto));
            }
        } else if proto == AlpnProtocol::Http3 {
            return Err(TlsConfigError::Http3NotAllowedOnTcp);
        }
    }

    Ok(())
}

/// Immutable negotiation policy shared by all drivers created from a configuration.
#[derive(Clone, Debug)]
struct AlpnPolicy {
    offered: Arc<[Bytes]>,
    required: bool,
    for_quic: bool,
}

impl AlpnPolicy {
    fn http(protocols: &[AlpnProtocol], for_quic: bool) -> Result<Self, TlsConfigError> {
        validate_http_alpn(protocols, for_quic)?;
        Ok(Self {
            offered: protocols.iter().copied().map(Bytes::from).collect(),
            required: false,
            for_quic,
        })
    }

    fn tcp(protocols: &[Bytes]) -> Result<Self, TlsConfigError> {
        validate_tcp_alpn(protocols)?;
        Ok(Self {
            offered: Arc::from(protocols),
            required: !protocols.is_empty(),
            for_quic: false,
        })
    }

    fn negotiated(&self, raw: Option<&[u8]>) -> Result<Option<Bytes>, TlsError> {
        match raw {
            None if self.required => Err(TlsError::MissingAlpn),
            None => Ok(None),
            Some(token) => self
                .offered
                .iter()
                .find(|p| p.as_ref() == token)
                .cloned()
                .map(Some)
                .ok_or_else(|| TlsError::UnconfiguredAlpn(token.to_vec())),
        }
    }
}

fn validate_tcp_alpn(protocols: &[Bytes]) -> Result<(), TlsConfigError> {
    let mut seen = std::collections::HashSet::new();
    // The extension includes a two-byte list length and a one-byte length per name.
    let mut len = 2;
    for token in protocols {
        if !(1..=255).contains(&token.len()) {
            return Err(TlsConfigError::InvalidAlpnLength(token.len()));
        }
        len += 1 + token.len();
        if len > usize::from(u16::MAX) {
            return Err(TlsConfigError::AlpnListTooLong(len));
        }
        if token.as_ref() == AlpnProtocol::Http3.as_wire_bytes() {
            return Err(TlsConfigError::Http3NotAllowedOnTcp);
        }
        if !seen.insert(token) {
            return Err(TlsConfigError::DuplicateWireAlpn(token.clone()));
        }
    }
    Ok(())
}

fn validate_common_tls_options(
    tls_versions: &[TlsProtocolVersion],
    ktls_tx_rekey_retire_records: u64,
    for_quic: bool,
) -> Result<Vec<&'static SupportedProtocolVersion>, TlsConfigError> {
    if tls_versions.is_empty() {
        return Err(TlsConfigError::EmptyTlsVersions);
    }
    if for_quic && (tls_versions.len() != 1 || tls_versions[0] != TlsProtocolVersion::Tls13) {
        return Err(TlsConfigError::QuicRequiresTls13Only);
    }
    if ktls_tx_rekey_retire_records == 0
        || ktls_tx_rekey_retire_records > MAX_KTLS_TX_REKEY_RETIRE_RECORDS
    {
        return Err(TlsConfigError::InvalidKtlsTxRetireRecords(
            ktls_tx_rekey_retire_records,
        ));
    }

    let mut versions = Vec::with_capacity(tls_versions.len());
    for &v in tls_versions {
        let rv = v.to_rustls();
        if !versions
            .iter()
            .any(|existing: &&SupportedProtocolVersion| existing.version == rv.version)
        {
            versions.push(rv);
        }
    }
    Ok(versions)
}

/// Caller-supplied options for constructing a validated [`TlsClientConfig`].
#[derive(Debug)]
pub struct TlsClientOptions<P = AlpnProtocol> {
    pub trust: ClientTrust,
    pub alpn_protocols: Vec<P>,
    pub tls_versions: Vec<TlsProtocolVersion>,
    pub identity: Option<ClientIdentity>,
    pub enable_sni: bool,
    pub session_resumption_capacity: usize,
    pub enable_0rtt: bool,
    pub max_post_handshake_tickets: usize,
    pub ktls_tx_rekey_retire_records: u64,
    pub handshake_limit: Option<Duration>,
    pub offload: TlsOffloadMode,
}

impl TlsClientOptions {
    /// Creates client TLS options with explicit `trust` and standard TCP defaults (`[Http2, Http11]`,
    /// TLS 1.3 + TLS 1.2, 0-RTT disabled, `TlsOffloadMode::Auto`).
    pub fn new(trust: ClientTrust) -> Self {
        Self::defaults(trust, vec![AlpnProtocol::Http2, AlpnProtocol::Http11])
    }

    /// Standalone TCP TLS. An empty list omits ALPN. A nonempty list requires a match.
    pub fn new_tcp(trust: ClientTrust, alpn_protocols: Vec<Bytes>) -> TlsClientOptions<Bytes> {
        TlsClientOptions::defaults(trust, alpn_protocols)
    }
}

impl<P> TlsClientOptions<P> {
    fn defaults(trust: ClientTrust, alpn_protocols: Vec<P>) -> Self {
        Self {
            trust,
            alpn_protocols,
            tls_versions: vec![TlsProtocolVersion::Tls13, TlsProtocolVersion::Tls12],
            identity: None,
            enable_sni: true,
            session_resumption_capacity: 256,
            enable_0rtt: false,
            max_post_handshake_tickets: DEFAULT_MAX_POST_HANDSHAKE_TICKETS,
            ktls_tx_rekey_retire_records: DEFAULT_KTLS_TX_REKEY_RETIRE_RECORDS,
            handshake_limit: None,
            offload: TlsOffloadMode::Auto,
        }
    }
}

/// Validated, immutable client TLS configuration.
#[derive(Clone, Debug)]
pub struct TlsClientConfig<P = AlpnProtocol> {
    rustls: Arc<ClientConfig>,
    alpn_protocols: Vec<P>,
    alpn: AlpnPolicy,
    enable_0rtt: bool,
    max_post_handshake_tickets: usize,
    ktls_tx_rekey_retire_records: u64,
    handshake_limit: Option<Duration>,
    offload: TlsOffloadMode,
}

impl TlsClientConfig {
    /// Validates `options` and constructs a TCP [`TlsClientConfig`].
    pub fn new(options: TlsClientOptions) -> Result<Self, TlsConfigError> {
        let alpn = AlpnPolicy::http(&options.alpn_protocols, false)?;
        let rustls = build_rustls_client_config(&options, &alpn)?;
        Ok(Self::from_rustls(options, rustls, alpn))
    }

    /// Validates `options` and builds a QUIC [`QuicClientConfig`] sharing [`provider`].
    #[cfg(feature = "http3")]
    pub fn new_quic(options: TlsClientOptions) -> Result<QuicClientConfig, TlsConfigError> {
        let alpn = AlpnPolicy::http(&options.alpn_protocols, true)?;
        let rustls = build_rustls_client_config(&options, &alpn)?;
        QuicClientConfig::try_from(Arc::new(rustls))
            .map_err(|err| TlsConfigError::QuicCrypto(err.to_string()))
    }

    /// Builds a standalone TCP driver configuration, separate from HTTP and QUIC.
    pub fn new_tcp(
        options: TlsClientOptions<Bytes>,
    ) -> Result<TlsClientConfig<Bytes>, TlsConfigError> {
        let alpn = AlpnPolicy::tcp(&options.alpn_protocols)?;
        let rustls = build_rustls_client_config(&options, &alpn)?;
        Ok(TlsClientConfig::from_rustls(options, rustls, alpn))
    }
}

impl<P> TlsClientConfig<P> {
    fn from_rustls(options: TlsClientOptions<P>, rustls: ClientConfig, alpn: AlpnPolicy) -> Self {
        Self {
            rustls: Arc::new(rustls),
            alpn,
            alpn_protocols: options.alpn_protocols,
            enable_0rtt: options.enable_0rtt,
            max_post_handshake_tickets: options.max_post_handshake_tickets,
            ktls_tx_rekey_retire_records: options.ktls_tx_rekey_retire_records,
            handshake_limit: options.handshake_limit,
            offload: options.offload,
        }
    }

    /// Returns the underlying immutable `rustls::ClientConfig`.
    #[inline]
    pub fn rustls_config(&self) -> &Arc<ClientConfig> {
        &self.rustls
    }

    /// Returns the configured ALPN preference list.
    #[inline]
    pub fn alpn_protocols(&self) -> &[P] {
        &self.alpn_protocols
    }

    /// Returns whether 0-RTT early data is enabled.
    #[inline]
    pub const fn enable_0rtt(&self) -> bool {
        self.enable_0rtt
    }

    /// Returns the maximum accepted post-handshake `NewSessionTicket` count.
    #[inline]
    pub const fn max_post_handshake_tickets(&self) -> usize {
        self.max_post_handshake_tickets
    }

    /// Returns the proactive kTLS TX record retirement threshold.
    #[inline]
    pub const fn ktls_tx_rekey_retire_records(&self) -> u64 {
        self.ktls_tx_rekey_retire_records
    }

    /// Returns the optional TLS handshake deadline.
    #[inline]
    pub const fn handshake_limit(&self) -> Option<Duration> {
        self.handshake_limit
    }

    /// Returns the configured kTLS offload mode.
    #[inline]
    pub const fn offload(&self) -> TlsOffloadMode {
        self.offload
    }

    /// Creates a new sans-IO [`TlsDriver`] for an outbound TCP TLS connection to `server_name`.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    pub fn new_driver<K>(
        &self,
        server_name: ServerName<'static>,
    ) -> Result<TlsDriver<K>, TlsError> {
        let conn = ClientConnection::new(Arc::clone(&self.rustls), server_name)
            .map_err(TlsError::Rustls)?;
        Ok(TlsDriver::new(
            Connection::Client(conn),
            self.offload,
            self.alpn.clone(),
            self.max_post_handshake_tickets,
            self.ktls_tx_rekey_retire_records,
        ))
    }
}

fn build_rustls_client_config<P>(
    options: &TlsClientOptions<P>,
    alpn: &AlpnPolicy,
) -> Result<ClientConfig, TlsConfigError> {
    let versions = validate_common_tls_options(
        &options.tls_versions,
        options.ktls_tx_rekey_retire_records,
        alpn.for_quic,
    )?;

    let builder = ClientConfig::builder_with_provider(Arc::clone(provider()))
        .with_protocol_versions(&versions)
        .map_err(TlsConfigError::Rustls)?;

    let wants_auth = match &options.trust {
        ClientTrust::RootStore(roots) => builder.with_root_certificates(Arc::clone(roots)),
        ClientTrust::CustomVerifier(verifier) => builder
            .dangerous()
            .with_custom_certificate_verifier(Arc::clone(verifier)),
    };

    let mut cfg = match &options.identity {
        Some(ClientIdentity { certs, key }) => wants_auth
            .with_client_auth_cert(certs.clone(), key.clone_key())
            .map_err(TlsConfigError::Rustls)?,
        None => wants_auth.with_no_client_auth(),
    };

    cfg.alpn_protocols = alpn.offered.iter().map(|p| p.to_vec()).collect();
    cfg.enable_sni = options.enable_sni;
    cfg.enable_early_data = options.enable_0rtt;
    cfg.enable_secret_extraction =
        !alpn.for_quic && options.offload != TlsOffloadMode::UserspaceOnly;
    cfg.resumption = if options.session_resumption_capacity == 0 {
        Resumption::disabled()
    } else {
        Resumption::in_memory_sessions(options.session_resumption_capacity)
    };
    Ok(cfg)
}

/// Caller-supplied options for constructing a validated [`TlsServerConfig`].
pub struct TlsServerOptions<P = AlpnProtocol> {
    pub cert_source: ServerCertSource,
    pub client_verifier: Option<Arc<dyn ClientCertVerifier>>,
    pub alpn_protocols: Vec<P>,
    pub tls_versions: Vec<TlsProtocolVersion>,
    pub session_resumption_capacity: usize,
    pub enable_0rtt: bool,
    pub max_post_handshake_tickets: usize,
    pub ktls_tx_rekey_retire_records: u64,
    pub handshake_limit: Option<Duration>,
    pub offload: TlsOffloadMode,
}

impl TlsServerOptions {
    /// Creates server TLS options with explicit `cert_source` and standard TCP defaults
    /// (`[Http2, Http11]`, TLS 1.3 + TLS 1.2, 0-RTT disabled, `TlsOffloadMode::Auto`).
    pub fn new(cert_source: ServerCertSource) -> Self {
        Self::defaults(cert_source, vec![AlpnProtocol::Http2, AlpnProtocol::Http11])
    }

    /// Standalone TCP TLS. An empty list omits ALPN. A nonempty list requires a match.
    pub fn new_tcp(
        cert_source: ServerCertSource,
        alpn_protocols: Vec<Bytes>,
    ) -> TlsServerOptions<Bytes> {
        TlsServerOptions::defaults(cert_source, alpn_protocols)
    }
}

impl<P> TlsServerOptions<P> {
    fn defaults(cert_source: ServerCertSource, alpn_protocols: Vec<P>) -> Self {
        Self {
            cert_source,
            client_verifier: None,
            alpn_protocols,
            tls_versions: vec![TlsProtocolVersion::Tls13, TlsProtocolVersion::Tls12],
            session_resumption_capacity: 256,
            enable_0rtt: false,
            max_post_handshake_tickets: DEFAULT_MAX_POST_HANDSHAKE_TICKETS,
            ktls_tx_rekey_retire_records: DEFAULT_KTLS_TX_REKEY_RETIRE_RECORDS,
            handshake_limit: None,
            offload: TlsOffloadMode::Auto,
        }
    }
}

impl<P: fmt::Debug> fmt::Debug for TlsServerOptions<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsServerOptions")
            .field("cert_source", &self.cert_source)
            .field("has_client_verifier", &self.client_verifier.is_some())
            .field("alpn_protocols", &self.alpn_protocols)
            .field("tls_versions", &self.tls_versions)
            .field(
                "session_resumption_capacity",
                &self.session_resumption_capacity,
            )
            .field("enable_0rtt", &self.enable_0rtt)
            .field(
                "max_post_handshake_tickets",
                &self.max_post_handshake_tickets,
            )
            .field(
                "ktls_tx_rekey_retire_records",
                &self.ktls_tx_rekey_retire_records,
            )
            .field("handshake_limit", &self.handshake_limit)
            .field("offload", &self.offload)
            .finish()
    }
}

/// Validated, immutable server TLS configuration.
#[derive(Clone)]
pub struct TlsServerConfig<P = AlpnProtocol> {
    rustls: Arc<ServerConfig>,
    #[cfg(feature = "http3")]
    quic: Option<Arc<QuicServerConfig>>,
    alpn_protocols: Vec<P>,
    alpn: AlpnPolicy,
    enable_0rtt: bool,
    max_post_handshake_tickets: usize,
    ktls_tx_rekey_retire_records: u64,
    handshake_limit: Option<Duration>,
    offload: TlsOffloadMode,
}

impl<P: fmt::Debug> fmt::Debug for TlsServerConfig<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = f.debug_struct("TlsServerConfig");
        s.field("alpn_protocols", &self.alpn_protocols)
            .field("enable_0rtt", &self.enable_0rtt)
            .field(
                "max_post_handshake_tickets",
                &self.max_post_handshake_tickets,
            )
            .field(
                "ktls_tx_rekey_retire_records",
                &self.ktls_tx_rekey_retire_records,
            )
            .field("handshake_limit", &self.handshake_limit)
            .field("offload", &self.offload);
        #[cfg(feature = "http3")]
        s.field("has_quic", &self.quic.is_some());
        s.finish_non_exhaustive()
    }
}

impl TlsServerConfig {
    /// Validates `options` and constructs a TCP [`TlsServerConfig`].
    ///
    /// When the `http3` feature is enabled and `options.tls_versions` includes TLS 1.3, an
    /// accompanying QUIC (`h3`) [`QuicServerConfig`] sharing the same certificate source and
    /// client verifier is also pre-built so one `Arc<TlsServerConfig>` can live-reload both TCP
    /// and HTTP/3 listeners atomically.
    pub fn new(options: TlsServerOptions) -> Result<Self, TlsConfigError> {
        let alpn = AlpnPolicy::http(&options.alpn_protocols, false)?;
        let rustls = build_rustls_server_config(&options, &alpn)?;
        #[cfg(feature = "http3")]
        let quic = if options.tls_versions.contains(&TlsProtocolVersion::Tls13) {
            let quic_opts = TlsServerOptions {
                cert_source: match &options.cert_source {
                    ServerCertSource::Single { certs, key } => ServerCertSource::Single {
                        certs: certs.clone(),
                        key: key.clone_key(),
                    },
                    ServerCertSource::Resolver(r) => ServerCertSource::Resolver(Arc::clone(r)),
                },
                alpn_protocols: vec![AlpnProtocol::Http3],
                tls_versions: vec![TlsProtocolVersion::Tls13],
                client_verifier: options.client_verifier.clone(),
                session_resumption_capacity: options.session_resumption_capacity,
                enable_0rtt: options.enable_0rtt,
                max_post_handshake_tickets: options.max_post_handshake_tickets,
                ktls_tx_rekey_retire_records: options.ktls_tx_rekey_retire_records,
                handshake_limit: options.handshake_limit,
                offload: TlsOffloadMode::UserspaceOnly,
            };
            Self::new_quic(quic_opts).ok().map(Arc::new)
        } else {
            None
        };
        #[cfg_attr(not(feature = "http3"), allow(unused_mut))]
        let mut config = Self::from_rustls(options, rustls, alpn);
        #[cfg(feature = "http3")]
        {
            config.quic = quic;
        }
        Ok(config)
    }

    /// Validates QUIC/HTTP/3 `options` (`AlpnProtocol::Http3` and TLS 1.3 only) and wraps the
    /// resulting [`QuicServerConfig`] in a [`TlsServerConfig`] suitable for
    /// `HttpServerConfig::quic_tls` and `HttpServerHandle::reload_quic_tls`.
    #[cfg(feature = "http3")]
    pub fn new_for_quic(options: TlsServerOptions) -> Result<Self, TlsConfigError> {
        let alpn = AlpnPolicy::http(&options.alpn_protocols, true)?;
        let rustls = build_rustls_server_config(&options, &alpn)?;
        let rustls = Arc::new(rustls);
        let quic = QuicServerConfig::try_from(Arc::clone(&rustls))
            .map_err(|err| TlsConfigError::QuicCrypto(err.to_string()))?;
        Ok(Self {
            rustls,
            quic: Some(Arc::new(quic)),
            alpn,
            alpn_protocols: options.alpn_protocols,
            enable_0rtt: options.enable_0rtt,
            max_post_handshake_tickets: options.max_post_handshake_tickets,
            ktls_tx_rekey_retire_records: options.ktls_tx_rekey_retire_records,
            handshake_limit: options.handshake_limit,
            offload: TlsOffloadMode::UserspaceOnly,
        })
    }

    /// Validates `options` and builds a QUIC [`QuicServerConfig`] sharing [`provider`].
    #[cfg(feature = "http3")]
    pub fn new_quic(options: TlsServerOptions) -> Result<QuicServerConfig, TlsConfigError> {
        let alpn = AlpnPolicy::http(&options.alpn_protocols, true)?;
        let rustls = build_rustls_server_config(&options, &alpn)?;
        QuicServerConfig::try_from(Arc::new(rustls))
            .map_err(|err| TlsConfigError::QuicCrypto(err.to_string()))
    }

    /// Returns the pre-built QUIC [`QuicServerConfig`] if TLS 1.3 is enabled on this config.
    #[cfg(feature = "http3")]
    #[inline]
    pub fn quic_server_config(&self) -> Option<Arc<QuicServerConfig>> {
        self.quic.clone()
    }

    /// Builds a standalone TCP driver configuration, separate from HTTP and QUIC.
    pub fn new_tcp(
        options: TlsServerOptions<Bytes>,
    ) -> Result<TlsServerConfig<Bytes>, TlsConfigError> {
        let alpn = AlpnPolicy::tcp(&options.alpn_protocols)?;
        let rustls = build_rustls_server_config(&options, &alpn)?;
        Ok(TlsServerConfig::from_rustls(options, rustls, alpn))
    }
}

impl<P> TlsServerConfig<P> {
    fn from_rustls(options: TlsServerOptions<P>, rustls: ServerConfig, alpn: AlpnPolicy) -> Self {
        Self {
            rustls: Arc::new(rustls),
            #[cfg(feature = "http3")]
            quic: None,
            alpn,
            alpn_protocols: options.alpn_protocols,
            enable_0rtt: options.enable_0rtt,
            max_post_handshake_tickets: options.max_post_handshake_tickets,
            ktls_tx_rekey_retire_records: options.ktls_tx_rekey_retire_records,
            handshake_limit: options.handshake_limit,
            offload: options.offload,
        }
    }

    /// Returns the underlying immutable `rustls::ServerConfig`.
    #[inline]
    pub fn rustls_config(&self) -> &Arc<ServerConfig> {
        &self.rustls
    }

    /// Returns the configured ALPN preference list.
    #[inline]
    pub fn alpn_protocols(&self) -> &[P] {
        &self.alpn_protocols
    }

    /// Returns whether 0-RTT early data is enabled.
    #[inline]
    pub const fn enable_0rtt(&self) -> bool {
        self.enable_0rtt
    }

    /// Returns the maximum accepted post-handshake `NewSessionTicket` count.
    #[inline]
    pub const fn max_post_handshake_tickets(&self) -> usize {
        self.max_post_handshake_tickets
    }

    /// Returns the proactive kTLS TX record retirement threshold.
    #[inline]
    pub const fn ktls_tx_rekey_retire_records(&self) -> u64 {
        self.ktls_tx_rekey_retire_records
    }

    /// Returns the optional TLS handshake deadline.
    #[inline]
    pub const fn handshake_limit(&self) -> Option<Duration> {
        self.handshake_limit
    }

    /// Returns the configured kTLS offload mode.
    #[inline]
    pub const fn offload(&self) -> TlsOffloadMode {
        self.offload
    }

    /// Creates a new sans-IO [`TlsDriver`] for an accepted TCP TLS server connection.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    pub fn new_driver<K>(&self) -> Result<TlsDriver<K>, TlsError> {
        let conn = ServerConnection::new(Arc::clone(&self.rustls)).map_err(TlsError::Rustls)?;
        Ok(TlsDriver::new(
            Connection::Server(conn),
            self.offload,
            self.alpn.clone(),
            self.max_post_handshake_tickets,
            self.ktls_tx_rekey_retire_records,
        ))
    }
}

fn build_rustls_server_config<P>(
    options: &TlsServerOptions<P>,
    alpn: &AlpnPolicy,
) -> Result<ServerConfig, TlsConfigError> {
    let versions = validate_common_tls_options(
        &options.tls_versions,
        options.ktls_tx_rekey_retire_records,
        alpn.for_quic,
    )?;

    let builder = ServerConfig::builder_with_provider(Arc::clone(provider()))
        .with_protocol_versions(&versions)
        .map_err(TlsConfigError::Rustls)?;

    let wants_cert = match &options.client_verifier {
        Some(verifier) => builder.with_client_cert_verifier(Arc::clone(verifier)),
        None => builder.with_no_client_auth(),
    };

    let mut cfg = match &options.cert_source {
        ServerCertSource::Single { certs, key } => wants_cert
            .with_single_cert(certs.clone(), key.clone_key())
            .map_err(TlsConfigError::Rustls)?,
        ServerCertSource::Resolver(resolver) => wants_cert.with_cert_resolver(Arc::clone(resolver)),
    };

    cfg.alpn_protocols = alpn.offered.iter().map(|p| p.to_vec()).collect();
    cfg.max_early_data_size = if options.enable_0rtt { 16_384 } else { 0 };
    cfg.enable_secret_extraction =
        !alpn.for_quic && options.offload != TlsOffloadMode::UserspaceOnly;
    if options.session_resumption_capacity == 0 {
        cfg.session_storage = Arc::new(rustls::server::NoServerSessionStorage {});
    } else {
        cfg.session_storage =
            rustls::server::ServerSessionMemoryCache::new(options.session_resumption_capacity);
    }
    Ok(cfg)
}

// ============================================================================
// kTLS Cipher Support, Secret Extraction, and Backend Boundary
// ============================================================================

/// Returns `true` when `probe` reports kernel TLS support for `suite`.
#[cfg(any(target_os = "linux", target_os = "android", windows))]
#[inline]
pub fn ktls_probe_supports_suite(probe: KtlsProbe, suite: SupportedCipherSuite) -> bool {
    let KtlsProbe::Supported {
        tls12_gcm,
        tls13_gcm,
        chacha20,
    } = probe
    else {
        return false;
    };
    match suite.suite() {
        CipherSuite::TLS13_AES_128_GCM_SHA256 | CipherSuite::TLS13_AES_256_GCM_SHA384 => tls13_gcm,
        CipherSuite::TLS13_CHACHA20_POLY1305_SHA256
        | CipherSuite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256
        | CipherSuite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256 => chacha20,
        CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256
        | CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384
        | CipherSuite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256
        | CipherSuite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384 => tls12_gcm,
        _ => false,
    }
}

/// Computes a disjoint starting 8-byte explicit IV for Linux kTLS TLS 1.2 AES-GCM TX.
///
/// `rustls` seals TLS 1.2 handshake records (such as `Finished` at seq 0) by XORing `seq` with
/// `iv_tail` (`iv_raw[4..12]`), so every handshake explicit nonce shares `iv_tail`'s MSB (bit 63)
/// for `seq < 2^63`. Linux kTLS uses `info.iv` for its first TX record before incrementing by 1.
/// Flipping bit 63 and zeroing the lower 63 bits guarantees the kTLS TX counter stays disjoint
/// from all `rustls`-generated nonces for `2^63` records.
#[inline]
pub const fn tls12_gcm_tx_explicit_iv(iv_tail: [u8; 8]) -> [u8; 8] {
    let orig = u64::from_be_bytes(iv_tail);
    let flipped = (!orig) & (1u64 << 63);
    flipped.to_be_bytes()
}

/// Converts a single direction's `rustls` traffic secrets into [`KtlsCipherInfo`], splitting the
/// 12-byte AES-GCM IV into `salt: [u8; 4]` + `iv: [u8; 8]` per `/usr/include/linux/tls.h`.
///
/// For TLS 1.2 AES-GCM TX (`!is_tls13 && is_tx`), flips the MSB via [`tls12_gcm_tx_explicit_iv`]
/// so Linux kTLS never reuses the explicit nonce `rustls` already consumed for `Finished`.
#[cfg(any(target_os = "linux", target_os = "android", windows))]
fn direction_secret_to_ktls(
    version: ProtocolVersion,
    is_tx: bool,
    seq: u64,
    secret: ConnectionTrafficSecrets,
) -> Result<KtlsCipherInfo, TlsError> {
    let is_tls13 = match version {
        ProtocolVersion::TLSv1_3 => true,
        ProtocolVersion::TLSv1_2 => false,
        other => {
            return Err(TlsError::KtlsUnavailable(format!(
                "unsupported TLS version for kTLS: {other:?}"
            )));
        }
    };

    match secret {
        ConnectionTrafficSecrets::Aes128Gcm { key, iv } => {
            let key_bytes: [u8; 16] = key
                .as_ref()
                .try_into()
                .map_err(|_| TlsError::KtlsUnavailable("invalid AES-128 key length".into()))?;
            let iv_raw = iv.as_ref();
            if iv_raw.len() != 12 {
                return Err(TlsError::KtlsUnavailable(
                    "invalid AES-128-GCM IV length".into(),
                ));
            }
            let salt: [u8; 4] = iv_raw[0..4].try_into().expect("4-byte salt slice");
            let iv_tail: [u8; 8] = iv_raw[4..12].try_into().expect("8-byte iv slice");
            Ok(if is_tls13 {
                KtlsCipherInfo::tls13_aes128_gcm(key_bytes, salt, iv_tail, seq)
            } else {
                let explicit_iv = if is_tx {
                    tls12_gcm_tx_explicit_iv(iv_tail)
                } else {
                    iv_tail
                };
                KtlsCipherInfo::tls12_aes128_gcm(key_bytes, salt, explicit_iv, seq)
            })
        }
        ConnectionTrafficSecrets::Aes256Gcm { key, iv } => {
            let key_bytes: [u8; 32] = key
                .as_ref()
                .try_into()
                .map_err(|_| TlsError::KtlsUnavailable("invalid AES-256 key length".into()))?;
            let iv_raw = iv.as_ref();
            if iv_raw.len() != 12 {
                return Err(TlsError::KtlsUnavailable(
                    "invalid AES-256-GCM IV length".into(),
                ));
            }
            let salt: [u8; 4] = iv_raw[0..4].try_into().expect("4-byte salt slice");
            let iv_tail: [u8; 8] = iv_raw[4..12].try_into().expect("8-byte iv slice");
            Ok(if is_tls13 {
                KtlsCipherInfo::tls13_aes256_gcm(key_bytes, salt, iv_tail, seq)
            } else {
                let explicit_iv = if is_tx {
                    tls12_gcm_tx_explicit_iv(iv_tail)
                } else {
                    iv_tail
                };
                KtlsCipherInfo::tls12_aes256_gcm(key_bytes, salt, explicit_iv, seq)
            })
        }
        ConnectionTrafficSecrets::Chacha20Poly1305 { key, iv } => {
            let key_bytes: [u8; 32] = key
                .as_ref()
                .try_into()
                .map_err(|_| TlsError::KtlsUnavailable("invalid ChaCha20 key length".into()))?;
            let iv_bytes: [u8; 12] = iv
                .as_ref()
                .try_into()
                .map_err(|_| TlsError::KtlsUnavailable("invalid ChaCha20 IV length".into()))?;
            Ok(if is_tls13 {
                KtlsCipherInfo::tls13_chacha20_poly1305(key_bytes, iv_bytes, seq)
            } else {
                KtlsCipherInfo::tls12_chacha20_poly1305(key_bytes, iv_bytes, seq)
            })
        }
        _ => Err(TlsError::KtlsUnavailable(
            "unsupported rustls traffic secret variant for kTLS".into(),
        )),
    }
}

/// Converts `rustls::ExtractedSecrets` into bidirectional `(tx, rx)` [`KtlsCipherInfo`] handles.
#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub fn extracted_secrets_to_ktls(
    version: ProtocolVersion,
    secrets: ExtractedSecrets,
) -> Result<(KtlsCipherInfo, KtlsCipherInfo), TlsError> {
    let tx = direction_secret_to_ktls(version, true, secrets.tx.0, secrets.tx.1)?;
    let rx = direction_secret_to_ktls(version, false, secrets.rx.0, secrets.rx.1)?;
    Ok((tx, rx))
}

/// Narrow kernel TLS cutover boundary implemented by [`AsyncIo`] and testable fakes.
#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub trait KtlsBackend {
    type Sock;
    type KtlsSock;

    fn ktls_probe(&self) -> KtlsProbe;
    fn attach_ktls_ulp(&self, sock: &Self::Sock) -> io::Result<()>;
    fn configure_ktls(
        &self,
        sock: Self::Sock,
        tx: KtlsCipherInfo,
        rx: KtlsCipherInfo,
    ) -> Result<Self::KtlsSock, (io::Error, Self::Sock)>;
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
impl KtlsBackend for AsyncIo {
    type Sock = OwnedSock;
    type KtlsSock = KtlsSock;

    #[inline]
    fn ktls_probe(&self) -> KtlsProbe {
        AsyncIo::ktls_probe(self)
    }

    #[inline]
    fn attach_ktls_ulp(&self, sock: &Self::Sock) -> io::Result<()> {
        AsyncIo::attach_ktls_ulp(self, sock)
    }

    #[inline]
    fn configure_ktls(
        &self,
        sock: Self::Sock,
        tx: KtlsCipherInfo,
        rx: KtlsCipherInfo,
    ) -> Result<Self::KtlsSock, (io::Error, Self::Sock)> {
        AsyncIo::configure_ktls(self, sock, tx, rx)
    }
}

// ============================================================================
// Four-State Sans-IO TlsDriver & Race-Free kTLS Cutover State Machine
// ============================================================================

/// Observable lifecycle phase of [`TlsDriver`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TlsPhase {
    Handshaking = 0,
    DrainingForKtls = 1,
    Userspace = 2,
    CuttingOver = 3,
    KernelOffload = 4,
}

impl TlsPhase {
    /// Decodes a [`TlsPhase`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Handshaking),
            1 => Some(Self::DrainingForKtls),
            2 => Some(Self::Userspace),
            3 => Some(Self::CuttingOver),
            4 => Some(Self::KernelOffload),
            _ => None,
        }
    }
}

/// Summary returned after feeding ciphertext into [`TlsDriver::feed_ciphertext`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsStep {
    pub phase: TlsPhase,
    pub negotiated_alpn: Option<AlpnProtocol>,
    /// Exact negotiated protocol, including non-HTTP identifiers.
    pub negotiated_alpn_bytes: Option<Bytes>,
    pub plaintext_available: usize,
    pub wants_write: bool,
    /// During [`TlsPhase::DrainingForKtls`], `Some(n)` when a partial straddling record at the
    /// tail of `raw_cipher_buf` requires `n` more bytes; `None` when `raw_cipher_buf` is empty
    /// (caller must withhold plain reads until cutover completes).
    pub missing_record_bytes: Option<usize>,
    pub received_close_notify: bool,
}

/// Result of [`TlsDriver::try_cutover_to_ktls`].
#[derive(Debug)]
pub enum CutoverOutcome<S> {
    /// Preconditions are not yet met (straddling record, unread plaintext, pending TX, or active I/O).
    NotReady(S),
    /// Cutover succeeded and the driver now owns `KtlsSock` in [`TlsPhase::KernelOffload`].
    KernelOffload,
    /// Kernel refused `attach_ktls_ulp` in `Auto` mode; the driver fell back losslessly to
    /// [`TlsPhase::Userspace`] with `rustls::Connection` intact and returns `S`.
    FallbackUserspace(S),
}

/// Action returned by [`TlsDriver::handle_ktls_record`] after receiving a record on `KtlsSock`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KtlsRecordAction {
    /// Decrypted HTTP application data (pass payload to the HTTP parser).
    ApplicationData,
    /// Authenticated cryptographic `close_notify` alert (`TlsCloseKind::CloseNotify`).
    CloseNotify,
    /// Bounded TLS 1.3 `NewSessionTicket` processed; continue reading.
    NewSessionTicket,
    /// Peer sent TLS 1.3 `KeyUpdate`: `rx_stopped_on_key_update` is now latched `true`. Stop
    /// issuing kTLS RX reads, drain active TX responses, send [`CLOSE_NOTIFY_ALERT`], and close.
    RetireOnKeyUpdate,
    /// Unexpected record type: transmit [`UNEXPECTED_MESSAGE_ALERT`] and close the socket.
    SendUnexpectedMessageAndClose(u8),
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
enum TlsState<K> {
    Handshaking(Box<Connection>),
    DrainingForKtls(Box<Connection>),
    Userspace(Box<Connection>),
    CuttingOver,
    KernelOffload(K),
}

/// Sans-IO TCP TLS 1.2/1.3 handshake, userspace crypto, and race-free Linux kTLS cutover driver.
#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub struct TlsDriver<K = KtlsSock> {
    state: TlsState<K>,
    offload: TlsOffloadMode,
    alpn: AlpnPolicy,
    negotiated_alpn: Option<AlpnProtocol>,
    negotiated_alpn_bytes: Option<Bytes>,
    raw_cipher_buf: BytesMut,
    plaintext_buf: BytesMut,
    max_post_handshake_tickets: usize,
    tickets_seen: usize,
    ktls_tx_rekey_retire_records: u64,
    tx_records_sent: u64,
    rx_stopped_on_key_update: bool,
    received_close_notify: bool,
    sent_close_notify: bool,
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
impl<K> TlsDriver<K> {
    fn new(
        conn: Connection,
        offload: TlsOffloadMode,
        alpn: AlpnPolicy,
        max_post_handshake_tickets: usize,
        ktls_tx_rekey_retire_records: u64,
    ) -> Self {
        Self {
            state: TlsState::Handshaking(Box::new(conn)),
            offload,
            alpn,
            negotiated_alpn: None,
            negotiated_alpn_bytes: None,
            raw_cipher_buf: BytesMut::with_capacity(4096),
            plaintext_buf: BytesMut::new(),
            max_post_handshake_tickets,
            tickets_seen: 0,
            ktls_tx_rekey_retire_records,
            tx_records_sent: 0,
            rx_stopped_on_key_update: false,
            received_close_notify: false,
            sent_close_notify: false,
        }
    }

    /// Returns the current [`TlsPhase`].
    #[inline]
    pub fn phase(&self) -> TlsPhase {
        match &self.state {
            TlsState::Handshaking(_) => TlsPhase::Handshaking,
            TlsState::DrainingForKtls(_) => TlsPhase::DrainingForKtls,
            TlsState::Userspace(_) => TlsPhase::Userspace,
            TlsState::CuttingOver => TlsPhase::CuttingOver,
            TlsState::KernelOffload(_) => TlsPhase::KernelOffload,
        }
    }

    /// Returns the negotiated [`AlpnProtocol`], if any.
    #[inline]
    pub const fn negotiated_alpn(&self) -> Option<AlpnProtocol> {
        self.negotiated_alpn
    }

    /// Returns the exact negotiated identifier, including after kTLS cutover.
    pub fn negotiated_alpn_bytes(&self) -> Option<&[u8]> {
        self.negotiated_alpn_bytes.as_deref()
    }

    /// Returns the number of decrypted plaintext bytes waiting in the driver's buffer.
    #[inline]
    pub fn plaintext_available(&self) -> usize {
        self.plaintext_buf.len()
    }

    /// Returns `true` when `rustls` has outbound handshake or encrypted bytes waiting to be sent.
    #[inline]
    pub fn wants_write(&self) -> bool {
        match &self.state {
            TlsState::Handshaking(tls)
            | TlsState::DrainingForKtls(tls)
            | TlsState::Userspace(tls) => tls.wants_write(),
            TlsState::CuttingOver | TlsState::KernelOffload(_) => false,
        }
    }

    /// Returns `true` once `close_notify` has been observed from the peer.
    #[inline]
    pub const fn received_close_notify(&self) -> bool {
        self.received_close_notify
    }

    /// Returns `true` once a peer TLS 1.3 `KeyUpdate` halted kTLS RX reads.
    #[inline]
    pub const fn is_rx_stopped_on_key_update(&self) -> bool {
        self.rx_stopped_on_key_update
    }

    /// Returns the cumulative count of kTLS TX records recorded via [`record_tx_sent`](Self::record_tx_sent).
    #[inline]
    pub const fn tx_records_sent(&self) -> u64 {
        self.tx_records_sent
    }

    /// Borrows the installed kTLS socket when in [`TlsPhase::KernelOffload`].
    #[inline]
    pub fn ktls_sock(&self) -> Option<&K> {
        match &self.state {
            TlsState::KernelOffload(sock) => Some(sock),
            _ => None,
        }
    }

    /// Consumes the driver and returns its kTLS socket if in [`TlsPhase::KernelOffload`].
    #[inline]
    pub fn into_ktls_sock(self) -> Option<K> {
        match self.state {
            TlsState::KernelOffload(sock) => Some(sock),
            _ => None,
        }
    }

    /// Returns how many additional ciphertext bytes are required to complete a partial straddling
    /// TLS record buffered at the tail of `raw_cipher_buf` during [`TlsPhase::DrainingForKtls`].
    ///
    /// Returns `Ok(None)` when `raw_cipher_buf` is empty (caller must issue zero further plain
    /// `recv` calls before cutover).
    pub fn missing_record_bytes(&self) -> Result<Option<usize>, TlsError> {
        let len = self.raw_cipher_buf.len();
        if len == 0 {
            return Ok(None);
        }
        if len < TLS_RECORD_HEADER_LEN {
            return Ok(Some(TLS_RECORD_HEADER_LEN - len));
        }
        let payload_len = u16::from_be_bytes([self.raw_cipher_buf[3], self.raw_cipher_buf[4]]);
        if usize::from(payload_len) > MAX_TLS_RECORD_PAYLOAD {
            return Err(TlsError::InvalidRecordHeader {
                length: payload_len,
            });
        }
        let total = TLS_RECORD_HEADER_LEN + usize::from(payload_len);
        if len >= total {
            Ok(None)
        } else {
            Ok(Some(total - len))
        }
    }

    /// Feeds incoming TCP ciphertext into the driver, advancing record-aligned handshakes,
    /// `DrainingForKtls` coalesced records, or `Userspace` decryption.
    pub fn feed_ciphertext(
        &mut self,
        ciphertext: &[u8],
        ktls_probe: KtlsProbe,
    ) -> Result<TlsStep, TlsError> {
        if matches!(
            self.state,
            TlsState::CuttingOver | TlsState::KernelOffload(_)
        ) {
            return Err(TlsError::InvalidState(
                "cannot feed raw ciphertext after kTLS cutover",
            ));
        }

        if !ciphertext.is_empty() {
            self.raw_cipher_buf.extend_from_slice(ciphertext);
        }

        if matches!(self.state, TlsState::Handshaking(_)) {
            self.drive_handshaking(ktls_probe)?;
        }

        match &mut self.state {
            TlsState::DrainingForKtls(tls) => {
                drain_complete_records(
                    tls,
                    &mut self.raw_cipher_buf,
                    &mut self.plaintext_buf,
                    &mut self.received_close_notify,
                )?;
            }
            TlsState::Userspace(tls) => {
                drain_userspace_records(
                    tls,
                    &mut self.raw_cipher_buf,
                    &mut self.plaintext_buf,
                    &mut self.received_close_notify,
                )?;
            }
            TlsState::Handshaking(_) | TlsState::CuttingOver | TlsState::KernelOffload(_) => {}
        }

        let missing_record_bytes = if matches!(self.state, TlsState::DrainingForKtls(_)) {
            self.missing_record_bytes()?
        } else {
            None
        };

        Ok(TlsStep {
            phase: self.phase(),
            negotiated_alpn: self.negotiated_alpn(),
            negotiated_alpn_bytes: self.negotiated_alpn_bytes.clone(),
            plaintext_available: self.plaintext_buf.len(),
            wants_write: self.wants_write(),
            missing_record_bytes,
            received_close_notify: self.received_close_notify,
        })
    }

    fn drive_handshaking(&mut self, ktls_probe: KtlsProbe) -> Result<(), TlsError> {
        loop {
            let Some(rec_len) = next_complete_record_len(&self.raw_cipher_buf)? else {
                return Ok(());
            };
            let handshake_finished = {
                let TlsState::Handshaking(tls) = &mut self.state else {
                    return Ok(());
                };
                feed_one_record(
                    tls,
                    &mut self.raw_cipher_buf,
                    rec_len,
                    &mut self.plaintext_buf,
                    &mut self.received_close_notify,
                )?;
                !tls.is_handshaking()
            };

            if handshake_finished {
                self.finish_handshake(ktls_probe)?;
                return Ok(());
            }
        }
    }

    fn finish_handshake(&mut self, ktls_probe: KtlsProbe) -> Result<(), TlsError> {
        let TlsState::Handshaking(tls) = replace(&mut self.state, TlsState::CuttingOver) else {
            return Err(TlsError::InvalidState("expected Handshaking state"));
        };

        self.negotiated_alpn_bytes = self.alpn.negotiated(tls.alpn_protocol())?;
        self.negotiated_alpn = self
            .negotiated_alpn_bytes()
            .and_then(AlpnProtocol::from_wire_bytes);

        let suite_supported = tls
            .negotiated_cipher_suite()
            .is_some_and(|suite| ktls_probe_supports_suite(ktls_probe, suite));

        match self.offload {
            TlsOffloadMode::UserspaceOnly => {
                self.state = TlsState::Userspace(tls);
                Ok(())
            }
            TlsOffloadMode::Auto => {
                if suite_supported {
                    self.state = TlsState::DrainingForKtls(tls);
                } else {
                    self.state = TlsState::Userspace(tls);
                }
                Ok(())
            }
            TlsOffloadMode::RequireKtls => {
                if suite_supported {
                    self.state = TlsState::DrainingForKtls(tls);
                    Ok(())
                } else {
                    let suite_desc = format!("{:?}", tls.negotiated_cipher_suite());
                    self.state = TlsState::Userspace(tls);
                    Err(TlsError::KtlsUnavailable(format!(
                        "kernel TLS does not support negotiated cipher suite {suite_desc}"
                    )))
                }
            }
        }
    }

    /// Freezes and returns all decrypted plaintext buffered by the driver with zero byte copies.
    #[inline]
    pub fn drain_plaintext(&mut self) -> Piece {
        if self.plaintext_buf.is_empty() {
            return Piece::default();
        }
        Piece::from_bytes(self.plaintext_buf.split().freeze())
    }

    /// Encrypts application `plaintext` through `rustls` while in [`TlsPhase::Userspace`].
    ///
    /// Rejects writes during [`TlsPhase::Handshaking`] or any non-userspace phase with
    /// [`TlsError::InvalidState`].
    pub fn write_plaintext(&mut self, plaintext: &[u8]) -> Result<usize, TlsError> {
        let tls = match &mut self.state {
            TlsState::Userspace(tls) => tls,
            _ => {
                return Err(TlsError::InvalidState(
                    "write_plaintext is only valid in Userspace phase",
                ));
            }
        };
        tls.writer().write(plaintext).map_err(TlsError::Io)
    }

    /// Drains all pending outbound `rustls` ciphertext (handshake flights, alerts, or userspace
    /// encrypted application data) into `out`.
    pub fn drain_outbound_ciphertext(&mut self, out: &mut Vec<u8>) -> Result<usize, TlsError> {
        let tls = match &mut self.state {
            TlsState::Handshaking(tls)
            | TlsState::DrainingForKtls(tls)
            | TlsState::Userspace(tls) => tls,
            TlsState::CuttingOver | TlsState::KernelOffload(_) => return Ok(0),
        };
        let mut total = 0usize;
        while tls.wants_write() {
            let n = tls.write_tls(out).map_err(TlsError::Io)?;
            if n == 0 {
                break;
            }
            total += n;
        }
        Ok(total)
    }

    /// Queues a `close_notify` alert in `rustls` for userspace graceful shutdown.
    pub fn queue_close_notify(&mut self) {
        if self.sent_close_notify {
            return;
        }
        if let TlsState::Userspace(tls) | TlsState::DrainingForKtls(tls) = &mut self.state {
            tls.send_close_notify();
            self.sent_close_notify = true;
        }
    }

    /// Classifies an underlying transport EOF as authenticated [`TlsCloseKind::CloseNotify`] or
    /// unauthenticated [`TlsCloseKind::RawEof`] truncation.
    #[inline]
    pub const fn on_transport_eof(&self) -> TlsCloseKind {
        if self.received_close_notify {
            TlsCloseKind::CloseNotify
        } else {
            TlsCloseKind::RawEof
        }
    }

    /// Non-panicking runtime guard verifying all five cutover preconditions before transitioning
    /// from [`TlsPhase::DrainingForKtls`] to [`TlsPhase::KernelOffload`].
    #[inline]
    pub fn can_cutover_to_ktls(&self, in_flight_tx: bool, in_flight_rx: bool) -> bool {
        match &self.state {
            TlsState::DrainingForKtls(tls) => {
                self.raw_cipher_buf.is_empty()
                    && self.plaintext_buf.is_empty()
                    && !tls.wants_write()
                    && !in_flight_tx
                    && !in_flight_rx
            }
            _ => false,
        }
    }

    /// Attempts atomic cutover from [`TlsPhase::DrainingForKtls`] to [`TlsPhase::KernelOffload`].
    ///
    /// Step 1 calls `backend.attach_ktls_ulp(&sock)` while `rustls::Connection` is still intact:
    /// if the kernel refuses in `Auto` mode, the driver transitions losslessly to
    /// [`TlsPhase::Userspace`] and returns [`CutoverOutcome::FallbackUserspace`]. Step 2 extracts
    /// secrets and installs bidirectional `SOL_TLS` (`TLS_TX` + `TLS_RX`).
    pub fn try_cutover_to_ktls<B: KtlsBackend<KtlsSock = K>>(
        &mut self,
        backend: &B,
        sock: B::Sock,
        in_flight_tx: bool,
        in_flight_rx: bool,
    ) -> Result<CutoverOutcome<B::Sock>, (TlsError, B::Sock)> {
        if !self.can_cutover_to_ktls(in_flight_tx, in_flight_rx) {
            return Ok(CutoverOutcome::NotReady(sock));
        }

        // Step 1: Attach ULP BEFORE consuming rustls::Connection so Auto fallback is 100% lossless.
        if let Err(io_err) = backend.attach_ktls_ulp(&sock) {
            if self.offload == TlsOffloadMode::Auto {
                if let TlsState::DrainingForKtls(tls) =
                    replace(&mut self.state, TlsState::CuttingOver)
                {
                    self.state = TlsState::Userspace(tls);
                }
                return Ok(CutoverOutcome::FallbackUserspace(sock));
            }
            return Err((TlsError::KtlsUnavailable(io_err.to_string()), sock));
        }

        // Step 2: Consume rustls::Connection, extract secrets, and install TX + RX SOL_TLS keys.
        let TlsState::DrainingForKtls(tls) = replace(&mut self.state, TlsState::CuttingOver) else {
            return Err((TlsError::InvalidState("expected DrainingForKtls"), sock));
        };
        let Some(version) = tls.protocol_version() else {
            return Err((
                TlsError::KtlsUnavailable("missing negotiated TLS protocol version".into()),
                sock,
            ));
        };
        let secrets = match (*tls).dangerous_extract_secrets() {
            Ok(s) => s,
            Err(err) => return Err((TlsError::Rustls(err), sock)),
        };
        let (tx_info, rx_info) = match extracted_secrets_to_ktls(version, secrets) {
            Ok(pair) => pair,
            Err(err) => return Err((err, sock)),
        };

        match backend.configure_ktls(sock, tx_info, rx_info) {
            Ok(ktls_sock) => {
                self.state = TlsState::KernelOffload(ktls_sock);
                Ok(CutoverOutcome::KernelOffload)
            }
            Err((io_err, sock)) => Err((TlsError::KtlsUnavailable(io_err.to_string()), sock)),
        }
    }

    /// Processes a post-handshake TLS record delivered by `AsyncIo::recv_tls_*` on `KtlsSock`.
    pub fn handle_ktls_record(
        &mut self,
        record_type: TlsRecordType,
        payload: &[u8],
    ) -> Result<KtlsRecordAction, TlsError> {
        match record_type {
            TlsRecordType::APPLICATION_DATA => Ok(KtlsRecordAction::ApplicationData),
            TlsRecordType::ALERT => {
                if payload.len() < 2 {
                    return Err(TlsError::Alert(50)); // decode_error
                }
                if payload[0] == CLOSE_NOTIFY_ALERT[0] && payload[1] == CLOSE_NOTIFY_ALERT[1] {
                    self.received_close_notify = true;
                    Ok(KtlsRecordAction::CloseNotify)
                } else {
                    Err(TlsError::Alert(payload[1]))
                }
            }
            TlsRecordType::HANDSHAKE => {
                if payload.is_empty() {
                    return Ok(KtlsRecordAction::SendUnexpectedMessageAndClose(
                        record_type.0,
                    ));
                }
                let mut offset = 0usize;
                let mut saw_key_update = false;
                while offset < payload.len() {
                    if payload.len() - offset < 4 {
                        return Err(TlsError::Alert(50)); // decode_error
                    }
                    let msg_type = payload[offset];
                    let msg_len = ((payload[offset + 1] as usize) << 16)
                        | ((payload[offset + 2] as usize) << 8)
                        | (payload[offset + 3] as usize);
                    let Some(next_offset) =
                        offset.checked_add(4).and_then(|v| v.checked_add(msg_len))
                    else {
                        return Err(TlsError::Alert(50)); // decode_error
                    };
                    if next_offset > payload.len() {
                        return Err(TlsError::Alert(50)); // decode_error
                    }
                    match msg_type {
                        TLS13_HANDSHAKE_NEW_SESSION_TICKET => {
                            self.tickets_seen += 1;
                            if self.tickets_seen > self.max_post_handshake_tickets {
                                return Err(TlsError::TooManyTlsTickets {
                                    max: self.max_post_handshake_tickets,
                                });
                            }
                        }
                        TLS13_HANDSHAKE_KEY_UPDATE => {
                            saw_key_update = true;
                            self.rx_stopped_on_key_update = true;
                        }
                        _ => {
                            return Ok(KtlsRecordAction::SendUnexpectedMessageAndClose(
                                record_type.0,
                            ));
                        }
                    }
                    offset = next_offset;
                }
                if saw_key_update {
                    Ok(KtlsRecordAction::RetireOnKeyUpdate)
                } else {
                    Ok(KtlsRecordAction::NewSessionTicket)
                }
            }
            other => Ok(KtlsRecordAction::SendUnexpectedMessageAndClose(other.0)),
        }
    }

    /// Increments the kTLS TX record counter by `records` and returns `true` when the connection
    /// has reached `ktls_tx_rekey_retire_records` and should initiate graceful retirement.
    #[inline]
    pub fn record_tx_sent(&mut self, records: u64) -> bool {
        self.tx_records_sent = self.tx_records_sent.saturating_add(records);
        self.tx_records_sent >= self.ktls_tx_rekey_retire_records
    }
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
impl<K> fmt::Debug for TlsDriver<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsDriver")
            .field("phase", &self.phase())
            .field("offload", &self.offload)
            .field("negotiated_alpn", &self.negotiated_alpn_bytes)
            .field("raw_cipher_buffered", &self.raw_cipher_buf.len())
            .field("plaintext_buffered", &self.plaintext_buf.len())
            .field("tickets_seen", &self.tickets_seen)
            .field("tx_records_sent", &self.tx_records_sent)
            .field("rx_stopped_on_key_update", &self.rx_stopped_on_key_update)
            .field("received_close_notify", &self.received_close_notify)
            .finish()
    }
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
fn next_complete_record_len(buf: &BytesMut) -> Result<Option<usize>, TlsError> {
    if buf.len() < TLS_RECORD_HEADER_LEN {
        return Ok(None);
    }
    let payload_len = u16::from_be_bytes([buf[3], buf[4]]);
    if usize::from(payload_len) > MAX_TLS_RECORD_PAYLOAD {
        return Err(TlsError::InvalidRecordHeader {
            length: payload_len,
        });
    }
    let total = TLS_RECORD_HEADER_LEN + usize::from(payload_len);
    if buf.len() >= total {
        Ok(Some(total))
    } else {
        Ok(None)
    }
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
fn feed_one_record(
    tls: &mut Connection,
    raw_cipher_buf: &mut BytesMut,
    rec_len: usize,
    plaintext_buf: &mut BytesMut,
    received_close_notify: &mut bool,
) -> Result<(), TlsError> {
    let mut remaining = rec_len;
    while remaining > 0 {
        let mut cursor = Cursor::new(&raw_cipher_buf[..remaining]);
        let read = tls.read_tls(&mut cursor).map_err(TlsError::Io)?;
        if read == 0 {
            let record_type = raw_cipher_buf[0];
            raw_cipher_buf.advance(remaining);
            if *received_close_notify {
                return Err(TlsError::UnexpectedTlsRecord(record_type));
            }
            return Err(TlsError::InvalidState(
                "rustls refused ciphertext bytes before completing TLS record",
            ));
        }
        raw_cipher_buf.advance(read);
        remaining -= read;
        let io_state = tls.process_new_packets().map_err(TlsError::Rustls)?;
        if io_state.peer_has_closed() {
            *received_close_notify = true;
        }
        drain_rustls_reader(tls, plaintext_buf, received_close_notify)?;
    }
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
fn drain_complete_records(
    tls: &mut Connection,
    raw_cipher_buf: &mut BytesMut,
    plaintext_buf: &mut BytesMut,
    received_close_notify: &mut bool,
) -> Result<(), TlsError> {
    while let Some(rec_len) = next_complete_record_len(raw_cipher_buf)? {
        feed_one_record(
            tls,
            raw_cipher_buf,
            rec_len,
            plaintext_buf,
            received_close_notify,
        )?;
    }
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
fn drain_userspace_records(
    tls: &mut Connection,
    raw_cipher_buf: &mut BytesMut,
    plaintext_buf: &mut BytesMut,
    received_close_notify: &mut bool,
) -> Result<(), TlsError> {
    while !raw_cipher_buf.is_empty() {
        let mut cursor = Cursor::new(raw_cipher_buf.as_ref());
        let read = tls.read_tls(&mut cursor).map_err(TlsError::Io)?;
        if read == 0 {
            if *received_close_notify {
                let record_type = raw_cipher_buf[0];
                raw_cipher_buf.clear();
                return Err(TlsError::UnexpectedTlsRecord(record_type));
            }
            break;
        }
        raw_cipher_buf.advance(read);
        let io_state = tls.process_new_packets().map_err(TlsError::Rustls)?;
        if io_state.peer_has_closed() {
            *received_close_notify = true;
        }
        drain_rustls_reader(tls, plaintext_buf, received_close_notify)?;
    }
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
fn drain_rustls_reader(
    tls: &mut Connection,
    plaintext_buf: &mut BytesMut,
    received_close_notify: &mut bool,
) -> Result<(), TlsError> {
    let mut tmp = [0u8; 4096];
    let mut reader = tls.reader();
    loop {
        match reader.read(&mut tmp) {
            Ok(0) => {
                *received_close_notify = true;
                return Ok(());
            }
            Ok(n) => plaintext_buf.extend_from_slice(&tmp[..n]),
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => return Ok(()),
            Err(err) => return Err(TlsError::Io(err)),
        }
    }
}

#[cfg(test)]
#[path = "../tests/unit/tls.rs"]
mod tests;
