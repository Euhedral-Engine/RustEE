//! HTTP message types: legacy 0.1 `Request`/`Response`/`Headers` alongside zero-copy
//! `KnownHeader`, `HeaderName`, `HeaderValue`, `HeaderList`, `Authority`, `RequestHead`,
//! `ResponseHead`, `ByteRange`, `ContentRange`, and `RetryAfter`.

use std::error::Error;
use std::fmt;
use std::net::Ipv6Addr;
use std::num::NonZeroU64;
use std::time::Duration;

use crate::piece::Piece;

/// What a writer says about the connection: a `Connection: close`, a `Connection: keep-alive` (what an HTTP/1.0
/// peer needs to keep the connection open), or no `Connection` line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnectionMode {
    Close,
    KeepAlive,
    Unspecified,
}

/// The form of a request target (RFC 9112 section 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetForm {
    /// `/path?query`.
    Origin,
    /// `scheme://authority/path`.
    Absolute,
    /// `host:port`, for CONNECT.
    Authority,
    /// `*`, for OPTIONS.
    Asterisk,
}

/// The request method. A method the crate knows by name is one of the named variants; any other token is `Other`.
/// The parser only builds `Other` for a token that is not one of the named methods, but a hand-built
/// `Other("CONNECT")` is still the CONNECT method to the writer and the target checks, which go by [`Method::as_str`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Method {
    Get,
    Head,
    Post,
    Put,
    Delete,
    Connect,
    Options,
    Trace,
    Patch,
    /// Any other method token (methods are case-sensitive).
    Other(String),
}

impl Method {
    /// The method for a token: a named variant when the token is that method's name, else `Other`.
    pub fn from_token(token: &str) -> Method {
        match token {
            "GET" => Method::Get,
            "HEAD" => Method::Head,
            "POST" => Method::Post,
            "PUT" => Method::Put,
            "DELETE" => Method::Delete,
            "CONNECT" => Method::Connect,
            "OPTIONS" => Method::Options,
            "TRACE" => Method::Trace,
            "PATCH" => Method::Patch,
            other => Method::Other(other.to_owned()),
        }
    }

    /// The method as it is written on the wire.
    pub fn as_str(&self) -> &str {
        match self {
            Method::Get => "GET",
            Method::Head => "HEAD",
            Method::Post => "POST",
            Method::Put => "PUT",
            Method::Delete => "DELETE",
            Method::Connect => "CONNECT",
            Method::Options => "OPTIONS",
            Method::Trace => "TRACE",
            Method::Patch => "PATCH",
            Method::Other(token) => token,
        }
    }
}

/// The HTTP protocol version.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Version {
    Http10 = 0,
    Http11 = 1,
    Http2 = 2,
    Http3 = 3,
}

impl Version {
    /// Decodes a [`Version`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Http10),
            1 => Some(Self::Http11),
            2 => Some(Self::Http2),
            3 => Some(Self::Http3),
            _ => None,
        }
    }

    /// The version string as written on the wire or in diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Version::Http10 => "HTTP/1.0",
            Version::Http11 => "HTTP/1.1",
            Version::Http2 => "HTTP/2",
            Version::Http3 => "HTTP/3",
        }
    }
}

/// The header fields of a message, in the order they were added, with repeated names kept as separate lines.
/// A lookup ignores the case of the name; the name is kept as it was given.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Headers {
    entries: Vec<(String, String)>,
}

impl Headers {
    /// No fields.
    pub fn new() -> Headers {
        Headers::default()
    }

    /// Adds a field line after the others. Nothing is checked here: the parser only builds valid fields and the
    /// writer refuses an invalid one.
    pub fn append(&mut self, name: impl Into<String>, value: impl Into<String>) {
        self.entries.push((name.into(), value.into()));
    }

    /// The value of the first line with this name.
    pub fn get(&self, name: &str) -> Option<&str> {
        self.entries
            .iter()
            .find(|(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }

    /// The values of every line with this name, in order.
    pub fn get_all<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str> + 'a {
        self.entries
            .iter()
            .filter(move |(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }

    /// Whether a line with this name exists.
    pub fn contains(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    /// Whether the comma-separated list in any line with this name holds `token`, ignoring case (`Connection:
    /// keep-alive, Upgrade` holds `upgrade`).
    pub fn has_token(&self, name: &str, token: &str) -> bool {
        self.get_all(name).any(|value| {
            value
                .split(',')
                .any(|t| t.trim().eq_ignore_ascii_case(token))
        })
    }

    /// Every line as `(name, value)`, in order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &str)> {
        self.entries.iter().map(|(n, v)| (n.as_str(), v.as_str()))
    }

    /// The number of lines.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether there are no lines.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// A request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub method: Method,
    /// The request target as written (origin-form, absolute-form, authority-form or `*`).
    pub target: String,
    pub version: Version,
    pub headers: Headers,
    pub body: Vec<u8>,
}

impl Request {
    /// An HTTP/1.1 request with no headers and no body.
    pub fn new(method: Method, target: impl Into<String>) -> Request {
        Request {
            method,
            target: target.into(),
            version: Version::Http11,
            headers: Headers::new(),
            body: Vec::new(),
        }
    }

    /// Adds a header line.
    pub fn header(mut self, name: impl Into<String>, value: impl Into<String>) -> Request {
        self.headers.append(name, value);
        self
    }

    /// Sets the body.
    pub fn with_body(mut self, body: impl Into<Vec<u8>>) -> Request {
        self.body = body.into();
        self
    }

    /// The form of the target, or `None` when it is not valid for the method: origin-form begins with `/`;
    /// asterisk-form is `*` and only for OPTIONS; authority-form is `host:port` and only for CONNECT;
    /// absolute-form has a scheme and `://` and an authority. Every byte is visible ASCII and there is no `#`.
    pub fn target_form(&self) -> Option<TargetForm> {
        target_form(&self.method, &self.target)
    }

    /// The authority this request is for (RFC 9112 section 3.2.2): the authority of an absolute-form or
    /// authority-form target, which wins over the `Host` header, else the `Host` value. `None` when there is
    /// neither (an HTTP/1.0 request with no `Host`, or an empty `Host`). A server must route on this, not on the
    /// raw header, or a request can be sent to one place by its target and another by its `Host`.
    pub fn authority(&self) -> Option<&str> {
        authority_of(&self.method, &self.target, &self.headers)
    }

    /// Whether the connection stays open after this request's response (RFC 9112 section 9.3): HTTP/1.1 keeps
    /// it open unless `Connection` holds `close`; HTTP/1.0 closes it unless `Connection` holds `keep-alive`
    /// (and not `close`).
    pub fn keep_alive(&self) -> bool {
        keep_alive(self.version, &self.headers)
    }

    /// Whether the client asked for a `100 Continue` before it sends the body (`Expect: 100-continue`,
    /// RFC 9110 section 10.1.1). Always false for HTTP/1.0, which must ignore the expectation.
    pub fn expects_continue(&self) -> bool {
        self.version == Version::Http11 && self.headers.has_token("Expect", "100-continue")
    }
}

pub(crate) fn keep_alive(version: Version, headers: &Headers) -> bool {
    if headers.has_token("Connection", "close") {
        return false;
    }
    match version {
        Version::Http11 | Version::Http2 | Version::Http3 => true,
        Version::Http10 => headers.has_token("Connection", "keep-alive"),
    }
}

/// A response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    pub version: Version,
    pub status: u16,
    pub reason: String,
    pub headers: Headers,
    pub body: Vec<u8>,
}

impl Response {
    /// An HTTP/1.1 response with no headers and no body.
    pub fn new(status: u16, reason: impl Into<String>) -> Response {
        Response {
            version: Version::Http11,
            status,
            reason: reason.into(),
            headers: Headers::new(),
            body: Vec::new(),
        }
    }

    /// A response with the usual reason phrase of the status (empty for a status without one).
    pub fn with_status(status: u16) -> Response {
        Response::new(status, reason_phrase(status))
    }

    /// Adds a header line.
    pub fn header(mut self, name: impl Into<String>, value: impl Into<String>) -> Response {
        self.headers.append(name, value);
        self
    }

    /// Sets the body.
    pub fn with_body(mut self, body: impl Into<Vec<u8>>) -> Response {
        self.body = body.into();
        self
    }

    /// Whether the connection stays open after this response, by the same rule as [`Request::keep_alive`].
    pub fn keep_alive(&self) -> bool {
        keep_alive(self.version, &self.headers)
    }
}

/// Whether a response with this status never has a body: 1xx, 204 and 304 (RFC 9110 section 6.4.1).
pub fn status_has_no_body(status: u16) -> bool {
    (100..200).contains(&status) || status == 204 || status == 304
}

/// The usual reason phrase of a status, or the empty string for one this table does not hold.
pub fn reason_phrase(status: u16) -> &'static str {
    match status {
        100 => "Continue",
        101 => "Switching Protocols",
        200 => "OK",
        201 => "Created",
        202 => "Accepted",
        203 => "Non-Authoritative Information",
        204 => "No Content",
        205 => "Reset Content",
        206 => "Partial Content",
        300 => "Multiple Choices",
        301 => "Moved Permanently",
        302 => "Found",
        303 => "See Other",
        304 => "Not Modified",
        307 => "Temporary Redirect",
        308 => "Permanent Redirect",
        400 => "Bad Request",
        401 => "Unauthorized",
        402 => "Payment Required",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        406 => "Not Acceptable",
        407 => "Proxy Authentication Required",
        408 => "Request Timeout",
        409 => "Conflict",
        410 => "Gone",
        411 => "Length Required",
        412 => "Precondition Failed",
        413 => "Content Too Large",
        414 => "URI Too Long",
        415 => "Unsupported Media Type",
        416 => "Range Not Satisfiable",
        417 => "Expectation Failed",
        421 => "Misdirected Request",
        422 => "Unprocessable Content",
        426 => "Upgrade Required",
        428 => "Precondition Required",
        429 => "Too Many Requests",
        431 => "Request Header Fields Too Large",
        500 => "Internal Server Error",
        501 => "Not Implemented",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        504 => "Gateway Timeout",
        505 => "HTTP Version Not Supported",
        511 => "Network Authentication Required",
        _ => "",
    }
}

/// Why input is not a message this crate accepts. [`ParseError::status`] is the status a server answers.
/// The status is meaningful for the errors of a request; the response parser reports the same kinds for what
/// it reads, and the client decides what to do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseError {
    /// The request line is not `method SP target SP version` with single spaces (400).
    BadRequestLine,
    /// The status line is not `version SP three-digit status SP reason` (400).
    BadStatusLine,
    /// The method is not a token (400).
    BadMethod,
    /// The target is not one of the four forms its method allows, or holds a byte that is not visible ASCII, or a
    /// fragment (400).
    BadTarget,
    /// The version is not `HTTP/` digit `.` digit (400).
    BadVersion,
    /// A version other than 1.0 and 1.1 (505).
    UnsupportedVersion,
    /// A bare LF or a CR that is not followed by LF ends or interrupts a line (400).
    BadLineEnding,
    /// A header line with no colon, or a missing name (400).
    BadHeaderLine,
    /// A header line that starts with a space or tab: obsolete line folding (400).
    ObsoleteFolding,
    /// Whitespace between a header name and its colon (400).
    SpaceBeforeColon,
    /// A header name that is not a token (400).
    BadHeaderName,
    /// A header value with a control character or a byte above 0x7e (400).
    BadHeaderValue,
    /// A request with more than one `Host` line, an HTTP/1.1 request without one, or a `Host` that is not a host
    /// and an optional port (400).
    BadHost,
    /// A `Content-Length` that is not a list of digits that fit in 64 bits (400).
    BadContentLength,
    /// `Content-Length` values that differ (400).
    ConflictingContentLength,
    /// `Transfer-Encoding` and `Content-Length` in one message (400).
    TransferEncodingWithContentLength,
    /// A request with a chunked body, which this crate does not read (411).
    ChunkedNotSupported,
    /// A `Transfer-Encoding` on a request whose final coding is not `chunked`: the body's length cannot be told
    /// (400, RFC 9112 section 6.3).
    BadTransferEncoding,
    /// A response with a `Transfer-Encoding`, which the client does not read.
    TransferEncodingNotSupported,
    /// A response whose body has no `Content-Length` and which is not a status without a body (the client's
    /// limit: it cannot read to the end of the connection).
    MissingContentLength,
    /// The request line is longer than its limit (414).
    RequestLineTooLong,
    /// The status line is longer than its limit.
    StatusLineTooLong,
    /// The header lines are more bytes than their limit (431).
    HeadersTooLarge,
    /// More header lines than the limit (431).
    TooManyHeaders,
    /// A body longer than its limit (413).
    BodyTooLarge,
}

impl ParseError {
    /// The status a server answers a request with this error, or `None` for an error only the response parser
    /// reports (`BadStatusLine`, `StatusLineTooLong`, `MissingContentLength`, `TransferEncodingNotSupported`),
    /// which no server answers with a status.
    pub fn status(self) -> Option<u16> {
        use ParseError::*;
        Some(match self {
            BadRequestLine
            | BadMethod
            | BadTarget
            | BadVersion
            | BadLineEnding
            | BadHeaderLine
            | ObsoleteFolding
            | SpaceBeforeColon
            | BadHeaderName
            | BadHeaderValue
            | BadHost
            | BadContentLength
            | ConflictingContentLength
            | TransferEncodingWithContentLength
            | BadTransferEncoding => 400,
            ChunkedNotSupported => 411,
            BodyTooLarge => 413,
            RequestLineTooLong => 414,
            HeadersTooLarge | TooManyHeaders => 431,
            UnsupportedVersion => 505,
            BadStatusLine
            | StatusLineTooLong
            | MissingContentLength
            | TransferEncodingNotSupported => {
                return None;
            }
        })
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.status() {
            Some(status) => write!(f, "{self:?} (status {status})"),
            None => write!(f, "{self:?}"),
        }
    }
}

impl Error for ParseError {}

/// Why a message cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteError {
    /// The method is not a token.
    BadMethod,
    /// The target is not valid for the method (see [`Request::target_form`]).
    BadTarget,
    /// The status is outside 100 to 599.
    BadStatus,
    /// The reason phrase holds a byte other than tab, space and visible ASCII (so no CR or LF).
    BadReason,
    /// A header name that is not a token.
    BadHeaderName,
    /// A request without exactly one `Host` line, or with a `Host` that is not a valid host and optional port.
    BadHost,
    /// A header value with a control character (CR and LF included), a byte above 0x7e, or whitespace at either end.
    BadHeaderValue,
    /// The caller set `Content-Length`, `Transfer-Encoding` or `Connection`, which the writer owns.
    ReservedHeader,
    /// A body, or a length, on a response whose status has none (1xx, 204, 304; a 304 may have a length), or a
    /// body given to the head-only writer.
    BodyNotAllowed,
}

impl fmt::Display for WriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for WriteError {}

/// See [`Request::authority`].
pub(crate) fn authority_of<'a>(
    method: &Method,
    target: &'a str,
    headers: &'a Headers,
) -> Option<&'a str> {
    let from_target = match target_form(method, target) {
        Some(TargetForm::Authority) => Some(target),
        Some(TargetForm::Absolute) => target
            .split_once("://")
            .and_then(|(_, rest)| rest.split(['/', '?']).next()),
        _ => None,
    };
    from_target
        .or_else(|| headers.get("Host"))
        .filter(|a| !a.is_empty())
}

/// The form of `target` for `method`; see [`Request::target_form`].
pub(crate) fn target_form(method: &Method, target: &str) -> Option<TargetForm> {
    if target.is_empty()
        || !target
            .bytes()
            .all(|b| (0x21..=0x7e).contains(&b) && b != b'#')
    {
        return None;
    }
    if method.as_str() == "CONNECT" {
        return valid_authority(target, true).then_some(TargetForm::Authority);
    }
    if target == "*" {
        return (method.as_str() == "OPTIONS").then_some(TargetForm::Asterisk);
    }
    if target.starts_with('/') {
        return Some(TargetForm::Origin);
    }
    let (scheme, rest) = target.split_once("://")?;
    let mut chars = scheme.chars();
    let scheme_ok = chars.next().is_some_and(|c| c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || "+-.".contains(c));
    let authority = rest.split(['/', '?']).next().unwrap_or_default();
    (scheme_ok && !authority.is_empty() && valid_authority(authority, false))
        .then_some(TargetForm::Absolute)
}

/// `uri-host [":" port]` with a non-empty host; the port is digits, and must be present when `port_required`.
fn valid_authority(value: &str, port_required: bool) -> bool {
    let (host, port) = if let Some(inner) = value.strip_prefix('[') {
        let Some((literal, rest)) = inner.split_once(']') else {
            return false;
        };
        if !valid_ip_literal(literal) {
            return false;
        }
        match rest.strip_prefix(':') {
            Some(port) => (literal, Some(port)),
            None if rest.is_empty() => (literal, None),
            None => return false,
        }
    } else {
        match value.split_once(':') {
            Some((host, port)) => (host, Some(port)),
            None => (value, None),
        }
    };
    let host_ok = if value.starts_with('[') {
        true
    } else {
        valid_reg_name(host)
    };
    let port_ok = match port {
        Some(port) => valid_port(port, port_required),
        None => !port_required,
    };
    host_ok && port_ok
}

/// A registered name or IPv4 address: letters, digits and `-._~` only. This is stricter than RFC 3986, which also
/// allows the sub-delimiters (`a,b`, `a;b`) and percent-encodings: a percent-encoding in a host is a way to hide a
/// byte (`a%00b`, `a%2Fb`, `a%40b`) from one reader and show it to another, and none belongs in a host name.
fn valid_reg_name(host: &str) -> bool {
    !host.is_empty()
        && host
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-._~".contains(&b))
}

/// The inside of `[...]`: an IPv6 address, checked as one. The IPvFuture form is refused.
fn valid_ip_literal(literal: &str) -> bool {
    literal.parse::<Ipv6Addr>().is_ok()
}

/// A port: at most five digits and at most 65535. Empty is allowed unless `required`.
fn valid_port(port: &str, required: bool) -> bool {
    if port.is_empty() {
        return !required;
    }
    port.len() <= 5
        && port.bytes().all(|b| b.is_ascii_digit())
        && port.parse::<u32>().is_ok_and(|n| n <= 65535)
}

/// A `Host` field value: empty (an authority that is missing, RFC 9112 section 3.2) or `uri-host [":" port]`.
pub(crate) fn valid_host_value(value: &str) -> bool {
    value.is_empty() || valid_authority(value, false)
}

// ============================================================================
// Zero-allocation headers, authority, message heads, range, and Retry-After
// ============================================================================

/// Returns `true` when `b` is an RFC 9110 section 5.6.2 `tchar` token byte.
#[inline]
pub(crate) const fn is_tchar(b: u8) -> bool {
    matches!(
        b,
        b'!' | b'#'
            | b'$'
            | b'%'
            | b'&'
            | b'\''
            | b'*'
            | b'+'
            | b'-'
            | b'.'
            | b'^'
            | b'_'
            | b'`'
            | b'|'
            | b'~'
            | b'0'..=b'9'
            | b'A'..=b'Z'
            | b'a'..=b'z'
    )
}

/// Returns `true` when `b` is a valid HTTP header value byte (`HTAB` or visible/space ASCII
/// `0x20..=0x7e`; rejects control characters and non-ASCII `obs-text`).
#[inline]
pub(crate) const fn is_valid_header_value_byte(b: u8) -> bool {
    matches!(b, b'\t' | 0x20..=0x7e)
}

/// Standard HTTP/1.1, HPACK (RFC 7541), and QPACK (RFC 9204) header names.
///
/// Represented as a single byte so known header comparisons are O(1) integer checks with zero
/// heap allocation.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KnownHeader {
    Accept = 0,
    AcceptCharset = 1,
    AcceptEncoding = 2,
    AcceptLanguage = 3,
    AcceptRanges = 4,
    AccessControlAllowCredentials = 5,
    AccessControlAllowHeaders = 6,
    AccessControlAllowMethods = 7,
    AccessControlAllowOrigin = 8,
    AccessControlExposeHeaders = 9,
    AccessControlMaxAge = 10,
    AccessControlRequestHeaders = 11,
    AccessControlRequestMethod = 12,
    Age = 13,
    Allow = 14,
    AltSvc = 15,
    AltUsed = 16,
    Authorization = 17,
    CacheControl = 18,
    Connection = 19,
    ContentDisposition = 20,
    ContentEncoding = 21,
    ContentLanguage = 22,
    ContentLength = 23,
    ContentLocation = 24,
    ContentRange = 25,
    ContentSecurityPolicy = 26,
    ContentType = 27,
    Cookie = 28,
    Date = 29,
    Digest = 30,
    EarlyData = 31,
    Etag = 32,
    Expect = 33,
    Expires = 34,
    Forwarded = 35,
    From = 36,
    Host = 37,
    IfMatch = 38,
    IfModifiedSince = 39,
    IfNoneMatch = 40,
    IfRange = 41,
    IfUnmodifiedSince = 42,
    KeepAlive = 43,
    LastModified = 44,
    Link = 45,
    Location = 46,
    MaxForwards = 47,
    Origin = 48,
    Priority = 49,
    ProxyAuthenticate = 50,
    ProxyAuthorization = 51,
    ProxyConnection = 52,
    Purpose = 53,
    Range = 54,
    Referer = 55,
    Refresh = 56,
    RetryAfter = 57,
    SecWebSocketAccept = 58,
    SecWebSocketKey = 59,
    SecWebSocketProtocol = 60,
    SecWebSocketVersion = 61,
    Server = 62,
    SetCookie = 63,
    StrictTransportSecurity = 64,
    Te = 65,
    TimingAllowOrigin = 66,
    Trailer = 67,
    TransferEncoding = 68,
    Upgrade = 69,
    UpgradeInsecureRequests = 70,
    UserAgent = 71,
    Vary = 72,
    Via = 73,
    WwwAuthenticate = 74,
    XContentTypeOptions = 75,
    XForwardedFor = 76,
    XForwardedHost = 77,
    XForwardedProto = 78,
    XFrameOptions = 79,
    XRequestedWith = 80,
}

impl KnownHeader {
    /// Total number of [`KnownHeader`] variants.
    pub const COUNT: usize = 81;

    /// Decodes a [`KnownHeader`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Accept),
            1 => Some(Self::AcceptCharset),
            2 => Some(Self::AcceptEncoding),
            3 => Some(Self::AcceptLanguage),
            4 => Some(Self::AcceptRanges),
            5 => Some(Self::AccessControlAllowCredentials),
            6 => Some(Self::AccessControlAllowHeaders),
            7 => Some(Self::AccessControlAllowMethods),
            8 => Some(Self::AccessControlAllowOrigin),
            9 => Some(Self::AccessControlExposeHeaders),
            10 => Some(Self::AccessControlMaxAge),
            11 => Some(Self::AccessControlRequestHeaders),
            12 => Some(Self::AccessControlRequestMethod),
            13 => Some(Self::Age),
            14 => Some(Self::Allow),
            15 => Some(Self::AltSvc),
            16 => Some(Self::AltUsed),
            17 => Some(Self::Authorization),
            18 => Some(Self::CacheControl),
            19 => Some(Self::Connection),
            20 => Some(Self::ContentDisposition),
            21 => Some(Self::ContentEncoding),
            22 => Some(Self::ContentLanguage),
            23 => Some(Self::ContentLength),
            24 => Some(Self::ContentLocation),
            25 => Some(Self::ContentRange),
            26 => Some(Self::ContentSecurityPolicy),
            27 => Some(Self::ContentType),
            28 => Some(Self::Cookie),
            29 => Some(Self::Date),
            30 => Some(Self::Digest),
            31 => Some(Self::EarlyData),
            32 => Some(Self::Etag),
            33 => Some(Self::Expect),
            34 => Some(Self::Expires),
            35 => Some(Self::Forwarded),
            36 => Some(Self::From),
            37 => Some(Self::Host),
            38 => Some(Self::IfMatch),
            39 => Some(Self::IfModifiedSince),
            40 => Some(Self::IfNoneMatch),
            41 => Some(Self::IfRange),
            42 => Some(Self::IfUnmodifiedSince),
            43 => Some(Self::KeepAlive),
            44 => Some(Self::LastModified),
            45 => Some(Self::Link),
            46 => Some(Self::Location),
            47 => Some(Self::MaxForwards),
            48 => Some(Self::Origin),
            49 => Some(Self::Priority),
            50 => Some(Self::ProxyAuthenticate),
            51 => Some(Self::ProxyAuthorization),
            52 => Some(Self::ProxyConnection),
            53 => Some(Self::Purpose),
            54 => Some(Self::Range),
            55 => Some(Self::Referer),
            56 => Some(Self::Refresh),
            57 => Some(Self::RetryAfter),
            58 => Some(Self::SecWebSocketAccept),
            59 => Some(Self::SecWebSocketKey),
            60 => Some(Self::SecWebSocketProtocol),
            61 => Some(Self::SecWebSocketVersion),
            62 => Some(Self::Server),
            63 => Some(Self::SetCookie),
            64 => Some(Self::StrictTransportSecurity),
            65 => Some(Self::Te),
            66 => Some(Self::TimingAllowOrigin),
            67 => Some(Self::Trailer),
            68 => Some(Self::TransferEncoding),
            69 => Some(Self::Upgrade),
            70 => Some(Self::UpgradeInsecureRequests),
            71 => Some(Self::UserAgent),
            72 => Some(Self::Vary),
            73 => Some(Self::Via),
            74 => Some(Self::WwwAuthenticate),
            75 => Some(Self::XContentTypeOptions),
            76 => Some(Self::XForwardedFor),
            77 => Some(Self::XForwardedHost),
            78 => Some(Self::XForwardedProto),
            79 => Some(Self::XFrameOptions),
            80 => Some(Self::XRequestedWith),
            _ => None,
        }
    }

    /// Returns the canonical lowercase wire name for this header.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Accept => "accept",
            Self::AcceptCharset => "accept-charset",
            Self::AcceptEncoding => "accept-encoding",
            Self::AcceptLanguage => "accept-language",
            Self::AcceptRanges => "accept-ranges",
            Self::AccessControlAllowCredentials => "access-control-allow-credentials",
            Self::AccessControlAllowHeaders => "access-control-allow-headers",
            Self::AccessControlAllowMethods => "access-control-allow-methods",
            Self::AccessControlAllowOrigin => "access-control-allow-origin",
            Self::AccessControlExposeHeaders => "access-control-expose-headers",
            Self::AccessControlMaxAge => "access-control-max-age",
            Self::AccessControlRequestHeaders => "access-control-request-headers",
            Self::AccessControlRequestMethod => "access-control-request-method",
            Self::Age => "age",
            Self::Allow => "allow",
            Self::AltSvc => "alt-svc",
            Self::AltUsed => "alt-used",
            Self::Authorization => "authorization",
            Self::CacheControl => "cache-control",
            Self::Connection => "connection",
            Self::ContentDisposition => "content-disposition",
            Self::ContentEncoding => "content-encoding",
            Self::ContentLanguage => "content-language",
            Self::ContentLength => "content-length",
            Self::ContentLocation => "content-location",
            Self::ContentRange => "content-range",
            Self::ContentSecurityPolicy => "content-security-policy",
            Self::ContentType => "content-type",
            Self::Cookie => "cookie",
            Self::Date => "date",
            Self::Digest => "digest",
            Self::EarlyData => "early-data",
            Self::Etag => "etag",
            Self::Expect => "expect",
            Self::Expires => "expires",
            Self::Forwarded => "forwarded",
            Self::From => "from",
            Self::Host => "host",
            Self::IfMatch => "if-match",
            Self::IfModifiedSince => "if-modified-since",
            Self::IfNoneMatch => "if-none-match",
            Self::IfRange => "if-range",
            Self::IfUnmodifiedSince => "if-unmodified-since",
            Self::KeepAlive => "keep-alive",
            Self::LastModified => "last-modified",
            Self::Link => "link",
            Self::Location => "location",
            Self::MaxForwards => "max-forwards",
            Self::Origin => "origin",
            Self::Priority => "priority",
            Self::ProxyAuthenticate => "proxy-authenticate",
            Self::ProxyAuthorization => "proxy-authorization",
            Self::ProxyConnection => "proxy-connection",
            Self::Purpose => "purpose",
            Self::Range => "range",
            Self::Referer => "referer",
            Self::Refresh => "refresh",
            Self::RetryAfter => "retry-after",
            Self::SecWebSocketAccept => "sec-websocket-accept",
            Self::SecWebSocketKey => "sec-websocket-key",
            Self::SecWebSocketProtocol => "sec-websocket-protocol",
            Self::SecWebSocketVersion => "sec-websocket-version",
            Self::Server => "server",
            Self::SetCookie => "set-cookie",
            Self::StrictTransportSecurity => "strict-transport-security",
            Self::Te => "te",
            Self::TimingAllowOrigin => "timing-allow-origin",
            Self::Trailer => "trailer",
            Self::TransferEncoding => "transfer-encoding",
            Self::Upgrade => "upgrade",
            Self::UpgradeInsecureRequests => "upgrade-insecure-requests",
            Self::UserAgent => "user-agent",
            Self::Vary => "vary",
            Self::Via => "via",
            Self::WwwAuthenticate => "www-authenticate",
            Self::XContentTypeOptions => "x-content-type-options",
            Self::XForwardedFor => "x-forwarded-for",
            Self::XForwardedHost => "x-forwarded-host",
            Self::XForwardedProto => "x-forwarded-proto",
            Self::XFrameOptions => "x-frame-options",
            Self::XRequestedWith => "x-requested-with",
        }
    }

    /// Returns the canonical lowercase wire name bytes for this header.
    #[inline]
    pub const fn as_bytes(self) -> &'static [u8] {
        self.as_str().as_bytes()
    }

    /// Returns `true` when this header carries credentials or cookies that should never be
    /// indexed in HPACK/QPACK dynamic tables and should be stripped on cross-origin redirects.
    #[inline]
    pub const fn is_sensitive_by_default(self) -> bool {
        matches!(
            self,
            Self::Authorization | Self::ProxyAuthorization | Self::Cookie | Self::SetCookie
        )
    }

    /// Length-bucketed exact lowercase lookup (used by HTTP/2 and HTTP/3 where wire names must
    /// already be lowercase).
    #[inline]
    pub fn from_lowercase_bytes(bytes: &[u8]) -> Option<Self> {
        match bytes.len() {
            2 => match bytes {
                b"te" => Some(Self::Te),
                _ => None,
            },
            3 => match bytes {
                b"age" => Some(Self::Age),
                b"via" => Some(Self::Via),
                _ => None,
            },
            4 => match bytes {
                b"date" => Some(Self::Date),
                b"etag" => Some(Self::Etag),
                b"from" => Some(Self::From),
                b"host" => Some(Self::Host),
                b"link" => Some(Self::Link),
                b"vary" => Some(Self::Vary),
                _ => None,
            },
            5 => match bytes {
                b"allow" => Some(Self::Allow),
                b"range" => Some(Self::Range),
                _ => None,
            },
            6 => match bytes {
                b"accept" => Some(Self::Accept),
                b"cookie" => Some(Self::Cookie),
                b"digest" => Some(Self::Digest),
                b"expect" => Some(Self::Expect),
                b"origin" => Some(Self::Origin),
                b"server" => Some(Self::Server),
                _ => None,
            },
            7 => match bytes {
                b"alt-svc" => Some(Self::AltSvc),
                b"expires" => Some(Self::Expires),
                b"purpose" => Some(Self::Purpose),
                b"referer" => Some(Self::Referer),
                b"refresh" => Some(Self::Refresh),
                b"trailer" => Some(Self::Trailer),
                b"upgrade" => Some(Self::Upgrade),
                _ => None,
            },
            8 => match bytes {
                b"alt-used" => Some(Self::AltUsed),
                b"if-match" => Some(Self::IfMatch),
                b"if-range" => Some(Self::IfRange),
                b"location" => Some(Self::Location),
                b"priority" => Some(Self::Priority),
                _ => None,
            },
            9 => match bytes {
                b"forwarded" => Some(Self::Forwarded),
                _ => None,
            },
            10 => match bytes {
                b"connection" => Some(Self::Connection),
                b"early-data" => Some(Self::EarlyData),
                b"keep-alive" => Some(Self::KeepAlive),
                b"set-cookie" => Some(Self::SetCookie),
                b"user-agent" => Some(Self::UserAgent),
                _ => None,
            },
            11 => match bytes {
                b"retry-after" => Some(Self::RetryAfter),
                _ => None,
            },
            12 => match bytes {
                b"content-type" => Some(Self::ContentType),
                b"max-forwards" => Some(Self::MaxForwards),
                _ => None,
            },
            13 => match bytes {
                b"accept-ranges" => Some(Self::AcceptRanges),
                b"authorization" => Some(Self::Authorization),
                b"cache-control" => Some(Self::CacheControl),
                b"content-range" => Some(Self::ContentRange),
                b"if-none-match" => Some(Self::IfNoneMatch),
                b"last-modified" => Some(Self::LastModified),
                _ => None,
            },
            14 => match bytes {
                b"accept-charset" => Some(Self::AcceptCharset),
                b"content-length" => Some(Self::ContentLength),
                _ => None,
            },
            15 => match bytes {
                b"accept-encoding" => Some(Self::AcceptEncoding),
                b"accept-language" => Some(Self::AcceptLanguage),
                b"x-forwarded-for" => Some(Self::XForwardedFor),
                b"x-frame-options" => Some(Self::XFrameOptions),
                _ => None,
            },
            16 => match bytes {
                b"content-encoding" => Some(Self::ContentEncoding),
                b"content-language" => Some(Self::ContentLanguage),
                b"content-location" => Some(Self::ContentLocation),
                b"proxy-connection" => Some(Self::ProxyConnection),
                b"www-authenticate" => Some(Self::WwwAuthenticate),
                b"x-forwarded-host" => Some(Self::XForwardedHost),
                b"x-requested-with" => Some(Self::XRequestedWith),
                _ => None,
            },
            17 => match bytes {
                b"if-modified-since" => Some(Self::IfModifiedSince),
                b"sec-websocket-key" => Some(Self::SecWebSocketKey),
                b"transfer-encoding" => Some(Self::TransferEncoding),
                b"x-forwarded-proto" => Some(Self::XForwardedProto),
                _ => None,
            },
            18 => match bytes {
                b"proxy-authenticate" => Some(Self::ProxyAuthenticate),
                _ => None,
            },
            19 => match bytes {
                b"content-disposition" => Some(Self::ContentDisposition),
                b"if-unmodified-since" => Some(Self::IfUnmodifiedSince),
                b"proxy-authorization" => Some(Self::ProxyAuthorization),
                b"timing-allow-origin" => Some(Self::TimingAllowOrigin),
                _ => None,
            },
            20 => match bytes {
                b"sec-websocket-accept" => Some(Self::SecWebSocketAccept),
                _ => None,
            },
            21 => match bytes {
                b"sec-websocket-version" => Some(Self::SecWebSocketVersion),
                _ => None,
            },
            22 => match bytes {
                b"access-control-max-age" => Some(Self::AccessControlMaxAge),
                b"sec-websocket-protocol" => Some(Self::SecWebSocketProtocol),
                b"x-content-type-options" => Some(Self::XContentTypeOptions),
                _ => None,
            },
            23 => match bytes {
                b"content-security-policy" => Some(Self::ContentSecurityPolicy),
                _ => None,
            },
            25 => match bytes {
                b"strict-transport-security" => Some(Self::StrictTransportSecurity),
                b"upgrade-insecure-requests" => Some(Self::UpgradeInsecureRequests),
                _ => None,
            },
            27 => match bytes {
                b"access-control-allow-origin" => Some(Self::AccessControlAllowOrigin),
                _ => None,
            },
            28 => match bytes {
                b"access-control-allow-headers" => Some(Self::AccessControlAllowHeaders),
                b"access-control-allow-methods" => Some(Self::AccessControlAllowMethods),
                _ => None,
            },
            29 => match bytes {
                b"access-control-expose-headers" => Some(Self::AccessControlExposeHeaders),
                b"access-control-request-method" => Some(Self::AccessControlRequestMethod),
                _ => None,
            },
            30 => match bytes {
                b"access-control-request-headers" => Some(Self::AccessControlRequestHeaders),
                _ => None,
            },
            32 => match bytes {
                b"access-control-allow-credentials" => Some(Self::AccessControlAllowCredentials),
                _ => None,
            },
            _ => None,
        }
    }

    /// Fast length-bucketed ASCII case-insensitive lookup.
    #[inline]
    pub fn from_bytes_ignore_ascii_case(bytes: &[u8]) -> Option<Self> {
        let len = bytes.len();
        if len > 32 {
            return None;
        }
        let mut lower = [0u8; 32];
        for (dst, &src) in lower[..len].iter_mut().zip(bytes.iter()) {
            *dst = src.to_ascii_lowercase();
        }
        Self::from_lowercase_bytes(&lower[..len])
    }
}

/// Why a header name or value was refused at construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderError {
    /// Header name is empty or contains a byte outside RFC 9110 `tchar`.
    InvalidName,
    /// Header value contains a control byte (other than `HTAB`) or a byte above `0x7e`.
    InvalidValue,
}

impl fmt::Display for HeaderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidName => f.write_str("invalid HTTP header name"),
            Self::InvalidValue => f.write_str("invalid HTTP header value"),
        }
    }
}

impl Error for HeaderError {}

/// A validated, lowercase, non-known RFC 9110 header name token.
///
/// Constructible only through [`HeaderName`] constructors, which enforce non-empty `tchar` bytes,
/// normalize ASCII uppercase to lowercase, and promote known names to [`HeaderName::Known`]. This
/// prevents forging reserved framing headers (such as `content-length`), pseudo-headers, CRLF
/// bytes, or non-UTF-8 bytes via [`HeaderName::Custom`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CustomHeaderName(Piece);

impl CustomHeaderName {
    /// Returns the validated lowercase ASCII header name bytes.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_slice()
    }

    /// Returns the validated lowercase ASCII header name as a `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        std::str::from_utf8(self.0.as_slice()).expect("CustomHeaderName bytes are validated ASCII")
    }

    /// Borrows the backing [`Piece`].
    #[inline]
    pub fn as_piece(&self) -> &Piece {
        &self.0
    }
}

/// A validated, lowercase ASCII HTTP header name.
///
/// Standard headers are stored inline as [`KnownHeader`]; non-standard headers keep their
/// validated lowercase bytes in a [`CustomHeaderName`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum HeaderName {
    Known(KnownHeader),
    Custom(CustomHeaderName),
}

impl HeaderName {
    /// Constructs a [`HeaderName`] from a [`KnownHeader`] with zero allocation.
    #[inline]
    pub const fn from_known(known: KnownHeader) -> Self {
        Self::Known(known)
    }

    /// Validates `bytes` as an RFC 9110 token and normalizes ASCII uppercase letters to lowercase.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HeaderError> {
        if bytes.is_empty() || !bytes.iter().all(|&b| is_tchar(b)) {
            return Err(HeaderError::InvalidName);
        }
        if let Some(known) = KnownHeader::from_bytes_ignore_ascii_case(bytes) {
            return Ok(Self::Known(known));
        }
        let mut lower = Vec::with_capacity(bytes.len());
        for &b in bytes {
            lower.push(b.to_ascii_lowercase());
        }
        Ok(Self::Custom(CustomHeaderName(Piece::from(lower))))
    }

    /// Validates `piece` as an RFC 9110 token. Returns [`HeaderName::Known`] for known names,
    /// reuses `piece` with zero allocation when already lowercase, or allocates a lowercased copy
    /// for mixed-case custom names.
    pub fn from_piece(piece: Piece) -> Result<Self, HeaderError> {
        let bytes = piece.as_slice();
        if bytes.is_empty() || !bytes.iter().all(|&b| is_tchar(b)) {
            return Err(HeaderError::InvalidName);
        }
        if let Some(known) = KnownHeader::from_bytes_ignore_ascii_case(bytes) {
            return Ok(Self::Known(known));
        }
        if !bytes.iter().any(|b| b.is_ascii_uppercase()) {
            return Ok(Self::Custom(CustomHeaderName(piece)));
        }
        let mut lower = Vec::with_capacity(bytes.len());
        for &b in bytes {
            lower.push(b.to_ascii_lowercase());
        }
        Ok(Self::Custom(CustomHeaderName(Piece::from(lower))))
    }

    /// Validates a `'static` string slice as a header name with zero allocation when lowercase or
    /// known.
    pub fn from_static(name: &'static str) -> Result<Self, HeaderError> {
        Self::from_piece(Piece::from_static(name.as_bytes()))
    }

    /// Returns the canonical lowercase header name bytes.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Known(k) => k.as_bytes(),
            Self::Custom(c) => c.as_bytes(),
        }
    }

    /// Returns the canonical lowercase header name as a `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        match self {
            Self::Known(k) => k.as_str(),
            Self::Custom(c) => c.as_str(),
        }
    }

    /// Compares this header name to `other`, ignoring ASCII case.
    #[inline]
    pub fn eq_ignore_ascii_case(&self, other: &str) -> bool {
        self.as_str().eq_ignore_ascii_case(other)
    }
}

impl From<KnownHeader> for HeaderName {
    #[inline]
    fn from(known: KnownHeader) -> Self {
        Self::Known(known)
    }
}

impl fmt::Display for HeaderName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A validated HTTP header field value backed by a [`Piece`], with a `sensitive` flag for
/// never-indexed HPACK/QPACK encoding and redirect credential scrubbing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderValue {
    bytes: Piece,
    sensitive: bool,
}

impl HeaderValue {
    /// Validates `piece` (`0x09` or `0x20..=0x7e`) with zero allocation.
    #[inline]
    pub fn from_piece(piece: Piece) -> Result<Self, HeaderError> {
        if !piece
            .as_slice()
            .iter()
            .all(|&b| is_valid_header_value_byte(b))
        {
            return Err(HeaderError::InvalidValue);
        }
        Ok(Self {
            bytes: piece,
            sensitive: false,
        })
    }

    /// Validates and copies `bytes` into a [`HeaderValue`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HeaderError> {
        if !bytes.iter().all(|&b| is_valid_header_value_byte(b)) {
            return Err(HeaderError::InvalidValue);
        }
        Ok(Self {
            bytes: Piece::from(bytes.to_vec()),
            sensitive: false,
        })
    }

    /// Validates a `'static` string slice as a [`HeaderValue`] with zero allocation.
    #[inline]
    pub fn from_static(value: &'static str) -> Result<Self, HeaderError> {
        Self::from_piece(Piece::from_static(value.as_bytes()))
    }

    /// Marks whether this value is sensitive (never indexed by HPACK/QPACK; stripped on redirect).
    #[inline]
    pub const fn with_sensitive(mut self, sensitive: bool) -> Self {
        self.sensitive = sensitive;
        self
    }

    /// Updates the sensitivity flag in place.
    #[inline]
    pub fn set_sensitive(&mut self, sensitive: bool) {
        self.sensitive = sensitive;
    }

    /// Returns `true` when this value is marked sensitive.
    #[inline]
    pub const fn is_sensitive(&self) -> bool {
        self.sensitive
    }

    /// Borrows the value's bytes.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Borrows the backing [`Piece`].
    #[inline]
    pub fn as_piece(&self) -> &Piece {
        &self.bytes
    }

    /// Returns the value as a `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        std::str::from_utf8(self.bytes.as_slice()).expect("HeaderValue bytes are validated ASCII")
    }

    /// Returns the byte length of the value.
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Returns `true` when the value has zero bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }
}

impl fmt::Display for HeaderValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A single validated HTTP header field (`name` + `value`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderField {
    pub name: HeaderName,
    pub value: HeaderValue,
}

impl HeaderField {
    /// Creates a new header field.
    #[inline]
    pub fn new(name: impl Into<HeaderName>, value: HeaderValue) -> Self {
        Self {
            name: name.into(),
            value,
        }
    }
}

/// Reusable, capacity-preserving list of validated [`HeaderField`] entries.
///
/// Calling [`HeaderList::clear`] drops all [`Piece`] references while retaining the backing `Vec`
/// allocation so recycled frames avoid steady-state reallocations.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HeaderList {
    fields: Vec<HeaderField>,
}

impl HeaderList {
    /// Creates an empty header list.
    #[inline]
    pub const fn new() -> Self {
        Self { fields: Vec::new() }
    }

    /// Creates an empty header list with preallocated slot capacity.
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            fields: Vec::with_capacity(capacity),
        }
    }

    /// Returns the current backing `Vec` capacity.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.fields.capacity()
    }

    /// Clears all fields while preserving the backing `Vec` allocation.
    #[inline]
    pub fn clear(&mut self) {
        self.fields.clear();
    }

    /// Appends a header field by name and value.
    #[inline]
    pub fn push(&mut self, name: impl Into<HeaderName>, value: HeaderValue) {
        self.fields.push(HeaderField {
            name: name.into(),
            value,
        });
    }

    /// Appends a preconstructed [`HeaderField`].
    #[inline]
    pub fn push_field(&mut self, field: HeaderField) {
        self.fields.push(field);
    }

    /// Returns the first value matching `name`.
    #[inline]
    pub fn get(&self, name: &HeaderName) -> Option<&HeaderValue> {
        self.fields
            .iter()
            .find(|f| &f.name == name)
            .map(|f| &f.value)
    }

    /// Returns the first value matching a [`KnownHeader`].
    #[inline]
    pub fn get_known(&self, name: KnownHeader) -> Option<&HeaderValue> {
        let target = HeaderName::Known(name);
        self.get(&target)
    }

    /// Returns the first value matching `name`, ignoring ASCII case.
    #[inline]
    pub fn get_str(&self, name: &str) -> Option<&HeaderValue> {
        if let Some(known) = KnownHeader::from_bytes_ignore_ascii_case(name.as_bytes()) {
            return self.get_known(known);
        }
        self.fields
            .iter()
            .find(|f| f.name.eq_ignore_ascii_case(name))
            .map(|f| &f.value)
    }

    /// Iterates over every value matching `name` in insertion order.
    #[inline]
    pub fn get_all<'a>(&'a self, name: &'a HeaderName) -> impl Iterator<Item = &'a HeaderValue> {
        self.fields
            .iter()
            .filter(move |f| &f.name == name)
            .map(|f| &f.value)
    }

    /// Iterates over every value matching a [`KnownHeader`] in insertion order.
    #[inline]
    pub fn get_all_known(&self, name: KnownHeader) -> impl Iterator<Item = &HeaderValue> {
        self.fields
            .iter()
            .filter(move |f| f.name == HeaderName::Known(name))
            .map(|f| &f.value)
    }

    /// Returns `true` if any field matches `name`.
    #[inline]
    pub fn contains(&self, name: &HeaderName) -> bool {
        self.get(name).is_some()
    }

    /// Returns `true` if any field matches `name`.
    #[inline]
    pub fn contains_known(&self, name: KnownHeader) -> bool {
        self.get_known(name).is_some()
    }

    /// Iterates over all fields in insertion order.
    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, HeaderField> {
        self.fields.iter()
    }

    /// Returns the number of header fields.
    #[inline]
    pub fn len(&self) -> usize {
        self.fields.len()
    }

    /// Returns `true` when there are no header fields.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.fields.is_empty()
    }

    /// Retains only fields satisfying `predicate`.
    #[inline]
    pub fn retain<F: FnMut(&HeaderField) -> bool>(&mut self, predicate: F) {
        self.fields.retain(predicate);
    }

    /// Removes every field matching `name`.
    #[inline]
    pub fn remove_all(&mut self, name: &HeaderName) {
        self.fields.retain(|f| &f.name != name);
    }

    /// Removes every field matching a [`KnownHeader`].
    #[inline]
    pub fn remove_all_known(&mut self, name: KnownHeader) {
        let target = HeaderName::Known(name);
        self.fields.retain(|f| f.name != target);
    }
}

/// URI scheme supported by HTTP transports.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scheme {
    Http = 0,
    Https = 1,
}

impl Scheme {
    /// Decodes a [`Scheme`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Http),
            1 => Some(Self::Https),
            _ => None,
        }
    }

    /// Returns the lowercase wire scheme name.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Http => "http",
            Self::Https => "https",
        }
    }

    /// Returns the default TCP/UDP port for this scheme (`80` or `443`).
    #[inline]
    pub const fn default_port(self) -> u16 {
        match self {
            Self::Http => 80,
            Self::Https => 443,
        }
    }

    /// Parses `"http"` or `"https"` ignoring ASCII case.
    #[inline]
    pub fn from_bytes_ignore_ascii_case(bytes: &[u8]) -> Option<Self> {
        if bytes.eq_ignore_ascii_case(b"http") {
            Some(Self::Http)
        } else if bytes.eq_ignore_ascii_case(b"https") {
            Some(Self::Https)
        } else {
            None
        }
    }
}

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Why an [`Authority`] string was refused at construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthorityError {
    /// Authority was empty.
    Empty,
    /// Host portion was not a valid registered name, IPv4 literal, or bracketed IPv6 literal.
    InvalidHost,
    /// Port portion after `:` was empty, non-digit, or above `65535`.
    InvalidPort,
}

impl fmt::Display for AuthorityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("empty authority"),
            Self::InvalidHost => f.write_str("invalid authority host"),
            Self::InvalidPort => f.write_str("invalid authority port"),
        }
    }
}

impl Error for AuthorityError {}

/// A validated HTTP authority (`host[:port]`): registered name, IPv4 literal, or bracketed IPv6
/// literal with an optional `u16` port.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Authority {
    raw: Piece,
    host_end: usize,
    bracketed_ipv6: bool,
    port: Option<u16>,
}

impl Authority {
    /// Validates and wraps `raw` as an [`Authority`] with zero allocation.
    pub fn parse(raw: Piece) -> Result<Self, AuthorityError> {
        let s = std::str::from_utf8(raw.as_slice()).map_err(|_| AuthorityError::InvalidHost)?;
        if s.is_empty() {
            return Err(AuthorityError::Empty);
        }

        let (host_end, bracketed_ipv6, port_str) = if let Some(inner) = s.strip_prefix('[') {
            let Some((literal, rest)) = inner.split_once(']') else {
                return Err(AuthorityError::InvalidHost);
            };
            if !valid_ip_literal(literal) {
                return Err(AuthorityError::InvalidHost);
            }
            let host_end = 1 + literal.len() + 1;
            let port_str = match rest.strip_prefix(':') {
                Some(p) => Some(p),
                None if rest.is_empty() => None,
                None => return Err(AuthorityError::InvalidHost),
            };
            (host_end, true, port_str)
        } else {
            let (host, port_str) = match s.split_once(':') {
                Some((h, p)) => (h, Some(p)),
                None => (s, None),
            };
            if !valid_reg_name(host) {
                return Err(AuthorityError::InvalidHost);
            }
            (host.len(), false, port_str)
        };

        let port = match port_str {
            None => None,
            Some(p) => {
                if p.is_empty() || p.len() > 5 || !p.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(AuthorityError::InvalidPort);
                }
                let parsed = p.parse::<u16>().map_err(|_| AuthorityError::InvalidPort)?;
                Some(parsed)
            }
        };

        Ok(Self {
            raw,
            host_end,
            bracketed_ipv6,
            port,
        })
    }

    /// Validates and copies `bytes` into an [`Authority`].
    pub fn parse_bytes(bytes: &[u8]) -> Result<Self, AuthorityError> {
        Self::parse(Piece::from(bytes.to_vec()))
    }

    /// Validates a `'static` string slice as an [`Authority`] with zero allocation.
    pub fn parse_static(raw: &'static str) -> Result<Self, AuthorityError> {
        Self::parse(Piece::from_static(raw.as_bytes()))
    }

    /// Returns the full validated authority (`host` or `host:port`).
    #[inline]
    pub fn as_str(&self) -> &str {
        std::str::from_utf8(self.raw.as_slice()).expect("Authority bytes are validated ASCII")
    }

    /// Returns the host portion, keeping brackets for IPv6 literals (e.g., `[::1]`).
    #[inline]
    pub fn host(&self) -> &str {
        &self.as_str()[..self.host_end]
    }

    /// Returns the host portion without brackets for IPv6 literals (e.g., `::1`).
    #[inline]
    pub fn host_unbracketed(&self) -> &str {
        let host = self.host();
        if self.bracketed_ipv6 {
            &host[1..host.len() - 1]
        } else {
            host
        }
    }

    /// Returns the explicit port if one was present.
    #[inline]
    pub const fn port(&self) -> Option<u16> {
        self.port
    }

    /// Returns the explicit port, or `scheme.default_port()` when omitted.
    #[inline]
    pub const fn effective_port(&self, scheme: Scheme) -> u16 {
        match self.port {
            Some(p) => p,
            None => scheme.default_port(),
        }
    }
}

impl fmt::Display for Authority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Zero-copy request head shared across HTTP/1.1, HTTP/2, and HTTP/3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RequestHead {
    pub method: Method,
    pub scheme: Option<Scheme>,
    pub authority: Option<Authority>,
    pub target: Piece,
    pub version: Version,
    pub headers: HeaderList,
    pub early_data: bool,
}

impl RequestHead {
    /// Creates an HTTP/1.1 request head with empty headers.
    pub fn new(method: Method, target: Piece) -> Self {
        Self {
            method,
            scheme: None,
            authority: None,
            target,
            version: Version::Http11,
            headers: HeaderList::new(),
            early_data: false,
        }
    }

    /// Sets the protocol version.
    #[inline]
    pub fn with_version(mut self, version: Version) -> Self {
        self.version = version;
        self
    }

    /// Sets the URI scheme.
    #[inline]
    pub fn with_scheme(mut self, scheme: Scheme) -> Self {
        self.scheme = Some(scheme);
        self
    }

    /// Sets the validated authority.
    #[inline]
    pub fn with_authority(mut self, authority: Authority) -> Self {
        self.authority = Some(authority);
        self
    }

    /// Appends a formatted `Range: bytes=...` header.
    pub fn with_range(mut self, range: ByteRange) -> Self {
        self.headers
            .push(KnownHeader::Range, range.to_header_value());
        self
    }

    /// Returns `true` when this request arrived inside TLS/QUIC 0-RTT early data.
    #[inline]
    pub const fn is_early_data(&self) -> bool {
        self.early_data
    }

    /// Clears transient pieces while preserving `headers` `Vec` capacity for frame reuse.
    #[inline]
    pub fn clear_for_reuse(&mut self) {
        self.method = Method::Get;
        self.scheme = None;
        self.authority = None;
        self.target = Piece::default();
        self.version = Version::Http11;
        self.headers.clear();
        self.early_data = false;
    }
}

/// Zero-copy response head shared across HTTP/1.1, HTTP/2, and HTTP/3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResponseHead {
    pub status: u16,
    pub version: Version,
    pub headers: HeaderList,
}

impl ResponseHead {
    /// Creates an HTTP/1.1 response head with the given status code and empty headers.
    #[inline]
    pub fn new(status: u16) -> Self {
        Self {
            status,
            version: Version::Http11,
            headers: HeaderList::new(),
        }
    }

    /// Sets the protocol version.
    #[inline]
    pub fn with_version(mut self, version: Version) -> Self {
        self.version = version;
        self
    }

    /// Clears transient pieces while preserving `headers` `Vec` capacity for frame reuse.
    #[inline]
    pub fn clear_for_reuse(&mut self) {
        self.status = 200;
        self.version = Version::Http11;
        self.headers.clear();
    }
}

/// Why a `Range` or `Content-Range` header was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeError {
    /// Range unit was not `bytes`.
    UnsupportedUnit,
    /// Header syntax was empty or malformed.
    Malformed,
    /// `start > end` in an inclusive byte range.
    InvertedRange,
    /// Suffix byte range length was zero (`bytes=-0`).
    ZeroSuffixLength,
    /// `Content-Range` `end >= complete_length`.
    RangeExceedsCompleteLength,
    /// Numeric value overflowed `u64`.
    Overflow,
}

impl fmt::Display for RangeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedUnit => f.write_str("unsupported range unit (expected bytes)"),
            Self::Malformed => f.write_str("malformed range header"),
            Self::InvertedRange => f.write_str("inverted byte range (start > end)"),
            Self::ZeroSuffixLength => f.write_str("zero suffix byte range length"),
            Self::RangeExceedsCompleteLength => {
                f.write_str("content-range end meets or exceeds complete length")
            }
            Self::Overflow => f.write_str("range integer overflow"),
        }
    }
}

impl Error for RangeError {}

/// An RFC 9110 section 14.1.2 byte range specifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteRange {
    /// `bytes=start-end` (inclusive; `start <= end`).
    FromTo { start: u64, end: u64 },
    /// `bytes=start-` (from `start` through the end of the representation).
    From { start: u64 },
    /// `bytes=-len` (the final `len` bytes; `len > 0`).
    Suffix { len: NonZeroU64 },
}

/// Alias for [`ByteRange`].
pub type RangeSpec = ByteRange;

impl ByteRange {
    /// Validates and constructs an inclusive `start-end` range (`start <= end`).
    pub fn from_to(start: u64, end: u64) -> Result<Self, RangeError> {
        if start > end {
            return Err(RangeError::InvertedRange);
        }
        Ok(Self::FromTo { start, end })
    }

    /// Constructs an open-ended `start-` range.
    #[inline]
    pub const fn from(start: u64) -> Self {
        Self::From { start }
    }

    /// Validates and constructs a suffix `-len` range (`len > 0`).
    pub fn suffix(len: u64) -> Result<Self, RangeError> {
        let len = NonZeroU64::new(len).ok_or(RangeError::ZeroSuffixLength)?;
        Ok(Self::Suffix { len })
    }

    /// Formats this range as a valid `Range` header value (`bytes=...`).
    pub fn to_header_value(&self) -> HeaderValue {
        let formatted = self.to_string();
        HeaderValue::from_piece(Piece::from(formatted.into_bytes()))
            .expect("formatted ByteRange is always valid ASCII")
    }
}

impl fmt::Display for ByteRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::FromTo { start, end } => write!(f, "bytes={start}-{end}"),
            Self::From { start } => write!(f, "bytes={start}-"),
            Self::Suffix { len } => write!(f, "bytes=-{len}"),
        }
    }
}

fn trim_ows(mut bytes: &[u8]) -> &[u8] {
    while let Some(&b) = bytes.first() {
        if b == b' ' || b == b'\t' {
            bytes = &bytes[1..];
        } else {
            break;
        }
    }
    while let Some(&b) = bytes.last() {
        if b == b' ' || b == b'\t' {
            bytes = &bytes[..bytes.len() - 1];
        } else {
            break;
        }
    }
    bytes
}

fn parse_u64_digits(bytes: &[u8]) -> Result<u64, RangeError> {
    if bytes.is_empty() || !bytes.iter().all(|b| b.is_ascii_digit()) {
        return Err(RangeError::Malformed);
    }
    let mut acc = 0u64;
    for &b in bytes {
        let digit = u64::from(b - b'0');
        acc = acc
            .checked_mul(10)
            .and_then(|v| v.checked_add(digit))
            .ok_or(RangeError::Overflow)?;
    }
    Ok(acc)
}

/// Parses an RFC 9110 `Range` header value (`bytes=<range-set>`) into one or more [`ByteRange`]
/// specifiers.
///
/// Rejects non-`bytes` units, empty range sets, empty list elements, inverted `start > end`
/// ranges, zero suffix lengths (`bytes=-0`), and `u64` overflows.
pub fn parse_range_header(input: &[u8]) -> Result<Vec<ByteRange>, RangeError> {
    let trimmed = trim_ows(input);
    let Some(eq_pos) = trimmed.iter().position(|&b| b == b'=') else {
        return Err(RangeError::Malformed);
    };
    let unit = &trimmed[..eq_pos];
    if !unit.eq_ignore_ascii_case(b"bytes") {
        return Err(RangeError::UnsupportedUnit);
    }
    let rest = trim_ows(&trimmed[eq_pos + 1..]);
    if rest.is_empty() {
        return Err(RangeError::Malformed);
    }

    let mut ranges = Vec::new();
    for raw_spec in rest.split(|&b| b == b',') {
        let spec = trim_ows(raw_spec);
        if spec.is_empty() {
            return Err(RangeError::Malformed);
        }
        let Some(dash_pos) = spec.iter().position(|&b| b == b'-') else {
            return Err(RangeError::Malformed);
        };
        let left = &spec[..dash_pos];
        let right = &spec[dash_pos + 1..];
        if right.contains(&b'-') {
            return Err(RangeError::Malformed);
        }
        match (left.is_empty(), right.is_empty()) {
            (true, true) => return Err(RangeError::Malformed),
            (true, false) => {
                let len = parse_u64_digits(right)?;
                ranges.push(ByteRange::suffix(len)?);
            }
            (false, true) => {
                let start = parse_u64_digits(left)?;
                ranges.push(ByteRange::From { start });
            }
            (false, false) => {
                let start = parse_u64_digits(left)?;
                let end = parse_u64_digits(right)?;
                ranges.push(ByteRange::from_to(start, end)?);
            }
        }
    }
    Ok(ranges)
}

/// An RFC 9110 section 14.4 `Content-Range` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContentRange {
    /// `bytes start-end/complete_length` (or `None` for `/*`).
    Satisfied {
        start: u64,
        end: u64,
        complete_length: Option<u64>,
    },
    /// `bytes */complete_length` (returned on `416 Range Not Satisfiable`).
    Unsatisfied { complete_length: u64 },
}

impl ContentRange {
    /// Formats this content range as a valid `Content-Range` [`HeaderValue`].
    pub fn to_header_value(&self) -> HeaderValue {
        let formatted = self.to_string();
        HeaderValue::from_piece(Piece::from(formatted.into_bytes()))
            .expect("formatted ContentRange is always valid ASCII")
    }
}

impl fmt::Display for ContentRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Satisfied {
                start,
                end,
                complete_length: Some(total),
            } => write!(f, "bytes {start}-{end}/{total}"),
            Self::Satisfied {
                start,
                end,
                complete_length: None,
            } => write!(f, "bytes {start}-{end}/*"),
            Self::Unsatisfied { complete_length } => write!(f, "bytes */{complete_length}"),
        }
    }
}

/// Parses an RFC 9110 `Content-Range` header value (`bytes start-end/total`, `bytes start-end/*`,
/// or `bytes */total`).
///
/// Enforces `start <= end`, `end < complete_length` when known, and refuses `bytes */*`.
pub fn parse_content_range(input: &[u8]) -> Result<ContentRange, RangeError> {
    let trimmed = trim_ows(input);
    let Some(sp_pos) = trimmed.iter().position(|&b| b == b' ') else {
        return Err(RangeError::Malformed);
    };
    let unit = &trimmed[..sp_pos];
    if !unit.eq_ignore_ascii_case(b"bytes") {
        return Err(RangeError::UnsupportedUnit);
    }
    let rest = &trimmed[sp_pos + 1..];
    let Some(slash_pos) = rest.iter().position(|&b| b == b'/') else {
        return Err(RangeError::Malformed);
    };
    let range_part = &rest[..slash_pos];
    let length_part = &rest[slash_pos + 1..];
    if length_part.contains(&b'/') {
        return Err(RangeError::Malformed);
    }

    if range_part == b"*" {
        if length_part == b"*" {
            return Err(RangeError::Malformed);
        }
        let complete_length = parse_u64_digits(length_part)?;
        return Ok(ContentRange::Unsatisfied { complete_length });
    }

    let Some(dash_pos) = range_part.iter().position(|&b| b == b'-') else {
        return Err(RangeError::Malformed);
    };
    let start_part = &range_part[..dash_pos];
    let end_part = &range_part[dash_pos + 1..];
    if end_part.contains(&b'-') {
        return Err(RangeError::Malformed);
    }
    let start = parse_u64_digits(start_part)?;
    let end = parse_u64_digits(end_part)?;
    if start > end {
        return Err(RangeError::InvertedRange);
    }

    let complete_length = if length_part == b"*" {
        None
    } else {
        let total = parse_u64_digits(length_part)?;
        if end >= total {
            return Err(RangeError::RangeExceedsCompleteLength);
        }
        Some(total)
    };

    Ok(ContentRange::Satisfied {
        start,
        end,
        complete_length,
    })
}

/// Why a `Retry-After` header value was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetryAfterError {
    /// Input was empty after trimming optional whitespace.
    Empty,
    /// Input was neither non-negative decimal delta-seconds nor an RFC 9110 IMF-fixdate.
    Malformed,
    /// Date components were out of calendar range (e.g., Feb 29 on a non-leap year or hour 24).
    InvalidDate,
    /// Day-of-week name did not match the calendar date.
    WeekdayMismatch,
    /// Date preceded the Unix epoch (`1970-01-01 00:00:00 GMT`).
    PreEpochDate,
    /// Delta-seconds value overflowed `u64`.
    Overflow,
}

impl fmt::Display for RetryAfterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("empty Retry-After value"),
            Self::Malformed => f.write_str("malformed Retry-After value"),
            Self::InvalidDate => f.write_str("invalid HTTP date in Retry-After"),
            Self::WeekdayMismatch => f.write_str("HTTP date weekday does not match calendar date"),
            Self::PreEpochDate => f.write_str("HTTP date precedes Unix epoch (1970-01-01)"),
            Self::Overflow => f.write_str("Retry-After delta-seconds overflow"),
        }
    }
}

impl Error for RetryAfterError {}

/// Parsed RFC 9110 section 10.2.3 `Retry-After` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetryAfter {
    /// Non-negative delay in seconds (`Retry-After: 120`).
    DelaySeconds(u64),
    /// IMF-fixdate converted to Unix epoch seconds (`Retry-After: Sun, 06 Nov 1994 08:49:37 GMT`).
    HttpDate(u64),
}

impl RetryAfter {
    /// Returns the delay as a [`Duration`] when this is [`RetryAfter::DelaySeconds`].
    #[inline]
    pub const fn as_delay_duration(&self) -> Option<Duration> {
        match *self {
            Self::DelaySeconds(secs) => Some(Duration::from_secs(secs)),
            Self::HttpDate(_) => None,
        }
    }
}

/// Parses an RFC 9110 `Retry-After` header value supporting non-negative delta-seconds and strict
/// IMF-fixdate (`Sun, 06 Nov 1994 08:49:37 GMT`).
pub fn parse_retry_after(input: &[u8]) -> Result<RetryAfter, RetryAfterError> {
    let trimmed = trim_ows(input);
    if trimmed.is_empty() {
        return Err(RetryAfterError::Empty);
    }

    if trimmed.iter().all(|b| b.is_ascii_digit()) {
        let mut secs = 0u64;
        for &b in trimmed {
            let d = u64::from(b - b'0');
            secs = secs
                .checked_mul(10)
                .and_then(|v| v.checked_add(d))
                .ok_or(RetryAfterError::Overflow)?;
        }
        return Ok(RetryAfter::DelaySeconds(secs));
    }

    parse_imf_fixdate(trimmed).map(RetryAfter::HttpDate)
}

/// Parses strict 29-byte RFC 9110 section 5.6.7 IMF-fixdate into Unix epoch seconds.
fn parse_imf_fixdate(bytes: &[u8]) -> Result<u64, RetryAfterError> {
    // Format: `Sun, 06 Nov 1994 08:49:37 GMT` (29 bytes)
    // Indices: 0..3 day, 3=',', 4=' ', 5..7 DD, 7=' ', 8..11 Mon, 11=' ',
    //          12..16 YYYY, 16=' ', 17..19 HH, 19=':', 20..22 MM, 22=':',
    //          23..25 SS, 25..29 " GMT"
    if bytes.len() != 29
        || bytes[3] != b','
        || bytes[4] != b' '
        || bytes[7] != b' '
        || bytes[11] != b' '
        || bytes[16] != b' '
        || bytes[19] != b':'
        || bytes[22] != b':'
        || &bytes[25..29] != b" GMT"
    {
        return Err(RetryAfterError::Malformed);
    }

    let expected_wday: u64 = match &bytes[0..3] {
        b"Sun" => 0,
        b"Mon" => 1,
        b"Tue" => 2,
        b"Wed" => 3,
        b"Thu" => 4,
        b"Fri" => 5,
        b"Sat" => 6,
        _ => return Err(RetryAfterError::Malformed),
    };

    let day = parse_two_digits(&bytes[5..7])?;
    let month: u32 = match &bytes[8..11] {
        b"Jan" => 1,
        b"Feb" => 2,
        b"Mar" => 3,
        b"Apr" => 4,
        b"May" => 5,
        b"Jun" => 6,
        b"Jul" => 7,
        b"Aug" => 8,
        b"Sep" => 9,
        b"Oct" => 10,
        b"Nov" => 11,
        b"Dec" => 12,
        _ => return Err(RetryAfterError::Malformed),
    };
    let year = parse_four_digits(&bytes[12..16])?;
    let hour = parse_two_digits(&bytes[17..19])?;
    let minute = parse_two_digits(&bytes[20..22])?;
    let second = parse_two_digits(&bytes[23..25])?;

    if year < 1970 {
        return Err(RetryAfterError::PreEpochDate);
    }
    let max_day = days_in_month(year, month);
    if day < 1 || day > max_day || hour > 23 || minute > 59 || second > 59 {
        return Err(RetryAfterError::InvalidDate);
    }

    let days = days_from_civil(i64::from(year), month, day);
    debug_assert!(days >= 0);
    let days_u64 = days as u64;
    // 1970-01-01 was a Thursday (4).
    let actual_wday = (days_u64 + 4) % 7;
    if actual_wday != expected_wday {
        return Err(RetryAfterError::WeekdayMismatch);
    }

    Ok(days_u64 * 86_400 + u64::from(hour) * 3_600 + u64::from(minute) * 60 + u64::from(second))
}

fn parse_two_digits(b: &[u8]) -> Result<u32, RetryAfterError> {
    if !b[0].is_ascii_digit() || !b[1].is_ascii_digit() {
        return Err(RetryAfterError::Malformed);
    }
    Ok(u32::from(b[0] - b'0') * 10 + u32::from(b[1] - b'0'))
}

fn parse_four_digits(b: &[u8]) -> Result<u32, RetryAfterError> {
    if !b.iter().all(|c| c.is_ascii_digit()) {
        return Err(RetryAfterError::Malformed);
    }
    Ok(u32::from(b[0] - b'0') * 1_000
        + u32::from(b[1] - b'0') * 100
        + u32::from(b[2] - b'0') * 10
        + u32::from(b[3] - b'0'))
}

const fn is_leap_year(year: u32) -> bool {
    year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400))
}

const fn days_in_month(year: u32, month: u32) -> u32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap_year(year) {
                29
            } else {
                28
            }
        }
        _ => 0,
    }
}

/// Converts a proleptic Gregorian `(year, month, day)` date into days since `1970-01-01`.
const fn days_from_civil(year: i64, month: u32, day: u32) -> i64 {
    let y = if month <= 2 { year - 1 } else { year };
    let era = y.div_euclid(400);
    let yoe = (y - era * 400) as u64;
    let m = month as u64;
    let d = day as u64;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe as i64 - 719_468
}

#[cfg(test)]
mod unit_tests {
    use std::num::NonZeroU64;
    use std::time::Duration;

    use crate::piece::Piece;

    use super::{
        Authority, AuthorityError, ByteRange, ContentRange, HeaderError, HeaderList, HeaderName,
        HeaderValue, KnownHeader, Method, RangeError, RequestHead, RetryAfter, RetryAfterError,
        Scheme, Version, is_tchar, parse_content_range, parse_range_header, parse_retry_after,
    };

    #[test]
    fn version_and_scheme_discriminants_round_trip() {
        for v in [
            Version::Http10,
            Version::Http11,
            Version::Http2,
            Version::Http3,
        ] {
            assert_eq!(Version::from_u8(v as u8), Some(v));
        }
        assert_eq!(Version::from_u8(4), None);
        assert_eq!(Version::Http2.as_str(), "HTTP/2");
        assert_eq!(Version::Http3.as_str(), "HTTP/3");

        for s in [Scheme::Http, Scheme::Https] {
            assert_eq!(Scheme::from_u8(s as u8), Some(s));
            assert_eq!(
                Scheme::from_bytes_ignore_ascii_case(s.as_str().to_ascii_uppercase().as_bytes()),
                Some(s)
            );
        }
        assert_eq!(Scheme::from_u8(2), None);
        assert_eq!(Scheme::Http.default_port(), 80);
        assert_eq!(Scheme::Https.default_port(), 443);
    }

    #[test]
    fn known_header_table_is_complete_consistent_and_case_insensitive() {
        for raw in 0..KnownHeader::COUNT as u8 {
            let header = KnownHeader::from_u8(raw).expect("valid discriminant");
            assert_eq!(header as u8, raw);
            let wire = header.as_str();
            assert!(!wire.is_empty());
            assert!(
                wire.bytes().all(|b| is_tchar(b) && !b.is_ascii_uppercase()),
                "known header {wire} must be lowercase ASCII tchar"
            );
            assert_eq!(
                KnownHeader::from_lowercase_bytes(wire.as_bytes()),
                Some(header)
            );
            assert_eq!(
                KnownHeader::from_bytes_ignore_ascii_case(wire.to_ascii_uppercase().as_bytes()),
                Some(header)
            );
        }
        assert_eq!(KnownHeader::from_u8(KnownHeader::COUNT as u8), None);
        assert_eq!(
            KnownHeader::from_bytes_ignore_ascii_case(b"x-unknown-header"),
            None
        );
        assert!(KnownHeader::Authorization.is_sensitive_by_default());
        assert!(KnownHeader::Cookie.is_sensitive_by_default());
        assert!(!KnownHeader::Host.is_sensitive_by_default());
    }

    #[test]
    fn header_name_value_and_list_enforce_rfc9110_and_preserve_capacity() {
        assert_eq!(
            HeaderName::from_bytes(b"Content-Type").expect("known"),
            HeaderName::Known(KnownHeader::ContentType)
        );
        let custom = HeaderName::from_bytes(b"X-Custom-Token").expect("custom");
        assert_eq!(custom.as_str(), "x-custom-token");

        // Zero-copy lowercase piece reuse.
        let piece = Piece::from_static(b"x-zero-copy");
        let addr = piece.as_slice().as_ptr().addr();
        let name = HeaderName::from_piece(piece).expect("valid");
        match &name {
            HeaderName::Custom(stored) => assert_eq!(stored.as_bytes().as_ptr().addr(), addr),
            HeaderName::Known(_) => panic!("expected custom header"),
        }

        // Known names always promote to HeaderName::Known regardless of case or constructor,
        // and invalid / non-UTF-8 / pseudo-header bytes are refused.
        assert_eq!(
            HeaderName::from_piece(Piece::from_static(b"content-length")).expect("known"),
            HeaderName::Known(KnownHeader::ContentLength)
        );
        assert_eq!(
            HeaderName::from_static("TRANSFER-ENCODING").expect("known"),
            HeaderName::Known(KnownHeader::TransferEncoding)
        );
        assert_eq!(
            HeaderName::from_bytes(b":path"),
            Err(HeaderError::InvalidName)
        );
        assert_eq!(
            HeaderName::from_bytes(&[0xff, 0xfe]),
            Err(HeaderError::InvalidName)
        );

        // Invalid names.
        assert_eq!(HeaderName::from_bytes(b""), Err(HeaderError::InvalidName));
        assert_eq!(
            HeaderName::from_bytes(b"Bad Name"),
            Err(HeaderError::InvalidName)
        );
        assert_eq!(
            HeaderName::from_bytes(b"Bad:Name"),
            Err(HeaderError::InvalidName)
        );
        assert_eq!(
            HeaderName::from_bytes(b"Bad\r\nName"),
            Err(HeaderError::InvalidName)
        );

        // Values: HTAB and 0x20..=0x7E allowed; CTL and >=0x7F rejected.
        let val = HeaderValue::from_static("a\tb ~")
            .expect("valid")
            .with_sensitive(true);
        assert!(val.is_sensitive());
        assert_eq!(val.as_str(), "a\tb ~");
        assert_eq!(
            HeaderValue::from_bytes(b"bad\r\nvalue"),
            Err(HeaderError::InvalidValue)
        );
        assert_eq!(
            HeaderValue::from_bytes(&[0x7f]),
            Err(HeaderError::InvalidValue)
        );
        assert_eq!(
            HeaderValue::from_bytes(&[0x80]),
            Err(HeaderError::InvalidValue)
        );
        assert_eq!(
            HeaderValue::from_bytes(&[0x00]),
            Err(HeaderError::InvalidValue)
        );

        // HeaderList operations + capacity-preserving clear().
        let mut list = HeaderList::with_capacity(8);
        list.push(
            KnownHeader::Host,
            HeaderValue::from_static("example.com").unwrap(),
        );
        list.push(
            KnownHeader::Accept,
            HeaderValue::from_static("text/plain").unwrap(),
        );
        list.push(
            KnownHeader::Accept,
            HeaderValue::from_static("application/json").unwrap(),
        );
        list.push(custom.clone(), HeaderValue::from_static("42").unwrap());

        assert_eq!(list.len(), 4);
        assert!(list.contains_known(KnownHeader::Host));
        assert_eq!(
            list.get_str("HOST").map(HeaderValue::as_str),
            Some("example.com")
        );
        let accepts: Vec<&str> = list
            .get_all_known(KnownHeader::Accept)
            .map(HeaderValue::as_str)
            .collect();
        assert_eq!(accepts, vec!["text/plain", "application/json"]);

        list.remove_all_known(KnownHeader::Accept);
        assert_eq!(list.len(), 2);
        assert!(!list.contains_known(KnownHeader::Accept));

        let cap = list.capacity();
        assert!(cap >= 8);
        list.clear();
        assert!(list.is_empty());
        assert_eq!(list.capacity(), cap);
    }

    #[test]
    fn authority_parses_reg_name_ipv4_ipv6_and_rejects_bad_inputs() {
        let a = Authority::parse_static("example.com:8443").expect("valid");
        assert_eq!(a.host(), "example.com");
        assert_eq!(a.port(), Some(8443));
        assert_eq!(a.effective_port(Scheme::Https), 8443);

        let b = Authority::parse_static("127.0.0.1").expect("valid");
        assert_eq!(b.host(), "127.0.0.1");
        assert_eq!(b.port(), None);
        assert_eq!(b.effective_port(Scheme::Http), 80);

        let c = Authority::parse_static("[::1]:443").expect("valid");
        assert_eq!(c.host(), "[::1]");
        assert_eq!(c.host_unbracketed(), "::1");
        assert_eq!(c.port(), Some(443));

        assert_eq!(Authority::parse_static(""), Err(AuthorityError::Empty));
        assert_eq!(
            Authority::parse_static("example.com:"),
            Err(AuthorityError::InvalidPort)
        );
        assert_eq!(
            Authority::parse_static("example.com:65536"),
            Err(AuthorityError::InvalidPort)
        );
        assert_eq!(
            Authority::parse_static("bad%20host"),
            Err(AuthorityError::InvalidHost)
        );
        assert_eq!(
            Authority::parse_static("[not-ipv6]:80"),
            Err(AuthorityError::InvalidHost)
        );
    }

    #[test]
    fn range_and_content_range_parsers_enforce_rfc9110() {
        let parsed = parse_range_header(b"bytes=0-499, 500-, -100").expect("valid");
        assert_eq!(
            parsed,
            vec![
                ByteRange::FromTo { start: 0, end: 499 },
                ByteRange::From { start: 500 },
                ByteRange::Suffix {
                    len: NonZeroU64::new(100).unwrap()
                },
            ]
        );
        assert_eq!(parsed[0].to_string(), "bytes=0-499");
        assert_eq!(parsed[1].to_string(), "bytes=500-");
        assert_eq!(parsed[2].to_string(), "bytes=-100");

        let req = RequestHead::new(Method::Get, Piece::from_static(b"/obj")).with_range(parsed[0]);
        assert_eq!(
            req.headers
                .get_known(KnownHeader::Range)
                .map(HeaderValue::as_str),
            Some("bytes=0-499")
        );

        assert_eq!(
            parse_range_header(b"items=0-5"),
            Err(RangeError::UnsupportedUnit)
        );
        assert_eq!(parse_range_header(b"bytes="), Err(RangeError::Malformed));
        assert_eq!(parse_range_header(b"bytes=-"), Err(RangeError::Malformed));
        assert_eq!(
            parse_range_header(b"bytes=0-1,"),
            Err(RangeError::Malformed)
        );
        assert_eq!(
            parse_range_header(b"bytes=10-5"),
            Err(RangeError::InvertedRange)
        );
        assert_eq!(
            parse_range_header(b"bytes=-0"),
            Err(RangeError::ZeroSuffixLength)
        );
        assert_eq!(
            parse_range_header(b"bytes=0-99999999999999999999999"),
            Err(RangeError::Overflow)
        );

        let cr = parse_content_range(b"bytes 0-499/1234").expect("valid");
        assert_eq!(
            cr,
            ContentRange::Satisfied {
                start: 0,
                end: 499,
                complete_length: Some(1234),
            }
        );
        assert_eq!(cr.to_string(), "bytes 0-499/1234");
        assert_eq!(cr.to_header_value().as_str(), "bytes 0-499/1234");

        let unknown = parse_content_range(b"bytes 0-499/*").expect("valid");
        assert_eq!(
            unknown,
            ContentRange::Satisfied {
                start: 0,
                end: 499,
                complete_length: None,
            }
        );
        assert_eq!(unknown.to_string(), "bytes 0-499/*");

        let unsat = parse_content_range(b"bytes */1234").expect("valid");
        assert_eq!(
            unsat,
            ContentRange::Unsatisfied {
                complete_length: 1234
            }
        );
        assert_eq!(unsat.to_string(), "bytes */1234");

        assert_eq!(
            parse_content_range(b"bytes */*"),
            Err(RangeError::Malformed)
        );
        assert_eq!(
            parse_content_range(b"bytes 10-5/20"),
            Err(RangeError::InvertedRange)
        );
        assert_eq!(
            parse_content_range(b"bytes 0-20/20"),
            Err(RangeError::RangeExceedsCompleteLength)
        );
        assert_eq!(
            parse_content_range(b"items 0-5/10"),
            Err(RangeError::UnsupportedUnit)
        );
    }

    #[test]
    fn retry_after_parses_delta_seconds_and_imf_fixdate_with_leap_years() {
        let delta = parse_retry_after(b" 120 \t").expect("valid delta");
        assert_eq!(delta, RetryAfter::DelaySeconds(120));
        assert_eq!(delta.as_delay_duration(), Some(Duration::from_secs(120)));

        let zero = parse_retry_after(b"0").expect("zero delta");
        assert_eq!(zero, RetryAfter::DelaySeconds(0));

        // Unix epoch start.
        assert_eq!(
            parse_retry_after(b"Thu, 01 Jan 1970 00:00:00 GMT"),
            Ok(RetryAfter::HttpDate(0))
        );
        // RFC 9110 example date: Sun, 06 Nov 1994 08:49:37 GMT == 784111777.
        assert_eq!(
            parse_retry_after(b"Sun, 06 Nov 1994 08:49:37 GMT"),
            Ok(RetryAfter::HttpDate(784_111_777))
        );
        // Leap day in leap year 2000 (divisible by 400) and 2024.
        assert!(parse_retry_after(b"Tue, 29 Feb 2000 00:00:00 GMT").is_ok());
        assert!(parse_retry_after(b"Thu, 29 Feb 2024 12:30:45 GMT").is_ok());

        // Reject non-leap Feb 29 (2023 and 2100).
        assert_eq!(
            parse_retry_after(b"Wed, 29 Feb 2023 00:00:00 GMT"),
            Err(RetryAfterError::InvalidDate)
        );
        assert_eq!(
            parse_retry_after(b"Mon, 29 Feb 2100 00:00:00 GMT"),
            Err(RetryAfterError::InvalidDate)
        );
        // Reject mismatched weekday.
        assert_eq!(
            parse_retry_after(b"Mon, 06 Nov 1994 08:49:37 GMT"),
            Err(RetryAfterError::WeekdayMismatch)
        );
        // Reject pre-epoch date, invalid time, non-GMT, negative delta, empty, overflow.
        assert_eq!(
            parse_retry_after(b"Wed, 31 Dec 1969 23:59:59 GMT"),
            Err(RetryAfterError::PreEpochDate)
        );
        assert_eq!(
            parse_retry_after(b"Sun, 06 Nov 1994 24:00:00 GMT"),
            Err(RetryAfterError::InvalidDate)
        );
        assert_eq!(
            parse_retry_after(b"Sun, 06 Nov 1994 08:49:37 UTC"),
            Err(RetryAfterError::Malformed)
        );
        assert_eq!(parse_retry_after(b"-5"), Err(RetryAfterError::Malformed));
        assert_eq!(parse_retry_after(b"   "), Err(RetryAfterError::Empty));
        assert_eq!(
            parse_retry_after(b"99999999999999999999999999"),
            Err(RetryAfterError::Overflow)
        );
    }
}
