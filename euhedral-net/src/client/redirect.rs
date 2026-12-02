//! RFC 3986 section 5.2 URI resolution, RFC 9110 section 15.4 redirect transitions, and
//! structural cross-origin credential stripping ([`RedirectSanitizer`]).
//!
//! [`RedirectSanitizer::next_request`] is the sole constructor of redirected [`RequestHead`]s:
//! - Refuses `https` -> `http` scheme downgrades unless `allow_https_to_http` is explicitly enabled.
//! - Dispatches all three [`CredentialStripRule`] modes (`CrossOriginOrSchemeDowngrade`,
//!   `AlwaysStrip`, `SameHostPreservePortChange`).
//! - Unconditionally strips `Authorization`, `Cookie`, `Proxy-Authorization`, every header marked
//!   `sensitive: true`, and every caller-listed header in `extra_sensitive_headers` whenever the
//!   configured rule triggers.
//! - Rewrites `Host` and `RequestHead::authority` to the resolved destination origin.
//! - Enforces RFC 9110 method/body transitions (`303 HEAD` preservation vs other -> `GET`,
//!   `301`/`302` `POST` -> `GET`, `307`/`308` method/body preservation with non-replayable refusal).

use std::error::Error;
use std::fmt;

use crate::message::{
    Authority, AuthorityError, HeaderList, HeaderName, HeaderValue, KnownHeader, Method,
    RequestHead, Scheme,
};
use crate::piece::Piece;

/// Rule governing when credentials and sensitive headers are stripped across an HTTP redirect.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CredentialStripRule {
    /// Strip credentials whenever `(scheme, host_ascii_lowercase, effective_port)` differs OR on
    /// any `https` -> `http` scheme downgrade (default).
    #[default]
    CrossOriginOrSchemeDowngrade = 0,
    /// Strip credentials on every redirect, even same-origin.
    AlwaysStrip = 1,
    /// Strip credentials on any `https` -> `http` downgrade or whenever exact ASCII-lowercase host
    /// equality fails (no trailing-dot normalization, zero Public Suffix List dependency),
    /// preserving credentials across port changes on the exact same host.
    SameHostPreservePortChange = 2,
}

impl CredentialStripRule {
    /// Total number of [`CredentialStripRule`] variants.
    pub const COUNT: usize = 3;

    /// Decodes a [`CredentialStripRule`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::CrossOriginOrSchemeDowngrade),
            1 => Some(Self::AlwaysStrip),
            2 => Some(Self::SameHostPreservePortChange),
            _ => None,
        }
    }
}

/// Configuration for automatic HTTP redirect following and credential sanitization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RedirectConfig {
    /// Maximum redirect hops (`0` disables automatic redirect following and delivers 3xx as-is).
    pub max_redirects: usize,
    /// Default `false`: refuses TLS-to-cleartext (`https` -> `http`) downgrade redirects with
    /// [`RedirectError::HttpsToHttpRefused`].
    pub allow_https_to_http: bool,
    /// Rule determining when sensitive headers are stripped on a redirect.
    pub credential_rule: CredentialStripRule,
    /// Additional caller header names stripped alongside `Authorization`, `Cookie`,
    /// `Proxy-Authorization`, and `sensitive: true` headers.
    pub extra_sensitive_headers: Vec<HeaderName>,
}

impl Default for RedirectConfig {
    fn default() -> Self {
        Self {
            max_redirects: 10,
            allow_https_to_http: false,
            credential_rule: CredentialStripRule::CrossOriginOrSchemeDowngrade,
            extra_sensitive_headers: Vec::new(),
        }
    }
}

/// Validation failure returned by [`RedirectConfig::validate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RedirectConfigError {
    /// `Host` cannot be listed in `extra_sensitive_headers` because every redirected request must
    /// carry the destination origin's `Host` header.
    ForbiddenExtraSensitiveHeader(KnownHeader),
}

impl fmt::Display for RedirectConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ForbiddenExtraSensitiveHeader(h) => write!(
                f,
                "RedirectConfig.extra_sensitive_headers cannot include required header `{}`",
                h.as_str()
            ),
        }
    }
}

impl Error for RedirectConfigError {}

impl RedirectConfig {
    /// Validates the redirect configuration.
    pub fn validate(&self) -> Result<(), RedirectConfigError> {
        for name in &self.extra_sensitive_headers {
            if *name == HeaderName::Known(KnownHeader::Host) {
                return Err(RedirectConfigError::ForbiddenExtraSensitiveHeader(
                    KnownHeader::Host,
                ));
            }
        }
        Ok(())
    }
}

/// A resolved HTTP or HTTPS redirect target URI with its fragment stripped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedUri {
    pub scheme: Scheme,
    pub authority: Authority,
    /// Origin-form request target (`/path` or `/path?query`), normalized via RFC 3986 section 5.2.4.
    pub target: Piece,
}

/// Why a redirect `Location` could not be resolved or followed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RedirectError {
    /// `Location` header value was empty.
    EmptyLocation,
    /// `Location` contained control characters, spaces, non-ASCII bytes, or invalid syntax.
    InvalidLocation,
    /// `Location` specified a scheme other than `http` or `https`.
    UnsupportedScheme,
    /// `Location` contained an invalid or empty authority (including disallowed userinfo).
    InvalidAuthority(AuthorityError),
    /// Previous request head had no scheme to resolve against.
    MissingBaseScheme,
    /// Previous request head had neither `authority` nor a valid `Host` header to resolve against.
    MissingBaseAuthority,
    /// Redirect attempted an `https` -> `http` scheme downgrade while `allow_https_to_http` is
    /// `false`.
    HttpsToHttpRefused,
    /// Redirect hop count reached `config.max_redirects`.
    TooManyRedirects { max_redirects: usize },
    /// Redirect preserved the request body (`307`/`308` or preserved method on `301`/`302`), but
    /// the original request body is not replayable.
    RequiresReplay { status: u16, location: Piece },
}

impl fmt::Display for RedirectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyLocation => f.write_str("redirect Location header is empty"),
            Self::InvalidLocation => f.write_str("redirect Location URI is malformed"),
            Self::UnsupportedScheme => f.write_str("redirect Location scheme is not http or https"),
            Self::InvalidAuthority(err) => write!(f, "redirect Location authority invalid: {err}"),
            Self::MissingBaseScheme => f.write_str("base request has no scheme for redirect"),
            Self::MissingBaseAuthority => {
                f.write_str("base request has no authority or valid Host header for redirect")
            }
            Self::HttpsToHttpRefused => {
                f.write_str("https to http redirect downgrade refused by policy")
            }
            Self::TooManyRedirects { max_redirects } => {
                write!(f, "redirect limit exceeded (max_redirects={max_redirects})")
            }
            Self::RequiresReplay { status, .. } => write!(
                f,
                "redirect status {status} requires replaying a non-replayable request body"
            ),
        }
    }
}

impl Error for RedirectError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidAuthority(err) => Some(err),
            _ => None,
        }
    }
}

/// Outcome of [`RedirectSanitizer::next_request`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RedirectOutcome {
    /// Response is not an eligible automatic redirect (non-redirect status, missing `Location`, or
    /// `config.max_redirects == 0`): deliver the response as-is.
    NotRedirect,
    /// Follow the redirect using the sanitized `request`.
    Follow {
        request: RequestHead,
        /// `true` when the original request body (if any) must be replayed on the next attempt;
        /// `false` when the redirect dropped the body and representation headers.
        keep_body: bool,
        /// `true` when sensitive/credential headers were stripped for this hop.
        credentials_stripped: bool,
    },
}

/// Resolves an HTTP `Location` header value against `(base_scheme, base_authority, base_target)`
/// according to RFC 3986 section 5.2, stripping any `#fragment` and rejecting non-`http`/`https`
/// schemes, control characters, spaces, non-ASCII bytes, and invalid authorities.
pub fn resolve_location(
    base_scheme: Scheme,
    base_authority: &Authority,
    base_target: &[u8],
    location: &[u8],
) -> Result<ResolvedUri, RedirectError> {
    if location.is_empty() {
        return Err(RedirectError::EmptyLocation);
    }
    if !location.iter().all(|&b| (0x21..=0x7e).contains(&b)) {
        return Err(RedirectError::InvalidLocation);
    }

    // Strip #fragment (never transmitted in HTTP request targets).
    let no_frag = match location.iter().position(|&b| b == b'#') {
        Some(pos) => &location[..pos],
        None => location,
    };

    // Detect explicit scheme per RFC 3986 section 3.1: ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"
    if let Some(colon_pos) = find_scheme_colon(no_frag) {
        let scheme = Scheme::from_bytes_ignore_ascii_case(&no_frag[..colon_pos])
            .ok_or(RedirectError::UnsupportedScheme)?;
        let rest = &no_frag[colon_pos + 1..];
        let Some(after_slashes) = rest.strip_prefix(b"//") else {
            return Err(RedirectError::InvalidLocation);
        };
        let (authority, target) = parse_authority_and_target(after_slashes)?;
        return Ok(ResolvedUri {
            scheme,
            authority,
            target,
        });
    }

    // Scheme-relative (network-path) reference: "//authority/path?query"
    if let Some(after_slashes) = no_frag.strip_prefix(b"//") {
        let (authority, target) = parse_authority_and_target(after_slashes)?;
        return Ok(ResolvedUri {
            scheme: base_scheme,
            authority,
            target,
        });
    }

    // Relative reference against base_scheme + base_authority.
    let base_no_frag = match base_target.iter().position(|&b| b == b'#') {
        Some(pos) => &base_target[..pos],
        None => base_target,
    };
    let (base_path, base_query) = split_path_and_query(base_no_frag);
    let (rel_path, rel_query) = split_path_and_query(no_frag);

    let (normalized_path, query) = if rel_path.is_empty() {
        let path = if base_path.is_empty() {
            b"/".to_vec()
        } else {
            remove_dot_segments(base_path)
        };
        (path, rel_query.or(base_query))
    } else if rel_path.starts_with(b"/") {
        (remove_dot_segments(rel_path), rel_query)
    } else {
        let merged = merge_paths(base_path, rel_path);
        (remove_dot_segments(&merged), rel_query)
    };

    let target = assemble_target(&normalized_path, query);
    Ok(ResolvedUri {
        scheme: base_scheme,
        authority: base_authority.clone(),
        target,
    })
}

fn find_scheme_colon(bytes: &[u8]) -> Option<usize> {
    let first = *bytes.first()?;
    if !first.is_ascii_alphabetic() {
        return None;
    }
    for (idx, &b) in bytes.iter().enumerate().skip(1) {
        if b == b':' {
            return Some(idx);
        }
        if !(b.is_ascii_alphanumeric() || b == b'+' || b == b'-' || b == b'.') {
            return None;
        }
    }
    None
}

fn parse_authority_and_target(after_slashes: &[u8]) -> Result<(Authority, Piece), RedirectError> {
    let split_pos = after_slashes
        .iter()
        .position(|&b| b == b'/' || b == b'?')
        .unwrap_or(after_slashes.len());
    let auth_bytes = &after_slashes[..split_pos];
    let rest = &after_slashes[split_pos..];

    let authority = Authority::parse_bytes(auth_bytes).map_err(RedirectError::InvalidAuthority)?;
    let (raw_path, query) = split_path_and_query(rest);
    let normalized_path = if raw_path.is_empty() {
        b"/".to_vec()
    } else {
        remove_dot_segments(raw_path)
    };
    let target = assemble_target(&normalized_path, query);
    Ok((authority, target))
}

fn split_path_and_query(bytes: &[u8]) -> (&[u8], Option<&[u8]>) {
    match bytes.iter().position(|&b| b == b'?') {
        Some(pos) => (&bytes[..pos], Some(&bytes[pos + 1..])),
        None => (bytes, None),
    }
}

/// RFC 3986 section 5.2.3 path merge when a base authority is present.
fn merge_paths(base_path: &[u8], rel_path: &[u8]) -> Vec<u8> {
    if base_path.is_empty() || !base_path.starts_with(b"/") {
        let mut out = Vec::with_capacity(1 + rel_path.len());
        out.push(b'/');
        out.extend_from_slice(rel_path);
        return out;
    }
    let dir_end = match base_path.iter().rposition(|&b| b == b'/') {
        Some(pos) => pos + 1,
        None => 0,
    };
    let mut out = Vec::with_capacity(dir_end + rel_path.len());
    out.extend_from_slice(&base_path[..dir_end]);
    out.extend_from_slice(rel_path);
    out
}

/// RFC 3986 section 5.2.4 dot-segment removal algorithm.
fn remove_dot_segments(path: &[u8]) -> Vec<u8> {
    let mut input = path.to_vec();
    let mut output: Vec<u8> = Vec::with_capacity(path.len().max(1));

    while !input.is_empty() {
        // Rule A / B: prefix "../" -> drop 3; prefix "./" or "/./" -> drop 2; exact "/." -> "/".
        if input.starts_with(b"../") {
            input.drain(..3);
        } else if input.starts_with(b"./") || input.starts_with(b"/./") {
            input.drain(..2);
        } else if input == b"/." {
            input.truncate(1);
        }
        // Rule C: prefix "/../" or exact "/.." -> replace with "/" and pop last output segment.
        else if input.starts_with(b"/../") {
            input.drain(..3);
            pop_last_segment(&mut output);
        } else if input == b"/.." {
            input.truncate(1);
            pop_last_segment(&mut output);
        }
        // Rule D: exact "." or ".." -> clear input.
        else if input == b"." || input == b".." {
            input.clear();
        }
        // Rule E: move first path segment (including leading '/' if present) to output.
        else {
            let start = usize::from(input[0] == b'/');
            let seg_end = input[start..]
                .iter()
                .position(|&b| b == b'/')
                .map_or(input.len(), |p| start + p);
            output.extend_from_slice(&input[..seg_end]);
            input.drain(..seg_end);
        }
    }

    output
}

fn pop_last_segment(output: &mut Vec<u8>) {
    if let Some(pos) = output.iter().rposition(|&b| b == b'/') {
        output.truncate(pos);
    } else {
        output.clear();
    }
}

fn assemble_target(path: &[u8], query: Option<&[u8]>) -> Piece {
    let needs_leading_slash = !path.starts_with(b"/");
    let query_len = query.map_or(0, |q| 1 + q.len());
    let mut out = Vec::with_capacity(usize::from(needs_leading_slash) + path.len() + query_len);
    if needs_leading_slash {
        out.push(b'/');
    }
    out.extend_from_slice(path);
    if let Some(q) = query {
        out.push(b'?');
        out.extend_from_slice(q);
    }
    Piece::from(out)
}

/// Structural redirect request builder and credential sanitizer.
///
/// Centralizes all redirect hop checks, method/body transitions, `Host`/authority rewrites, and
/// credential stripping rules so redirected [`RequestHead`]s cannot bypass sanitization.
#[derive(Clone, Copy, Debug, Default)]
pub struct RedirectSanitizer;

impl RedirectSanitizer {
    /// Evaluates a response `(status, location_header)` against `config` and `prev_head`, returning
    /// either [`RedirectOutcome::NotRedirect`], a sanitized [`RedirectOutcome::Follow`], or a
    /// [`RedirectError`] refusal.
    pub fn next_request(
        config: &RedirectConfig,
        prev_head: &RequestHead,
        prev_body_replayable: bool,
        status: u16,
        location_header: Option<&[u8]>,
        hops_so_far: usize,
    ) -> Result<RedirectOutcome, RedirectError> {
        if config.max_redirects == 0 || !is_redirect_status(status) {
            return Ok(RedirectOutcome::NotRedirect);
        }
        let Some(location_bytes) = location_header else {
            return Ok(RedirectOutcome::NotRedirect);
        };
        if hops_so_far >= config.max_redirects {
            return Err(RedirectError::TooManyRedirects {
                max_redirects: config.max_redirects,
            });
        }

        let prev_scheme = prev_head.scheme.ok_or(RedirectError::MissingBaseScheme)?;
        let prev_authority = extract_base_authority(prev_head)?;
        let resolved = resolve_location(
            prev_scheme,
            &prev_authority,
            prev_head.target.as_slice(),
            location_bytes,
        )?;

        let is_https_to_http = prev_scheme == Scheme::Https && resolved.scheme == Scheme::Http;
        if is_https_to_http && !config.allow_https_to_http {
            return Err(RedirectError::HttpsToHttpRefused);
        }

        // RFC 9110 section 15.4 method and body transition.
        let (next_method, drop_body) = match status {
            303 => {
                if prev_head.method == Method::Head {
                    (Method::Head, true)
                } else {
                    (Method::Get, true)
                }
            }
            301 | 302 => {
                if prev_head.method == Method::Post {
                    (Method::Get, true)
                } else {
                    (prev_head.method.clone(), false)
                }
            }
            307 | 308 => (prev_head.method.clone(), false),
            _ => unreachable!("checked by is_redirect_status"),
        };

        if !drop_body && !prev_body_replayable {
            return Err(RedirectError::RequiresReplay {
                status,
                location: Piece::from(location_bytes.to_vec()),
            });
        }

        // Dispatch all three CredentialStripRule modes.
        let prev_port = prev_authority.effective_port(prev_scheme);
        let next_port = resolved.authority.effective_port(resolved.scheme);
        let same_host = prev_authority
            .host()
            .eq_ignore_ascii_case(resolved.authority.host());
        let same_origin = prev_scheme == resolved.scheme && same_host && prev_port == next_port;

        let must_strip = match config.credential_rule {
            CredentialStripRule::AlwaysStrip => true,
            CredentialStripRule::CrossOriginOrSchemeDowngrade => !same_origin || is_https_to_http,
            CredentialStripRule::SameHostPreservePortChange => is_https_to_http || !same_host,
        };

        let mut next_headers = HeaderList::with_capacity(prev_head.headers.len() + 1);
        let host_value = HeaderValue::from_bytes(resolved.authority.as_str().as_bytes())
            .expect("validated Authority is always a valid HeaderValue");
        next_headers.push(KnownHeader::Host, host_value);

        for field in prev_head.headers.iter() {
            if field.name == HeaderName::Known(KnownHeader::Host) {
                continue;
            }
            if drop_body && is_representation_header(&field.name) {
                continue;
            }
            if must_strip && is_sensitive_redirect_header(field, &config.extra_sensitive_headers) {
                continue;
            }
            next_headers.push_field(field.clone());
        }

        let request = RequestHead {
            method: next_method,
            scheme: Some(resolved.scheme),
            authority: Some(resolved.authority),
            target: resolved.target,
            version: prev_head.version,
            headers: next_headers,
            early_data: false,
        };

        Ok(RedirectOutcome::Follow {
            request,
            keep_body: !drop_body,
            credentials_stripped: must_strip,
        })
    }
}

#[inline]
const fn is_redirect_status(status: u16) -> bool {
    matches!(status, 301 | 302 | 303 | 307 | 308)
}

fn extract_base_authority(head: &RequestHead) -> Result<Authority, RedirectError> {
    if let Some(auth) = &head.authority {
        return Ok(auth.clone());
    }
    let host = head
        .headers
        .get_known(KnownHeader::Host)
        .ok_or(RedirectError::MissingBaseAuthority)?;
    Authority::parse(host.as_piece().clone()).map_err(RedirectError::InvalidAuthority)
}

#[inline]
fn is_representation_header(name: &HeaderName) -> bool {
    matches!(
        name,
        HeaderName::Known(
            KnownHeader::ContentLength
                | KnownHeader::ContentType
                | KnownHeader::ContentEncoding
                | KnownHeader::ContentLanguage
                | KnownHeader::ContentLocation
                | KnownHeader::TransferEncoding
                | KnownHeader::Digest
        )
    )
}

#[inline]
fn is_sensitive_redirect_header(field: &crate::message::HeaderField, extra: &[HeaderName]) -> bool {
    if field.value.is_sensitive() {
        return true;
    }
    if matches!(
        field.name,
        HeaderName::Known(
            KnownHeader::Authorization | KnownHeader::Cookie | KnownHeader::ProxyAuthorization
        )
    ) {
        return true;
    }
    extra.iter().any(|name| name == &field.name)
}

#[cfg(test)]
mod tests {
    use crate::message::{
        Authority, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, Scheme,
    };
    use crate::piece::Piece;

    use super::{
        CredentialStripRule, RedirectConfig, RedirectConfigError, RedirectError, RedirectOutcome,
        RedirectSanitizer, resolve_location,
    };

    fn base_request(scheme: Scheme, authority: &'static str, target: &'static str) -> RequestHead {
        let mut head = RequestHead::new(Method::Get, Piece::from_static(target.as_bytes()))
            .with_scheme(scheme)
            .with_authority(Authority::parse_static(authority).expect("valid authority"));
        head.headers.push(
            KnownHeader::Host,
            HeaderValue::from_static(authority).unwrap(),
        );
        head.headers.push(
            KnownHeader::Authorization,
            HeaderValue::from_static("Bearer secret").unwrap(),
        );
        head.headers.push(
            KnownHeader::Cookie,
            HeaderValue::from_static("sid=abc").unwrap(),
        );
        head.headers.push(
            KnownHeader::ProxyAuthorization,
            HeaderValue::from_static("Basic p").unwrap(),
        );
        head.headers.push(
            HeaderName::from_static("x-custom-secret").unwrap(),
            HeaderValue::from_static("hidden")
                .unwrap()
                .with_sensitive(true),
        );
        head.headers.push(
            HeaderName::from_static("x-api-key").unwrap(),
            HeaderValue::from_static("k123").unwrap(),
        );
        head.headers.push(
            KnownHeader::Accept,
            HeaderValue::from_static("application/json").unwrap(),
        );
        head
    }

    #[test]
    fn credential_strip_rule_discriminants_round_trip() {
        for raw in 0..CredentialStripRule::COUNT as u8 {
            let v = CredentialStripRule::from_u8(raw).expect("valid discriminant");
            assert_eq!(v as u8, raw);
        }
        assert_eq!(
            CredentialStripRule::from_u8(CredentialStripRule::COUNT as u8),
            None
        );
    }

    #[test]
    fn redirect_config_validation_rejects_host_in_extra_sensitive() {
        assert!(RedirectConfig::default().validate().is_ok());
        let bad = RedirectConfig {
            extra_sensitive_headers: vec![HeaderName::Known(KnownHeader::Host)],
            ..RedirectConfig::default()
        };
        assert_eq!(
            bad.validate(),
            Err(RedirectConfigError::ForbiddenExtraSensitiveHeader(
                KnownHeader::Host
            ))
        );
    }

    #[test]
    fn rfc3986_resolve_location_covers_absolute_relative_dot_segments_and_rejects_bad() {
        let base_auth = Authority::parse_static("example.com").unwrap();
        let base_target = b"/b/c/d;p?q=1";

        let cases: &[(&[u8], Scheme, &str, &[u8])] = &[
            (
                b"https://other.example:8443/x?y=2#frag",
                Scheme::Https,
                "other.example:8443",
                b"/x?y=2",
            ),
            (
                b"HTTPS://UPPER.EXAMPLE",
                Scheme::Https,
                "UPPER.EXAMPLE",
                b"/",
            ),
            (
                b"//cdn.example/assets/a.js#top",
                Scheme::Http,
                "cdn.example",
                b"/assets/a.js",
            ),
            (b"//[::1]:8080/v1/../v2", Scheme::Http, "[::1]:8080", b"/v2"),
            (
                b"/abs/path?k=v#h",
                Scheme::Http,
                "example.com",
                b"/abs/path?k=v",
            ),
            (b"g", Scheme::Http, "example.com", b"/b/c/g"),
            (b"./g", Scheme::Http, "example.com", b"/b/c/g"),
            (b"g/", Scheme::Http, "example.com", b"/b/c/g/"),
            (b"?y=9", Scheme::Http, "example.com", b"/b/c/d;p?y=9"),
            (b"#section", Scheme::Http, "example.com", b"/b/c/d;p?q=1"),
            (b"g#s", Scheme::Http, "example.com", b"/b/c/g"),
            (b".", Scheme::Http, "example.com", b"/b/c/"),
            (b"..", Scheme::Http, "example.com", b"/b/"),
            (b"../g", Scheme::Http, "example.com", b"/b/g"),
            (b"../..", Scheme::Http, "example.com", b"/"),
            (b"../../../g", Scheme::Http, "example.com", b"/g"),
            (b"/a/b/c/./../../g", Scheme::Http, "example.com", b"/a/g"),
            (
                b"mid/content=5/../6",
                Scheme::Http,
                "example.com",
                b"/b/c/mid/6",
            ),
        ];

        for &(loc, exp_scheme, exp_auth, exp_target) in cases {
            let resolved = resolve_location(Scheme::Http, &base_auth, base_target, loc)
                .unwrap_or_else(|e| {
                    panic!("failed to resolve {:?}: {e}", std::str::from_utf8(loc))
                });
            assert_eq!(resolved.scheme, exp_scheme, "loc={loc:?}");
            assert_eq!(resolved.authority.as_str(), exp_auth, "loc={loc:?}");
            assert_eq!(resolved.target.as_slice(), exp_target, "loc={loc:?}");
        }

        // Rejected schemes, empty, CRLF, spaces, and userinfo.
        assert_eq!(
            resolve_location(Scheme::Http, &base_auth, base_target, b""),
            Err(RedirectError::EmptyLocation)
        );
        for bad in [
            &b"/ok\r\nEvil: 1"[..],
            &b"/has space"[..],
            &b"http:missing-slashes"[..],
        ] {
            assert_eq!(
                resolve_location(Scheme::Http, &base_auth, base_target, bad),
                Err(RedirectError::InvalidLocation)
            );
        }
        for bad_scheme in [
            &b"ftp://example.com/a"[..],
            &b"file:///etc/passwd"[..],
            &b"javascript:alert(1)"[..],
            &b"data:text/plain,hi"[..],
        ] {
            assert_eq!(
                resolve_location(Scheme::Http, &base_auth, base_target, bad_scheme),
                Err(RedirectError::UnsupportedScheme)
            );
        }
        assert!(matches!(
            resolve_location(
                Scheme::Https,
                &base_auth,
                base_target,
                b"https://user:pass@example.com/a"
            ),
            Err(RedirectError::InvalidAuthority(_))
        ));
    }

    #[test]
    fn credential_strip_rule_matrix_covers_all_three_modes() {
        let extra = vec![HeaderName::from_static("x-api-key").unwrap()];

        // Helper asserting whether all sensitive headers survived or were stripped.
        let check = |rule: CredentialStripRule,
                     allow_downgrade: bool,
                     from_scheme: Scheme,
                     from_auth: &'static str,
                     location: &[u8],
                     expect_stripped: bool| {
            let cfg = RedirectConfig {
                allow_https_to_http: allow_downgrade,
                credential_rule: rule,
                extra_sensitive_headers: extra.clone(),
                ..RedirectConfig::default()
            };
            let prev = base_request(from_scheme, from_auth, "/start");
            let outcome =
                RedirectSanitizer::next_request(&cfg, &prev, true, 302, Some(location), 0)
                    .expect("redirect must succeed");
            let RedirectOutcome::Follow {
                request,
                credentials_stripped,
                ..
            } = outcome
            else {
                panic!("expected Follow");
            };
            assert_eq!(credentials_stripped, expect_stripped);
            assert!(request.headers.contains_known(KnownHeader::Accept));
            assert_eq!(
                request.headers.contains_known(KnownHeader::Authorization),
                !expect_stripped
            );
            assert_eq!(
                request.headers.contains_known(KnownHeader::Cookie),
                !expect_stripped
            );
            assert_eq!(
                request
                    .headers
                    .contains_known(KnownHeader::ProxyAuthorization),
                !expect_stripped
            );
            assert_eq!(
                request
                    .headers
                    .contains(&HeaderName::from_static("x-custom-secret").unwrap()),
                !expect_stripped
            );
            assert_eq!(
                request
                    .headers
                    .contains(&HeaderName::from_static("x-api-key").unwrap()),
                !expect_stripped
            );
            request
        };

        // 1. Same-origin redirect (case-insensitive host + implicit vs explicit default port).
        let req = check(
            CredentialStripRule::CrossOriginOrSchemeDowngrade,
            false,
            Scheme::Https,
            "example.com",
            b"https://EXAMPLE.COM:443/next",
            false,
        );
        assert_eq!(
            req.headers
                .get_known(KnownHeader::Host)
                .map(HeaderValue::as_str),
            Some("EXAMPLE.COM:443")
        );
        // AlwaysStrip strips even on same-origin.
        check(
            CredentialStripRule::AlwaysStrip,
            false,
            Scheme::Https,
            "example.com",
            b"/same-origin",
            true,
        );
        // SameHostPreservePortChange keeps credentials on same-origin.
        check(
            CredentialStripRule::SameHostPreservePortChange,
            false,
            Scheme::Https,
            "example.com",
            b"/same-origin",
            false,
        );

        // 2. Same host, different port.
        check(
            CredentialStripRule::CrossOriginOrSchemeDowngrade,
            false,
            Scheme::Https,
            "example.com:8443",
            b"https://example.com:9443/next",
            true,
        );
        check(
            CredentialStripRule::AlwaysStrip,
            false,
            Scheme::Https,
            "example.com:8443",
            b"https://example.com:9443/next",
            true,
        );
        check(
            CredentialStripRule::SameHostPreservePortChange,
            false,
            Scheme::Https,
            "example.com:8443",
            b"https://example.com:9443/next",
            false,
        );

        // 3. Cross-host (including trailing dot -- no trailing-dot normalization!).
        for rule in [
            CredentialStripRule::CrossOriginOrSchemeDowngrade,
            CredentialStripRule::AlwaysStrip,
            CredentialStripRule::SameHostPreservePortChange,
        ] {
            check(
                rule,
                false,
                Scheme::Https,
                "example.com",
                b"https://other.com/next",
                true,
            );
            check(
                rule,
                false,
                Scheme::Https,
                "example.com",
                b"https://example.com./next",
                true,
            );
        }

        // 4. https -> http downgrade when explicitly allowed STILL strips under ALL 3 rules.
        for rule in [
            CredentialStripRule::CrossOriginOrSchemeDowngrade,
            CredentialStripRule::AlwaysStrip,
            CredentialStripRule::SameHostPreservePortChange,
        ] {
            check(
                rule,
                true,
                Scheme::Https,
                "example.com",
                b"http://example.com/plain",
                true,
            );
        }

        // 5. http -> https upgrade strips under CrossOriginOrSchemeDowngrade and AlwaysStrip,
        // and preserves under SameHostPreservePortChange.
        check(
            CredentialStripRule::CrossOriginOrSchemeDowngrade,
            false,
            Scheme::Http,
            "example.com",
            b"https://example.com/upgraded",
            true,
        );
        check(
            CredentialStripRule::AlwaysStrip,
            false,
            Scheme::Http,
            "example.com",
            b"https://example.com/upgraded",
            true,
        );
        check(
            CredentialStripRule::SameHostPreservePortChange,
            false,
            Scheme::Http,
            "example.com",
            b"https://example.com/upgraded",
            false,
        );
    }

    #[test]
    fn https_to_http_downgrade_refused_by_default() {
        let cfg = RedirectConfig::default();
        let prev = base_request(Scheme::Https, "example.com", "/secure");
        assert_eq!(
            RedirectSanitizer::next_request(
                &cfg,
                &prev,
                true,
                302,
                Some(b"http://example.com/insecure"),
                0,
            ),
            Err(RedirectError::HttpsToHttpRefused)
        );
    }

    #[test]
    fn method_and_body_transitions_for_301_302_303_307_308() {
        let cfg = RedirectConfig::default();
        let make_post = || {
            let mut head = base_request(Scheme::Https, "example.com", "/submit");
            head.method = Method::Post;
            head.headers.push(
                KnownHeader::ContentLength,
                HeaderValue::from_static("11").unwrap(),
            );
            head.headers.push(
                KnownHeader::ContentType,
                HeaderValue::from_static("text/plain").unwrap(),
            );
            head.headers.push(
                KnownHeader::ContentEncoding,
                HeaderValue::from_static("gzip").unwrap(),
            );
            head.headers.push(
                KnownHeader::ContentLanguage,
                HeaderValue::from_static("en").unwrap(),
            );
            head.headers.push(
                KnownHeader::ContentLocation,
                HeaderValue::from_static("/alt").unwrap(),
            );
            head.headers.push(
                KnownHeader::TransferEncoding,
                HeaderValue::from_static("chunked").unwrap(),
            );
            head.headers.push(
                KnownHeader::Digest,
                HeaderValue::from_static("sha-256=abc").unwrap(),
            );
            head
        };

        // 303 on HEAD preserves HEAD and drops representation headers.
        let mut head_req = make_post();
        head_req.method = Method::Head;
        let RedirectOutcome::Follow {
            request, keep_body, ..
        } = RedirectSanitizer::next_request(&cfg, &head_req, false, 303, Some(b"/done"), 0)
            .expect("303 HEAD must succeed")
        else {
            panic!("expected Follow");
        };
        assert_eq!(request.method, Method::Head);
        assert!(!keep_body);
        assert!(!request.headers.contains_known(KnownHeader::ContentType));
        assert!(!request.headers.contains_known(KnownHeader::Digest));

        // 303 on POST/PUT/DELETE rewrites to GET and drops body + all representation headers,
        // even when prev_body_replayable == false.
        for method in [Method::Post, Method::Put, Method::Delete] {
            let mut req = make_post();
            req.method = method;
            let RedirectOutcome::Follow {
                request, keep_body, ..
            } = RedirectSanitizer::next_request(&cfg, &req, false, 303, Some(b"/done"), 0)
                .expect("303 must succeed")
            else {
                panic!("expected Follow");
            };
            assert_eq!(request.method, Method::Get);
            assert!(!keep_body);
            for dropped in [
                KnownHeader::ContentLength,
                KnownHeader::ContentType,
                KnownHeader::ContentEncoding,
                KnownHeader::ContentLanguage,
                KnownHeader::ContentLocation,
                KnownHeader::TransferEncoding,
                KnownHeader::Digest,
            ] {
                assert!(!request.headers.contains_known(dropped));
            }
        }

        // 301 & 302 rewrite POST -> GET and drop representation headers.
        for status in [301u16, 302] {
            let req = make_post();
            let RedirectOutcome::Follow {
                request, keep_body, ..
            } = RedirectSanitizer::next_request(&cfg, &req, false, status, Some(b"/done"), 0)
                .expect("301/302 POST -> GET must succeed")
            else {
                panic!("expected Follow");
            };
            assert_eq!(request.method, Method::Get);
            assert!(!keep_body);
            assert!(!request.headers.contains_known(KnownHeader::ContentLength));
            assert!(!request.headers.contains_known(KnownHeader::ContentType));
        }

        // 307 & 308 preserve POST + representation headers when replayable, and refuse when not.
        for status in [307u16, 308] {
            let req = make_post();
            let RedirectOutcome::Follow {
                request, keep_body, ..
            } = RedirectSanitizer::next_request(&cfg, &req, true, status, Some(b"/retry"), 0)
                .expect("307/308 replayable must succeed")
            else {
                panic!("expected Follow");
            };
            assert_eq!(request.method, Method::Post);
            assert!(keep_body);
            assert!(request.headers.contains_known(KnownHeader::ContentType));
            assert!(request.headers.contains_known(KnownHeader::ContentLength));

            assert_eq!(
                RedirectSanitizer::next_request(&cfg, &req, false, status, Some(b"/retry"), 0),
                Err(RedirectError::RequiresReplay {
                    status,
                    location: Piece::from_static(b"/retry"),
                })
            );
        }
    }

    #[test]
    fn max_redirects_cap_and_non_redirect_cases() {
        let prev = base_request(Scheme::Https, "example.com", "/a");

        // max_redirects == 0 disables automatic following.
        let disabled = RedirectConfig {
            max_redirects: 0,
            ..RedirectConfig::default()
        };
        assert_eq!(
            RedirectSanitizer::next_request(&disabled, &prev, true, 302, Some(b"/b"), 0),
            Ok(RedirectOutcome::NotRedirect)
        );

        // Non-redirect status or missing Location returns NotRedirect.
        let cfg = RedirectConfig {
            max_redirects: 2,
            ..RedirectConfig::default()
        };
        assert_eq!(
            RedirectSanitizer::next_request(&cfg, &prev, true, 200, Some(b"/b"), 0),
            Ok(RedirectOutcome::NotRedirect)
        );
        assert_eq!(
            RedirectSanitizer::next_request(&cfg, &prev, true, 304, Some(b"/b"), 0),
            Ok(RedirectOutcome::NotRedirect)
        );
        assert_eq!(
            RedirectSanitizer::next_request(&cfg, &prev, true, 302, None, 0),
            Ok(RedirectOutcome::NotRedirect)
        );

        // Hitting max_redirects returns TooManyRedirects.
        assert_eq!(
            RedirectSanitizer::next_request(&cfg, &prev, true, 302, Some(b"/b"), 2),
            Err(RedirectError::TooManyRedirects { max_redirects: 2 })
        );

        // Falls back to Host header when prev_head.authority is None, and errors when both absent.
        let mut host_only =
            RequestHead::new(Method::Get, Piece::from_static(b"/x")).with_scheme(Scheme::Https);
        host_only.headers.push(
            KnownHeader::Host,
            HeaderValue::from_static("fallback.example").unwrap(),
        );
        let RedirectOutcome::Follow { request, .. } =
            RedirectSanitizer::next_request(&cfg, &host_only, true, 301, Some(b"/y"), 0)
                .expect("Host header fallback")
        else {
            panic!("expected Follow");
        };
        assert_eq!(
            request.authority.as_ref().map(Authority::as_str),
            Some("fallback.example")
        );

        let no_host =
            RequestHead::new(Method::Get, Piece::from_static(b"/x")).with_scheme(Scheme::Https);
        assert_eq!(
            RedirectSanitizer::next_request(&cfg, &no_host, true, 301, Some(b"/y"), 0),
            Err(RedirectError::MissingBaseAuthority)
        );
    }
}
