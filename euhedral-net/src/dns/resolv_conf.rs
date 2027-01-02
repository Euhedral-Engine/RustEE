//! System `resolv.conf(5)` parsing, search-domain normalization, candidate expansion, and
//! bounded cold-startup file reading.
//!
//! All parsing and candidate-expansion functions are pure and thread safe.

use std::borrow::Cow;
#[cfg(unix)]
use std::fs::File;
use std::io::Read;
use std::net::{IpAddr, SocketAddr};
#[cfg(unix)]
use std::path::Path;

use super::{DnsError, MAX_DNS_WIRE_NAME_LEN, normalize_host};

/// Default `ndots` threshold per `resolv.conf(5)`.
pub const DEFAULT_NDOTS: u8 = 1;

/// Maximum permitted `ndots` value per `resolv.conf(5)`.
pub const MAX_NDOTS: u8 = 15;

/// Standard DNS nameserver port (`53`).
pub const DEFAULT_DNS_PORT: u16 = 53;

/// Maximum RFC 1035 textual hostname length without a trailing dot (`253` bytes, corresponding to
/// `255` wire octets including the initial label length and root null terminator).
pub const MAX_DNS_NAME_TEXT_LEN: usize = MAX_DNS_WIRE_NAME_LEN - 2;

/// Upper bound in bytes read from `/etc/resolv.conf` by [`super::DnsResolverConfig::from_system`].
pub const MAX_RESOLV_CONF_BYTES: usize = 64 * 1024;

/// Upper bound in bytes read from `/etc/hosts` by [`super::DnsResolverConfig::from_system`].
pub const MAX_HOSTS_FILE_BYTES: usize = 1024 * 1024;

/// Parsed DNS resolver settings from `resolv.conf(5)` text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvConf {
    /// Ordered, deduplicated upstream nameserver addresses on port `53`.
    pub nameservers: Vec<SocketAddr>,
    /// Ordered, deduplicated, lowercase ASCII search domains without leading or trailing dots.
    pub search_domains: Vec<String>,
    /// Minimum dot threshold before trying the bare hostname first (`0..=15`, default `1`).
    pub ndots: u8,
}

impl Default for ResolvConf {
    fn default() -> Self {
        Self {
            nameservers: Vec::new(),
            search_domains: Vec::new(),
            ndots: DEFAULT_NDOTS,
        }
    }
}

/// Validates and normalizes a DNS search domain to lowercase ASCII without leading or trailing
/// dots.
///
/// Strips at most one leading `.` and one trailing `.`. Rejects empty domains, repeated dots,
/// empty labels, labels above `63` octets, total length above `253` bytes, and invalid label
/// bytes.
pub fn normalize_search_domain(domain: &str) -> Result<String, DnsError> {
    let trimmed = domain.strip_prefix('.').unwrap_or(domain);
    let trimmed = trimmed.strip_suffix('.').unwrap_or(trimmed);
    if trimmed.is_empty() || trimmed.starts_with('.') || trimmed.ends_with('.') {
        return Err(DnsError::InvalidHost);
    }
    normalize_host(trimmed)
}

/// Parses `resolv.conf(5)` text into a [`ResolvConf`].
///
/// Strips `#` and `;` inline comments, supports LF and CRLF line endings, deduplicates
/// `nameserver` IPv4 and IPv6 addresses on port `53` (skipping `%`-scoped IPv6 addresses),
/// applies last-wins semantics across `search` and `domain` directives (an empty `search` clears
/// earlier entries; `domain` uses its first token), and clamps valid `options ndots:<n>` values
/// to `0..=15`.
pub fn parse_resolv_conf(contents: &str) -> ResolvConf {
    let mut conf = ResolvConf::default();
    for raw_line in contents.lines() {
        let line = raw_line.split(['#', ';']).next().unwrap_or("");
        let mut tokens = line.split_ascii_whitespace();
        let Some(directive) = tokens.next() else {
            continue;
        };
        match directive {
            "nameserver" => {
                let Some(ip_token) = tokens.next() else {
                    continue;
                };
                if ip_token.contains('%') {
                    continue;
                }
                if let Ok(ip) = ip_token.parse::<IpAddr>() {
                    let addr = SocketAddr::new(ip, DEFAULT_DNS_PORT);
                    if !conf.nameservers.contains(&addr) {
                        conf.nameservers.push(addr);
                    }
                }
            }
            "search" => {
                conf.search_domains.clear();
                for domain_token in tokens {
                    if let Ok(normalized) = normalize_search_domain(domain_token)
                        && !conf.search_domains.contains(&normalized)
                    {
                        conf.search_domains.push(normalized);
                    }
                }
            }
            "domain" => {
                conf.search_domains.clear();
                if let Some(domain_token) = tokens.next()
                    && let Ok(normalized) = normalize_search_domain(domain_token)
                {
                    conf.search_domains.push(normalized);
                }
            }
            "options" => {
                for opt in tokens {
                    if let Some(raw_val) = opt.strip_prefix("ndots:")
                        && !raw_val.is_empty()
                        && raw_val.bytes().all(|b| b.is_ascii_digit())
                    {
                        conf.ndots = raw_val.parse::<u8>().unwrap_or(MAX_NDOTS).min(MAX_NDOTS);
                    }
                }
            }
            _ => {}
        }
    }
    conf
}

/// Builds the ordered list of lowercase ASCII candidate hostnames for `raw_host`.
///
/// - A trailing-dot FQDN (for example `db.internal.`) strips the dot and returns only
///   `[normalized]`, bypassing `search_domains`.
/// - When `is_static_host(&normalized)` returns `true` (`files dns` precedence), `normalized` is
///   placed first even when its dot count is below `ndots`.
/// - Otherwise `normalized` is tried first when `dot_count >= ndots` or `search_domains` is
///   empty, and last when `dot_count < ndots` and `search_domains` is non-empty.
/// - Invalid `search_domains` entries are skipped (matching [`parse_resolv_conf`]).
/// - Expanded candidates longer than `253` bytes (`MAX_DNS_NAME_TEXT_LEN`) are skipped, and
///   candidates are deduplicated case-insensitively while preserving order.
pub fn expand_search_candidates(
    raw_host: &str,
    search_domains: &[String],
    ndots: u8,
    is_static_host: impl Fn(&str) -> bool,
) -> Result<Vec<String>, DnsError> {
    let is_fqdn = raw_host.ends_with('.');
    let normalized = normalize_host(raw_host)?;
    Ok(expand_normalized_candidates_impl(
        normalized,
        is_fqdn,
        search_domains,
        ndots,
        true,
        is_static_host,
    ))
}

pub(crate) fn expand_normalized_candidates(
    normalized: String,
    is_fqdn: bool,
    normalized_search_domains: &[String],
    ndots: u8,
    is_static_host: impl Fn(&str) -> bool,
) -> Vec<String> {
    expand_normalized_candidates_impl(
        normalized,
        is_fqdn,
        normalized_search_domains,
        ndots,
        false,
        is_static_host,
    )
}

fn expand_normalized_candidates_impl(
    normalized: String,
    is_fqdn: bool,
    search_domains: &[String],
    ndots: u8,
    normalize_domains: bool,
    is_static_host: impl Fn(&str) -> bool,
) -> Vec<String> {
    if is_fqdn || search_domains.is_empty() {
        return vec![normalized];
    }

    let dot_count = normalized.bytes().filter(|&b| b == b'.').count();
    let bare_first = is_static_host(&normalized) || dot_count >= usize::from(ndots);

    let mut candidates = Vec::with_capacity(search_domains.len() + 1);
    if bare_first {
        candidates.push(normalized.clone());
    }

    for raw_domain in search_domains {
        let domain = if normalize_domains {
            let Ok(norm) = normalize_search_domain(raw_domain) else {
                continue;
            };
            Cow::Owned(norm)
        } else {
            Cow::Borrowed(raw_domain.as_str())
        };

        let total_len = normalized.len() + 1 + domain.len();
        if total_len > MAX_DNS_NAME_TEXT_LEN {
            continue;
        }
        let mut candidate = String::with_capacity(total_len);
        candidate.push_str(&normalized);
        candidate.push('.');
        candidate.push_str(&domain);
        if !candidates.contains(&candidate) {
            candidates.push(candidate);
        }
    }

    if !bare_first && !candidates.contains(&normalized) {
        candidates.push(normalized);
    }

    candidates
}

/// Reads at most `max_bytes` from `reader` into lossy UTF-8 text.
///
/// When the stream exceeds `max_bytes`, truncates at the last `\n` within the bound so no partial
/// trailing line is parsed. Returns `None` on I/O error or when an oversized stream contains no
/// newline within `max_bytes`.
pub fn read_bounded_text(reader: impl Read, max_bytes: usize) -> Option<String> {
    let cap = max_bytes.saturating_add(1);
    let mut buf = Vec::new();
    reader.take(cap as u64).read_to_end(&mut buf).ok()?;
    if buf.len() > max_bytes {
        buf.truncate(max_bytes);
        let cut = buf.iter().rposition(|&b| b == b'\n')?;
        buf.truncate(cut + 1);
    }
    Some(String::from_utf8_lossy(&buf).into_owned())
}

#[cfg(unix)]
fn read_bounded_file(path: &Path, max_bytes: usize) -> Option<String> {
    let file = File::open(path).ok()?;
    read_bounded_text(file, max_bytes)
}

#[cfg(unix)]
pub(crate) fn read_system_texts() -> (Option<String>, Option<String>) {
    let resolv = read_bounded_file(Path::new("/etc/resolv.conf"), MAX_RESOLV_CONF_BYTES);
    let hosts = read_bounded_file(Path::new("/etc/hosts"), MAX_HOSTS_FILE_BYTES);
    (resolv, hosts)
}
