//! TLS cryptographic provider isolation for `euhedral-net`.
//!
//! Higher layers obtain the process-wide immutable [`CryptoProvider`] through [`provider`] so the
//! concrete cryptographic backend stays encapsulated in one place.

use std::sync::{Arc, OnceLock};

use rustls::crypto::{CryptoProvider, aws_lc_rs};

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

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use rustls::CipherSuite;
    use rustls::ProtocolVersion;

    use super::provider;

    #[test]
    fn provider_exposes_tls13_and_tls12_suites_and_is_stable() {
        let first = provider();
        let second = provider();
        assert!(
            Arc::ptr_eq(first, second),
            "provider() must return the same Arc instance across repeated calls"
        );

        let suites: Vec<CipherSuite> = first.cipher_suites.iter().map(|s| s.suite()).collect();
        for required in [
            CipherSuite::TLS13_AES_128_GCM_SHA256,
            CipherSuite::TLS13_AES_256_GCM_SHA384,
            CipherSuite::TLS13_CHACHA20_POLY1305_SHA256,
        ] {
            assert!(
                suites.contains(&required),
                "provider() missing required TLS 1.3 cipher suite {required:?}"
            );
        }

        let has_tls12 = first
            .cipher_suites
            .iter()
            .any(|s| s.version().version == ProtocolVersion::TLSv1_2);
        assert!(
            has_tls12,
            "provider() must include at least one TLS 1.2 cipher suite"
        );
    }

    #[cfg(feature = "http3")]
    #[test]
    fn quinn_proto_configs_construct_cleanly() {
        use quinn_proto::{EndpointConfig, TransportConfig};

        let endpoint = EndpointConfig::default();
        let transport = TransportConfig::default();
        assert!(endpoint.get_max_udp_payload_size() >= 1200);
        assert!(!format!("{transport:?}").is_empty());
    }
}
