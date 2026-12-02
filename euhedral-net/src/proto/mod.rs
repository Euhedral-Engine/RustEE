//! Sans-IO wire protocol engines (`h1`, `h2`, and `h3`).
//!
//! Every codec in `proto` is a pure, deterministic state machine with no socket, clock, or lock
//! dependencies: arbitrary buffer splits produce identical protocol events and error offsets.

pub mod h1;
#[cfg(feature = "http2")]
pub mod h2;
#[cfg(feature = "http3")]
pub mod h3;
#[cfg(any(feature = "http2", feature = "http3"))]
pub mod huffman;

/// How a transport stream reached EOF, used to distinguish authenticated TLS shutdown from raw
/// TCP truncation on read-to-close HTTP/1.x responses.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TlsCloseKind {
    /// Cleartext TCP connection (no TLS framing).
    Plain = 0,
    /// TLS connection that received a cryptographic `close_notify` alert before EOF.
    CloseNotify = 1,
    /// TLS connection whose underlying TCP stream hit EOF without `close_notify`.
    RawEof = 2,
}

impl TlsCloseKind {
    /// Decodes a [`TlsCloseKind`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Plain),
            1 => Some(Self::CloseNotify),
            2 => Some(Self::RawEof),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::TlsCloseKind;

    #[test]
    fn tls_close_kind_discriminants_round_trip() {
        for kind in [
            TlsCloseKind::Plain,
            TlsCloseKind::CloseNotify,
            TlsCloseKind::RawEof,
        ] {
            assert_eq!(TlsCloseKind::from_u8(kind as u8), Some(kind));
        }
        assert_eq!(TlsCloseKind::from_u8(3), None);
    }
}
