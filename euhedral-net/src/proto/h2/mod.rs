//! Sans-IO HTTP/2 (RFC 9113) and HPACK (RFC 7541) protocol engine.
//!
//! - [`frame`]: 9-byte binary frame parser (incremental, split-invariant, zero-copy [`Piece`]
//!   slicing, modal `CONTINUATION` lock) and zero-copy vectored [`PieceChain`] encoder.
//! - [`hpack`]: RFC 7541 static/dynamic/Huffman HPACK codec (never-indexed sensitive headers) and
//!   RFC 9113 section 8 request/response/trailer header validation.
//!
//! [`Piece`]: crate::piece::Piece
//! [`PieceChain`]: crate::piece::PieceChain

pub mod frame;
pub mod hpack;
