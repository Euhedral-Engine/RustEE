//! RFC 7541 HPACK header compression codec and RFC 9113 section 8 HTTP/2 header validation.
//!
//! Includes:
//! - The 61-entry RFC 7541 Appendix A static table with O(1) lookup by index and O(1) reverse
//!   lookup via [`KnownHeader`].
//! - The 257-symbol (256 octets + EOS) RFC 7541 Appendix B canonical Huffman encoder and 4-bit
//!   state-table decoder refusing invalid padding, padding longer than 7 bits, truncated codes,
//!   and embedded EOS symbols (`CompressionError`).
//! - Variable-length integer codec (prefixes 1..=8 bits) refusing overflow cleanly.
//! - Bounded [`VecDeque`] dynamic table capped at `min(peer_header_table_size, max_hpack_table_bytes)`,
//!   rejecting mid-block dynamic table size updates (`CompressionError`).
//! - Sensitive header enforcement (`Authorization`, `Proxy-Authorization`, `Cookie`, `Set-Cookie`,
//!   and any `HeaderValue` with `is_sensitive() == true`) always encoded as Literal Header Field
//!   Never Indexed (`0x10`).
//! - Strict RFC 9113 section 8 request, response, and trailer validators.

use std::collections::VecDeque;
use std::error::Error;
use std::fmt;
use std::sync::OnceLock;

use bytes::{BufMut, BytesMut};

use crate::message::{
    Authority, HeaderField, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead,
    ResponseHead, Scheme, Version, is_tchar, is_valid_header_value_byte,
};
use crate::piece::Piece;
use crate::proto::h1::is_forbidden_trailer_header;

use super::frame::H2ErrorCode;

/// Per-entry RFC 7541 section 4.1 dynamic table overhead in bytes.
pub const HPACK_ENTRY_OVERHEAD: usize = 32;

/// Default RFC 9113 `SETTINGS_HEADER_TABLE_SIZE` (4096 bytes).
pub const DEFAULT_HEADER_TABLE_SIZE: usize = 4096;

/// Number of entries in the RFC 7541 Appendix A static table (`1..=61`).
pub const STATIC_TABLE_LEN: usize = 61;

/// Static table entries indexed `1..=61` (`STATIC_TABLE[index - 1]`).
pub const STATIC_TABLE: [(&str, &str); STATIC_TABLE_LEN] = [
    (":authority", ""),                   // 1
    (":method", "GET"),                   // 2
    (":method", "POST"),                  // 3
    (":path", "/"),                       // 4
    (":path", "/index.html"),             // 5
    (":scheme", "http"),                  // 6
    (":scheme", "https"),                 // 7
    (":status", "200"),                   // 8
    (":status", "204"),                   // 9
    (":status", "206"),                   // 10
    (":status", "304"),                   // 11
    (":status", "400"),                   // 12
    (":status", "404"),                   // 13
    (":status", "500"),                   // 14
    ("accept-charset", ""),               // 15
    ("accept-encoding", "gzip, deflate"), // 16
    ("accept-language", ""),              // 17
    ("accept-ranges", ""),                // 18
    ("accept", ""),                       // 19
    ("access-control-allow-origin", ""),  // 20
    ("age", ""),                          // 21
    ("allow", ""),                        // 22
    ("authorization", ""),                // 23
    ("cache-control", ""),                // 24
    ("content-disposition", ""),          // 25
    ("content-encoding", ""),             // 26
    ("content-language", ""),             // 27
    ("content-length", ""),               // 28
    ("content-location", ""),             // 29
    ("content-range", ""),                // 30
    ("content-type", ""),                 // 31
    ("cookie", ""),                       // 32
    ("date", ""),                         // 33
    ("etag", ""),                         // 34
    ("expect", ""),                       // 35
    ("expires", ""),                      // 36
    ("from", ""),                         // 37
    ("host", ""),                         // 38
    ("if-match", ""),                     // 39
    ("if-modified-since", ""),            // 40
    ("if-none-match", ""),                // 41
    ("if-range", ""),                     // 42
    ("if-unmodified-since", ""),          // 43
    ("last-modified", ""),                // 44
    ("link", ""),                         // 45
    ("location", ""),                     // 46
    ("max-forwards", ""),                 // 47
    ("proxy-authenticate", ""),           // 48
    ("proxy-authorization", ""),          // 49
    ("range", ""),                        // 50
    ("referer", ""),                      // 51
    ("refresh", ""),                      // 52
    ("retry-after", ""),                  // 53
    ("server", ""),                       // 54
    ("set-cookie", ""),                   // 55
    ("strict-transport-security", ""),    // 56
    ("transfer-encoding", ""),            // 57
    ("user-agent", ""),                   // 58
    ("vary", ""),                         // 59
    ("via", ""),                          // 60
    ("www-authenticate", ""),             // 61
];

/// Compile-time O(1) lookup from [`KnownHeader`] discriminant to RFC 7541 static table index
/// (`0` if not present in the static table).
const KNOWN_HEADER_TO_STATIC_INDEX: [u8; KnownHeader::COUNT] = {
    let mut table = [0u8; KnownHeader::COUNT];
    table[KnownHeader::AcceptCharset as usize] = 15;
    table[KnownHeader::AcceptEncoding as usize] = 16;
    table[KnownHeader::AcceptLanguage as usize] = 17;
    table[KnownHeader::AcceptRanges as usize] = 18;
    table[KnownHeader::Accept as usize] = 19;
    table[KnownHeader::AccessControlAllowOrigin as usize] = 20;
    table[KnownHeader::Age as usize] = 21;
    table[KnownHeader::Allow as usize] = 22;
    table[KnownHeader::Authorization as usize] = 23;
    table[KnownHeader::CacheControl as usize] = 24;
    table[KnownHeader::ContentDisposition as usize] = 25;
    table[KnownHeader::ContentEncoding as usize] = 26;
    table[KnownHeader::ContentLanguage as usize] = 27;
    table[KnownHeader::ContentLength as usize] = 28;
    table[KnownHeader::ContentLocation as usize] = 29;
    table[KnownHeader::ContentRange as usize] = 30;
    table[KnownHeader::ContentType as usize] = 31;
    table[KnownHeader::Cookie as usize] = 32;
    table[KnownHeader::Date as usize] = 33;
    table[KnownHeader::Etag as usize] = 34;
    table[KnownHeader::Expect as usize] = 35;
    table[KnownHeader::Expires as usize] = 36;
    table[KnownHeader::From as usize] = 37;
    table[KnownHeader::Host as usize] = 38;
    table[KnownHeader::IfMatch as usize] = 39;
    table[KnownHeader::IfModifiedSince as usize] = 40;
    table[KnownHeader::IfNoneMatch as usize] = 41;
    table[KnownHeader::IfRange as usize] = 42;
    table[KnownHeader::IfUnmodifiedSince as usize] = 43;
    table[KnownHeader::LastModified as usize] = 44;
    table[KnownHeader::Link as usize] = 45;
    table[KnownHeader::Location as usize] = 46;
    table[KnownHeader::MaxForwards as usize] = 47;
    table[KnownHeader::ProxyAuthenticate as usize] = 48;
    table[KnownHeader::ProxyAuthorization as usize] = 49;
    table[KnownHeader::Range as usize] = 50;
    table[KnownHeader::Referer as usize] = 51;
    table[KnownHeader::Refresh as usize] = 52;
    table[KnownHeader::RetryAfter as usize] = 53;
    table[KnownHeader::Server as usize] = 54;
    table[KnownHeader::SetCookie as usize] = 55;
    table[KnownHeader::StrictTransportSecurity as usize] = 56;
    table[KnownHeader::TransferEncoding as usize] = 57;
    table[KnownHeader::UserAgent as usize] = 58;
    table[KnownHeader::Vary as usize] = 59;
    table[KnownHeader::Via as usize] = 60;
    table[KnownHeader::WwwAuthenticate as usize] = 61;
    table
};

/// Returns the `(name, value)` static table entry for 1-based `index` (`1..=61`).
#[inline]
pub const fn static_table_get(index: usize) -> Option<(&'static str, &'static str)> {
    if index == 0 || index > STATIC_TABLE_LEN {
        return None;
    }
    Some(STATIC_TABLE[index - 1])
}

/// Returns the 1-based HPACK static table index for a [`KnownHeader`], if present.
#[inline]
pub const fn static_index_for_known(known: KnownHeader) -> Option<usize> {
    let idx = KNOWN_HEADER_TO_STATIC_INDEX[known as usize];
    if idx == 0 { None } else { Some(idx as usize) }
}

/// Looks up a header `(name, value)` in the RFC 7541 static table.
///
/// Returns `(index, exact_value_match)` when at least the header name matches.
fn lookup_static(name: &[u8], value: &[u8]) -> Option<(usize, bool)> {
    if name.starts_with(b":") {
        return match name {
            b":authority" => Some((1, value.is_empty())),
            b":method" => match value {
                b"GET" => Some((2, true)),
                b"POST" => Some((3, true)),
                _ => Some((2, false)),
            },
            b":path" => match value {
                b"/" => Some((4, true)),
                b"/index.html" => Some((5, true)),
                _ => Some((4, false)),
            },
            b":scheme" => match value {
                b"http" => Some((6, true)),
                b"https" => Some((7, true)),
                _ => Some((6, false)),
            },
            b":status" => match value {
                b"200" => Some((8, true)),
                b"204" => Some((9, true)),
                b"206" => Some((10, true)),
                b"304" => Some((11, true)),
                b"400" => Some((12, true)),
                b"404" => Some((13, true)),
                b"500" => Some((14, true)),
                _ => Some((8, false)),
            },
            _ => None,
        };
    }

    let known = KnownHeader::from_lowercase_bytes(name)?;
    let idx = static_index_for_known(known)?;
    let exact = STATIC_TABLE[idx - 1].1.as_bytes() == value;
    Some((idx, exact))
}

// ============================================================================
// RFC 7541 Appendix B Canonical Huffman Table & 4-Bit State-Table Codec
// ============================================================================

/// RFC 7541 Appendix B Huffman code table: `(code, bit_len)` for symbols `0..=255` and EOS (`256`).
const HUFFMAN_TABLE: [(u32, u8); 257] = [
    (0x1ff8, 13),     // 0
    (0x7fffd8, 23),   // 1
    (0xfffffe2, 28),  // 2
    (0xfffffe3, 28),  // 3
    (0xfffffe4, 28),  // 4
    (0xfffffe5, 28),  // 5
    (0xfffffe6, 28),  // 6
    (0xfffffe7, 28),  // 7
    (0xfffffe8, 28),  // 8
    (0xffffea, 24),   // 9
    (0x3ffffffc, 30), // 10
    (0xfffffe9, 28),  // 11
    (0xfffffea, 28),  // 12
    (0x3ffffffd, 30), // 13
    (0xfffffeb, 28),  // 14
    (0xfffffec, 28),  // 15
    (0xfffffed, 28),  // 16
    (0xfffffee, 28),  // 17
    (0xfffffef, 28),  // 18
    (0xffffff0, 28),  // 19
    (0xffffff1, 28),  // 20
    (0xffffff2, 28),  // 21
    (0x3ffffffe, 30), // 22
    (0xffffff3, 28),  // 23
    (0xffffff4, 28),  // 24
    (0xffffff5, 28),  // 25
    (0xffffff6, 28),  // 26
    (0xffffff7, 28),  // 27
    (0xffffff8, 28),  // 28
    (0xffffff9, 28),  // 29
    (0xffffffa, 28),  // 30
    (0xffffffb, 28),  // 31
    (0x14, 6),        // 32 ' '
    (0x3f8, 10),      // 33 '!'
    (0x3f9, 10),      // 34 '"'
    (0xffa, 12),      // 35 '#'
    (0x1ff9, 13),     // 36 '$'
    (0x15, 6),        // 37 '%'
    (0xf8, 8),        // 38 '&'
    (0x7fa, 11),      // 39 '\''
    (0x3fa, 10),      // 40 '('
    (0x3fb, 10),      // 41 ')'
    (0xf9, 8),        // 42 '*'
    (0x7fb, 11),      // 43 '+'
    (0xfa, 8),        // 44 ','
    (0x16, 6),        // 45 '-'
    (0x17, 6),        // 46 '.'
    (0x18, 6),        // 47 '/'
    (0x0, 5),         // 48 '0'
    (0x1, 5),         // 49 '1'
    (0x2, 5),         // 50 '2'
    (0x19, 6),        // 51 '3'
    (0x1a, 6),        // 52 '4'
    (0x1b, 6),        // 53 '5'
    (0x1c, 6),        // 54 '6'
    (0x1d, 6),        // 55 '7'
    (0x1e, 6),        // 56 '8'
    (0x1f, 6),        // 57 '9'
    (0x5c, 7),        // 58 ':'
    (0xfb, 8),        // 59 ';'
    (0x7ffc, 15),     // 60 '<'
    (0x20, 6),        // 61 '='
    (0xffb, 12),      // 62 '>'
    (0x3fc, 10),      // 63 '?'
    (0x1ffa, 13),     // 64 '@'
    (0x21, 6),        // 65 'A'
    (0x5d, 7),        // 66 'B'
    (0x5e, 7),        // 67 'C'
    (0x5f, 7),        // 68 'D'
    (0x60, 7),        // 69 'E'
    (0x61, 7),        // 70 'F'
    (0x62, 7),        // 71 'G'
    (0x63, 7),        // 72 'H'
    (0x64, 7),        // 73 'I'
    (0x65, 7),        // 74 'J'
    (0x66, 7),        // 75 'K'
    (0x67, 7),        // 76 'L'
    (0x68, 7),        // 77 'M'
    (0x69, 7),        // 78 'N'
    (0x6a, 7),        // 79 'O'
    (0x6b, 7),        // 80 'P'
    (0x6c, 7),        // 81 'Q'
    (0x6d, 7),        // 82 'R'
    (0x6e, 7),        // 83 'S'
    (0x6f, 7),        // 84 'T'
    (0x70, 7),        // 85 'U'
    (0x71, 7),        // 86 'V'
    (0x72, 7),        // 87 'W'
    (0xfc, 8),        // 88 'X'
    (0x73, 7),        // 89 'Y'
    (0xfd, 8),        // 90 'Z'
    (0x1ffb, 13),     // 91 '['
    (0x7fff0, 19),    // 92 '\\'
    (0x1ffc, 13),     // 93 ']'
    (0x3ffc, 14),     // 94 '^'
    (0x22, 6),        // 95 '_'
    (0x7ffd, 15),     // 96 '`'
    (0x3, 5),         // 97 'a'
    (0x23, 6),        // 98 'b'
    (0x4, 5),         // 99 'c'
    (0x24, 6),        // 100 'd'
    (0x5, 5),         // 101 'e'
    (0x25, 6),        // 102 'f'
    (0x26, 6),        // 103 'g'
    (0x27, 6),        // 104 'h'
    (0x6, 5),         // 105 'i'
    (0x74, 7),        // 106 'j'
    (0x75, 7),        // 107 'k'
    (0x28, 6),        // 108 'l'
    (0x29, 6),        // 109 'm'
    (0x2a, 6),        // 110 'n'
    (0x7, 5),         // 111 'o'
    (0x2b, 6),        // 112 'p'
    (0x76, 7),        // 113 'q'
    (0x2c, 6),        // 114 'r'
    (0x8, 5),         // 115 's'
    (0x9, 5),         // 116 't'
    (0x2d, 6),        // 117 'u'
    (0x77, 7),        // 118 'v'
    (0x78, 7),        // 119 'w'
    (0x79, 7),        // 120 'x'
    (0x7a, 7),        // 121 'y'
    (0x7b, 7),        // 122 'z'
    (0x7ffe, 15),     // 123 '{'
    (0x7fc, 11),      // 124 '|'
    (0x3ffd, 14),     // 125 '}'
    (0x1ffd, 13),     // 126 '~'
    (0xffffffc, 28),  // 127
    (0xfffe6, 20),    // 128
    (0x3fffd2, 22),   // 129
    (0xfffe7, 20),    // 130
    (0xfffe8, 20),    // 131
    (0x3fffd3, 22),   // 132
    (0x3fffd4, 22),   // 133
    (0x3fffd5, 22),   // 134
    (0x7fffd9, 23),   // 135
    (0x3fffd6, 22),   // 136
    (0x7fffda, 23),   // 137
    (0x7fffdb, 23),   // 138
    (0x7fffdc, 23),   // 139
    (0x7fffdd, 23),   // 140
    (0x7fffde, 23),   // 141
    (0xffffeb, 24),   // 142
    (0x7fffdf, 23),   // 143
    (0xffffec, 24),   // 144
    (0xffffed, 24),   // 145
    (0x3fffd7, 22),   // 146
    (0x7fffe0, 23),   // 147
    (0xffffee, 24),   // 148
    (0x7fffe1, 23),   // 149
    (0x7fffe2, 23),   // 150
    (0x7fffe3, 23),   // 151
    (0x7fffe4, 23),   // 152
    (0x1fffdc, 21),   // 153
    (0x3fffd8, 22),   // 154
    (0x7fffe5, 23),   // 155
    (0x3fffd9, 22),   // 156
    (0x7fffe6, 23),   // 157
    (0x7fffe7, 23),   // 158
    (0xffffef, 24),   // 159
    (0x3fffda, 22),   // 160
    (0x1fffdd, 21),   // 161
    (0xfffe9, 20),    // 162
    (0x3fffdb, 22),   // 163
    (0x3fffdc, 22),   // 164
    (0x7fffe8, 23),   // 165
    (0x7fffe9, 23),   // 166
    (0x1fffde, 21),   // 167
    (0x7fffea, 23),   // 168
    (0x3fffdd, 22),   // 169
    (0x3fffde, 22),   // 170
    (0xfffff0, 24),   // 171
    (0x1fffdf, 21),   // 172
    (0x3fffdf, 22),   // 173
    (0x7fffeb, 23),   // 174
    (0x7fffec, 23),   // 175
    (0x1fffe0, 21),   // 176
    (0x1fffe1, 21),   // 177
    (0x3fffe0, 22),   // 178
    (0x1fffe2, 21),   // 179
    (0x7fffed, 23),   // 180
    (0x3fffe1, 22),   // 181
    (0x7fffee, 23),   // 182
    (0x7fffef, 23),   // 183
    (0xfffea, 20),    // 184
    (0x3fffe2, 22),   // 185
    (0x3fffe3, 22),   // 186
    (0x3fffe4, 22),   // 187
    (0x7ffff0, 23),   // 188
    (0x3fffe5, 22),   // 189
    (0x3fffe6, 22),   // 190
    (0x7ffff1, 23),   // 191
    (0x3ffffe0, 26),  // 192
    (0x3ffffe1, 26),  // 193
    (0xfffeb, 20),    // 194
    (0x7fff1, 19),    // 195
    (0x3fffe7, 22),   // 196
    (0x7ffff2, 23),   // 197
    (0x3fffe8, 22),   // 198
    (0x1ffffec, 25),  // 199
    (0x3ffffe2, 26),  // 200
    (0x3ffffe3, 26),  // 201
    (0x3ffffe4, 26),  // 202
    (0x7ffffde, 27),  // 203
    (0x7ffffdf, 27),  // 204
    (0x3ffffe5, 26),  // 205
    (0xfffff1, 24),   // 206
    (0x1ffffed, 25),  // 207
    (0x7fff2, 19),    // 208
    (0x1fffe3, 21),   // 209
    (0x3ffffe6, 26),  // 210
    (0x7ffffe0, 27),  // 211
    (0x7ffffe1, 27),  // 212
    (0x3ffffe7, 26),  // 213
    (0x7ffffe2, 27),  // 214
    (0xfffff2, 24),   // 215
    (0x1fffe4, 21),   // 216
    (0x1fffe5, 21),   // 217
    (0x3ffffe8, 26),  // 218
    (0x3ffffe9, 26),  // 219
    (0xffffffd, 28),  // 220
    (0x7ffffe3, 27),  // 221
    (0x7ffffe4, 27),  // 222
    (0x7ffffe5, 27),  // 223
    (0xfffec, 20),    // 224
    (0xfffff3, 24),   // 225
    (0xfffed, 20),    // 226
    (0x1fffe6, 21),   // 227
    (0x3fffe9, 22),   // 228
    (0x1fffe7, 21),   // 229
    (0x1fffe8, 21),   // 230
    (0x7ffff3, 23),   // 231
    (0x3fffea, 22),   // 232
    (0x3fffeb, 22),   // 233
    (0x1ffffee, 25),  // 234
    (0x1ffffef, 25),  // 235
    (0xfffff4, 24),   // 236
    (0xfffff5, 24),   // 237
    (0x3ffffea, 26),  // 238
    (0x7ffff4, 23),   // 239
    (0x3ffffeb, 26),  // 240
    (0x7ffffe6, 27),  // 241
    (0x3ffffec, 26),  // 242
    (0x3ffffed, 26),  // 243
    (0x7ffffe7, 27),  // 244
    (0x7ffffe8, 27),  // 245
    (0x7ffffe9, 27),  // 246
    (0x7ffffea, 27),  // 247
    (0x7ffffeb, 27),  // 248
    (0xffffffe, 28),  // 249
    (0x7ffffec, 27),  // 250
    (0x7ffffed, 27),  // 251
    (0x7ffffee, 27),  // 252
    (0x7ffffef, 27),  // 253
    (0x7fffff0, 27),  // 254
    (0x3ffffee, 26),  // 255
    (0x3fffffff, 30), // 256 EOS
];

const TRANS_EMIT: u8 = 0x1;
const TRANS_ERROR: u8 = 0x2;

#[derive(Clone, Copy, Debug)]
struct NibbleTransition {
    next_state: u16,
    sym: u8,
    flags: u8,
}

/// Immutable 4-bit DFA built once from [`HUFFMAN_TABLE`] via [`OnceLock`].
///
/// A full binary tree with 257 leaves has exactly 256 internal nodes; every code has length >= 5,
/// so each 4-bit nibble transition emits at most one symbol.
struct HuffmanDfa {
    transitions: Box<[[NibbleTransition; 16]; 256]>,
    accepts_eos: [bool; 256],
}

static HUFFMAN_DFA: OnceLock<HuffmanDfa> = OnceLock::new();

fn huffman_dfa() -> &'static HuffmanDfa {
    HUFFMAN_DFA.get_or_init(build_huffman_dfa)
}

fn build_huffman_dfa() -> HuffmanDfa {
    #[derive(Clone, Copy)]
    struct TrieNode {
        children: [i32; 2], // >= 0: internal node index; < 0: -(sym + 1)
        depth: u8,
        all_ones: bool,
    }

    let mut nodes = Vec::with_capacity(256);
    nodes.push(TrieNode {
        children: [0, 0],
        depth: 0,
        all_ones: true,
    });

    for (sym, &(code, bit_len)) in HUFFMAN_TABLE.iter().enumerate() {
        let mut cur = 0usize;
        for shift in (0..bit_len).rev() {
            let bit = ((code >> shift) & 1) as usize;
            if shift == 0 {
                nodes[cur].children[bit] = -((sym as i32) + 1);
            } else {
                let next = nodes[cur].children[bit];
                if next == 0 {
                    let new_idx = nodes.len();
                    let depth = nodes[cur].depth + 1;
                    let all_ones = nodes[cur].all_ones && bit == 1;
                    nodes.push(TrieNode {
                        children: [0, 0],
                        depth,
                        all_ones,
                    });
                    nodes[cur].children[bit] = new_idx as i32;
                    cur = new_idx;
                } else {
                    cur = next as usize;
                }
            }
        }
    }

    debug_assert_eq!(nodes.len(), 256);

    let mut transitions = Box::new(
        [[NibbleTransition {
            next_state: 0,
            sym: 0,
            flags: 0,
        }; 16]; 256],
    );
    let mut accepts_eos = [false; 256];

    for (state_idx, node) in nodes.iter().enumerate() {
        accepts_eos[state_idx] = node.all_ones && node.depth <= 7;
        for nibble in 0u8..16 {
            let mut cur = state_idx;
            let mut emitted_sym = 0u8;
            let mut flags = 0u8;
            for bit_pos in (0..4).rev() {
                let bit = ((nibble >> bit_pos) & 1) as usize;
                let edge = nodes[cur].children[bit];
                if edge < 0 {
                    let sym = (-edge - 1) as usize;
                    if sym == 256 {
                        flags = TRANS_ERROR;
                        cur = 0;
                        break;
                    }
                    // Shortest HPACK Huffman code is 5 bits, so a 4-bit nibble emits at most once.
                    debug_assert_eq!(flags & TRANS_EMIT, 0);
                    emitted_sym = sym as u8;
                    flags |= TRANS_EMIT;
                    cur = 0;
                } else {
                    cur = edge as usize;
                }
            }
            transitions[state_idx][nibble as usize] = NibbleTransition {
                next_state: cur as u16,
                sym: emitted_sym,
                flags,
            };
        }
    }

    HuffmanDfa {
        transitions,
        accepts_eos,
    }
}

/// Returns the encoded byte length of `input` under RFC 7541 Appendix B Huffman coding.
#[inline]
pub fn huffman_encoded_len(input: &[u8]) -> usize {
    let mut bits = 0usize;
    for &b in input {
        bits += HUFFMAN_TABLE[b as usize].1 as usize;
    }
    bits.div_ceil(8)
}

/// Encodes `input` into `dst` using RFC 7541 Appendix B Huffman coding with 1-bit EOS padding.
pub fn huffman_encode(input: &[u8], dst: &mut Vec<u8>) {
    let mut acc: u64 = 0;
    let mut bits: u8 = 0;
    for &b in input {
        let (code, len) = HUFFMAN_TABLE[b as usize];
        acc = (acc << len) | u64::from(code);
        bits += len;
        while bits >= 8 {
            bits -= 8;
            dst.push((acc >> bits) as u8);
        }
    }
    if bits > 0 {
        let pad = 8 - bits;
        let last = ((acc << pad) | ((1u64 << pad) - 1)) as u8;
        dst.push(last);
    }
}

/// Decodes an RFC 7541 Appendix B Huffman-encoded byte slice into `dst`, refusing invalid
/// padding, padding longer than 7 bits, truncated symbols, embedded EOS, or output exceeding
/// `max_output_len`.
pub fn huffman_decode(
    src: &[u8],
    dst: &mut Vec<u8>,
    max_output_len: usize,
) -> Result<(), HpackError> {
    let dfa = huffman_dfa();
    let mut state: usize = 0;
    for &byte in src {
        for nibble in [(byte >> 4) as usize, (byte & 0x0f) as usize] {
            let trans = dfa.transitions[state][nibble];
            if (trans.flags & TRANS_ERROR) != 0 {
                return Err(HpackError::InvalidHuffman);
            }
            if (trans.flags & TRANS_EMIT) != 0 {
                if dst.len() >= max_output_len {
                    return Err(HpackError::HeaderListTooLarge);
                }
                dst.push(trans.sym);
            }
            state = trans.next_state as usize;
        }
    }
    if !dfa.accepts_eos[state] {
        return Err(HpackError::InvalidHuffman);
    }
    Ok(())
}

// ============================================================================
// RFC 7541 Section 5.1 Variable-Length Integer Codec
// ============================================================================

/// Encodes an RFC 7541 variable-length integer with `prefix_bits` in `1..=8` and `prefix_mask`
/// containing the high bits of the first byte.
pub fn encode_int(prefix_mask: u8, prefix_bits: u8, value: u64, dst: &mut Vec<u8>) {
    debug_assert!((1..=8).contains(&prefix_bits));
    let max_prefix = ((1u16 << prefix_bits) - 1) as u64;
    if value < max_prefix {
        dst.push(prefix_mask | (value as u8));
        return;
    }
    dst.push(prefix_mask | (max_prefix as u8));
    let mut rem = value - max_prefix;
    while rem >= 128 {
        dst.push(((rem & 0x7f) as u8) | 0x80);
        rem >>= 7;
    }
    dst.push(rem as u8);
}

/// Decodes an RFC 7541 variable-length integer with `prefix_bits` in `1..=8`.
///
/// Returns `(value, bytes_consumed)` or [`HpackError::Truncated`] / [`HpackError::IntegerOverflow`].
pub fn decode_int(src: &[u8], prefix_bits: u8) -> Result<(u64, usize), HpackError> {
    debug_assert!((1..=8).contains(&prefix_bits));
    let Some(&first) = src.first() else {
        return Err(HpackError::Truncated);
    };
    let max_prefix = ((1u16 << prefix_bits) - 1) as u64;
    let initial = u64::from(first) & max_prefix;
    if initial < max_prefix {
        return Ok((initial, 1));
    }

    let mut value = initial;
    let mut shift: u32 = 0;
    let mut idx = 1usize;
    loop {
        let Some(&b) = src.get(idx) else {
            return Err(HpackError::Truncated);
        };
        idx += 1;
        let low = u64::from(b & 0x7f);
        if shift >= 64 || (shift == 63 && low > 1) {
            return Err(HpackError::IntegerOverflow);
        }
        let addend = low << shift;
        value = value
            .checked_add(addend)
            .ok_or(HpackError::IntegerOverflow)?;
        if (b & 0x80) == 0 {
            return Ok((value, idx));
        }
        shift += 7;
    }
}

// ============================================================================
// HPACK Errors, Dynamic Table, Decoder, and Encoder
// ============================================================================

/// Errors raised by HPACK decoding (`COMPRESSION_ERROR` or `ENHANCE_YOUR_CALM`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HpackError {
    /// Input ended unexpectedly mid-integer or mid-string.
    Truncated,
    /// Variable-length integer overflowed `u64`.
    IntegerOverflow,
    /// Invalid Huffman padding, padding > 7 bits, truncated symbol, or embedded EOS.
    InvalidHuffman,
    /// Header index was `0` or exceeded `61 + dynamic_table.len()`.
    InvalidIndex(usize),
    /// Dynamic table size update appeared after a header field representation.
    DynamicTableSizeUpdateNotAtStart,
    /// Dynamic table size update exceeded negotiated `SETTINGS_HEADER_TABLE_SIZE`.
    DynamicTableSizeExceedsLimit { requested: usize, max: usize },
    /// Decoded header block exceeded `max_header_list_bytes` or `max_header_count`.
    HeaderListTooLarge,
}

impl HpackError {
    /// Returns the RFC 9113 wire error code associated with this HPACK error.
    #[inline]
    pub const fn h2_error_code(self) -> H2ErrorCode {
        match self {
            Self::HeaderListTooLarge => H2ErrorCode::EnhanceYourCalm,
            _ => H2ErrorCode::CompressionError,
        }
    }
}

impl fmt::Display for HpackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for HpackError {}

/// Raw decoded HPACK header pair before RFC 9113 semantic validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHeader {
    pub name: Piece,
    pub value: Piece,
    /// `true` when decoded from Literal Header Field Never Indexed (`0x10`).
    pub never_indexed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DynamicEntry {
    name: Piece,
    value: Piece,
}

impl DynamicEntry {
    #[inline]
    fn hpack_size(&self) -> usize {
        self.name.len() + self.value.len() + HPACK_ENTRY_OVERHEAD
    }
}

/// Bounded RFC 7541 FIFO dynamic table backed by [`VecDeque`].
#[derive(Clone, Debug)]
struct DynamicTable {
    entries: VecDeque<DynamicEntry>,
    size_bytes: usize,
    max_size_bytes: usize,
}

impl DynamicTable {
    fn new(max_size_bytes: usize) -> Self {
        Self {
            entries: VecDeque::new(),
            size_bytes: 0,
            max_size_bytes,
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    fn size_bytes(&self) -> usize {
        self.size_bytes
    }

    #[inline]
    fn max_size_bytes(&self) -> usize {
        self.max_size_bytes
    }

    #[inline]
    fn get(&self, dynamic_index: usize) -> Option<&DynamicEntry> {
        self.entries.get(dynamic_index)
    }

    fn set_max_size(&mut self, new_max: usize) {
        self.max_size_bytes = new_max;
        while self.size_bytes > self.max_size_bytes {
            let Some(evicted) = self.entries.pop_back() else {
                break;
            };
            self.size_bytes -= evicted.hpack_size();
        }
    }

    fn insert(&mut self, name: Piece, value: Piece) {
        let entry_size = name.len() + value.len() + HPACK_ENTRY_OVERHEAD;
        if entry_size > self.max_size_bytes {
            self.entries.clear();
            self.size_bytes = 0;
            return;
        }
        while self.size_bytes + entry_size > self.max_size_bytes {
            let Some(evicted) = self.entries.pop_back() else {
                break;
            };
            self.size_bytes -= evicted.hpack_size();
        }
        self.entries.push_front(DynamicEntry { name, value });
        self.size_bytes += entry_size;
    }

    /// Searches for an exact `(name, value)` match or first name-only match in the dynamic table.
    ///
    /// Returns `(hpack_index, exact_value_match)` where `hpack_index >= 62`.
    fn find(&self, name: &[u8], value: &[u8]) -> Option<(usize, bool)> {
        let mut name_only: Option<usize> = None;
        for (i, entry) in self.entries.iter().enumerate() {
            if entry.name.as_slice() == name {
                let hpack_idx = STATIC_TABLE_LEN + 1 + i;
                if entry.value.as_slice() == value {
                    return Some((hpack_idx, true));
                }
                if name_only.is_none() {
                    name_only = Some(hpack_idx);
                }
            }
        }
        name_only.map(|idx| (idx, false))
    }
}

/// Stateful RFC 7541 HPACK decoder bounded by negotiated table size and header list limits.
#[derive(Debug)]
pub struct HpackDecoder {
    table: DynamicTable,
    protocol_max_table_size: usize,
    max_header_list_bytes: usize,
    max_header_count: usize,
    huff_scratch: Vec<u8>,
}

impl HpackDecoder {
    /// Creates a new decoder capped by `max_table_size_bytes`, `max_header_list_bytes`, and
    /// `max_header_count`.
    pub fn new(
        max_table_size_bytes: usize,
        max_header_list_bytes: usize,
        max_header_count: usize,
    ) -> Self {
        Self {
            table: DynamicTable::new(max_table_size_bytes),
            protocol_max_table_size: max_table_size_bytes,
            max_header_list_bytes,
            max_header_count,
            huff_scratch: Vec::new(),
        }
    }

    /// Updates the maximum permitted dynamic table size (from `SETTINGS_HEADER_TABLE_SIZE`),
    /// immediately evicting entries if the cap shrank.
    pub fn set_max_table_size(&mut self, new_max: usize) {
        self.protocol_max_table_size = new_max;
        if self.table.max_size_bytes() > new_max {
            self.table.set_max_size(new_max);
        }
    }

    /// Returns the current dynamic table byte occupancy.
    #[inline]
    pub fn dynamic_table_size(&self) -> usize {
        self.table.size_bytes()
    }

    /// Returns the current dynamic table entry count.
    #[inline]
    pub fn dynamic_table_len(&self) -> usize {
        self.table.len()
    }

    /// Returns the current active dynamic table maximum size.
    #[inline]
    pub fn dynamic_table_max_size(&self) -> usize {
        self.table.max_size_bytes()
    }

    /// Decodes a complete HPACK header block into `out`.
    pub fn decode(&mut self, block: &[u8], out: &mut Vec<RawHeader>) -> Result<(), HpackError> {
        let mut pos = 0usize;
        let mut allow_size_update = true;
        let mut header_list_bytes = 0usize;
        let mut header_count = 0usize;

        while pos < block.len() {
            let b = block[pos];
            if (b & 0x80) != 0 {
                // Indexed Header Field Representation (section 6.1)
                allow_size_update = false;
                let (idx_u64, used) = decode_int(&block[pos..], 7)?;
                pos += used;
                let idx = usize::try_from(idx_u64).map_err(|_| HpackError::IntegerOverflow)?;
                let (name, value) = self.resolve_index(idx)?;
                self.account_header(&name, &value, &mut header_list_bytes, &mut header_count)?;
                out.push(RawHeader {
                    name,
                    value,
                    never_indexed: false,
                });
            } else if (b & 0xc0) == 0x40 {
                // Literal Header Field with Incremental Indexing (section 6.2.1)
                allow_size_update = false;
                let (idx_u64, used) = decode_int(&block[pos..], 6)?;
                pos += used;
                let name = self.decode_name_from_index(block, &mut pos, idx_u64)?;
                let value = self.decode_string(block, &mut pos)?;
                self.account_header(&name, &value, &mut header_list_bytes, &mut header_count)?;
                self.table.insert(name.clone(), value.clone());
                out.push(RawHeader {
                    name,
                    value,
                    never_indexed: false,
                });
            } else if (b & 0xe0) == 0x20 {
                // Dynamic Table Size Update (section 6.3)
                if !allow_size_update {
                    return Err(HpackError::DynamicTableSizeUpdateNotAtStart);
                }
                let (new_size_u64, used) = decode_int(&block[pos..], 5)?;
                pos += used;
                let new_size =
                    usize::try_from(new_size_u64).map_err(|_| HpackError::IntegerOverflow)?;
                if new_size > self.protocol_max_table_size {
                    return Err(HpackError::DynamicTableSizeExceedsLimit {
                        requested: new_size,
                        max: self.protocol_max_table_size,
                    });
                }
                self.table.set_max_size(new_size);
            } else {
                // Literal Header Field without Indexing (0x00) or Never Indexed (0x10)
                allow_size_update = false;
                let never_indexed = (b & 0xf0) == 0x10;
                let (idx_u64, used) = decode_int(&block[pos..], 4)?;
                pos += used;
                let name = self.decode_name_from_index(block, &mut pos, idx_u64)?;
                let value = self.decode_string(block, &mut pos)?;
                self.account_header(&name, &value, &mut header_list_bytes, &mut header_count)?;
                out.push(RawHeader {
                    name,
                    value,
                    never_indexed,
                });
            }
        }
        Ok(())
    }

    fn account_header(
        &self,
        name: &Piece,
        value: &Piece,
        total_bytes: &mut usize,
        count: &mut usize,
    ) -> Result<(), HpackError> {
        *count += 1;
        if *count > self.max_header_count {
            return Err(HpackError::HeaderListTooLarge);
        }
        let field_bytes = name
            .len()
            .saturating_add(value.len())
            .saturating_add(HPACK_ENTRY_OVERHEAD);
        *total_bytes = total_bytes.saturating_add(field_bytes);
        if *total_bytes > self.max_header_list_bytes {
            return Err(HpackError::HeaderListTooLarge);
        }
        Ok(())
    }

    fn resolve_index(&self, idx: usize) -> Result<(Piece, Piece), HpackError> {
        if idx == 0 {
            return Err(HpackError::InvalidIndex(0));
        }
        if idx <= STATIC_TABLE_LEN {
            let (name, value) = STATIC_TABLE[idx - 1];
            return Ok((
                Piece::from_static(name.as_bytes()),
                Piece::from_static(value.as_bytes()),
            ));
        }
        let dyn_idx = idx - STATIC_TABLE_LEN - 1;
        let entry = self
            .table
            .get(dyn_idx)
            .ok_or(HpackError::InvalidIndex(idx))?;
        Ok((entry.name.clone(), entry.value.clone()))
    }

    fn decode_name_from_index(
        &mut self,
        block: &[u8],
        pos: &mut usize,
        idx_u64: u64,
    ) -> Result<Piece, HpackError> {
        if idx_u64 == 0 {
            return self.decode_string(block, pos);
        }
        let idx = usize::try_from(idx_u64).map_err(|_| HpackError::IntegerOverflow)?;
        let (name, _) = self.resolve_index(idx)?;
        Ok(name)
    }

    fn decode_string(&mut self, block: &[u8], pos: &mut usize) -> Result<Piece, HpackError> {
        let Some(&first) = block.get(*pos) else {
            return Err(HpackError::Truncated);
        };
        let is_huffman = (first & 0x80) != 0;
        let (len_u64, used) = decode_int(&block[*pos..], 7)?;
        *pos += used;
        let len = usize::try_from(len_u64).map_err(|_| HpackError::IntegerOverflow)?;
        let end = pos.checked_add(len).ok_or(HpackError::Truncated)?;
        if end > block.len() {
            return Err(HpackError::Truncated);
        }
        let slice = &block[*pos..end];
        *pos = end;

        if !is_huffman {
            if slice.len() > self.max_header_list_bytes {
                return Err(HpackError::HeaderListTooLarge);
            }
            return Ok(Piece::from(slice.to_vec()));
        }

        self.huff_scratch.clear();
        huffman_decode(slice, &mut self.huff_scratch, self.max_header_list_bytes)?;
        Ok(Piece::from(self.huff_scratch.clone()))
    }
}

/// Controls Huffman string encoding in [`HpackEncoder`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HuffmanMode {
    /// Use Huffman when it strictly shrinks the string (default).
    #[default]
    Auto,
    /// Always Huffman-encode literal strings.
    Always,
    /// Never Huffman-encode literal strings.
    Never,
}

/// Returns `true` when `name` is sensitive by RFC 9113 / HPACK best practices and must always be
/// encoded as Literal Header Field Never Indexed (`0x10`).
#[inline]
pub fn is_sensitive_header_name(name: &[u8]) -> bool {
    matches!(
        KnownHeader::from_lowercase_bytes(name),
        Some(k) if k.is_sensitive_by_default()
    )
}

/// Stateful RFC 7541 HPACK encoder with automatic never-indexed protection for sensitive headers.
#[derive(Debug)]
pub struct HpackEncoder {
    table: DynamicTable,
    local_cap_bytes: usize,
    huffman_mode: HuffmanMode,
    pending_min_size: Option<usize>,
    pending_final_size: Option<usize>,
    scratch: Vec<u8>,
}

impl HpackEncoder {
    /// Creates a new encoder with initial dynamic table capacity `min(initial_table_size, local_cap_bytes)`.
    pub fn new(initial_table_size: usize, local_cap_bytes: usize) -> Self {
        let cap = initial_table_size.min(local_cap_bytes);
        Self {
            table: DynamicTable::new(cap),
            local_cap_bytes,
            huffman_mode: HuffmanMode::Auto,
            pending_min_size: None,
            pending_final_size: None,
            scratch: Vec::with_capacity(512),
        }
    }

    /// Configures Huffman string encoding behavior.
    #[inline]
    pub fn set_huffman_mode(&mut self, mode: HuffmanMode) {
        self.huffman_mode = mode;
    }

    /// Records a peer `SETTINGS_HEADER_TABLE_SIZE` update (capped by `local_cap_bytes`) to emit
    /// dynamic table size update(s) at the start of the next encoded header block.
    pub fn update_max_table_size(&mut self, peer_max_table_size: usize) {
        let effective = peer_max_table_size.min(self.local_cap_bytes);
        self.table.set_max_size(effective);
        self.pending_min_size = Some(match self.pending_min_size {
            Some(prev) => prev.min(effective),
            None => effective,
        });
        self.pending_final_size = Some(effective);
    }

    /// Returns the current dynamic table byte occupancy.
    #[inline]
    pub fn dynamic_table_size(&self) -> usize {
        self.table.size_bytes()
    }

    /// Returns the current dynamic table entry count.
    #[inline]
    pub fn dynamic_table_len(&self) -> usize {
        self.table.len()
    }

    /// Encodes a validated [`RequestHead`] into an HPACK header block [`Piece`].
    pub fn encode_request(&mut self, head: &RequestHead) -> Piece {
        self.scratch.clear();
        self.emit_pending_size_updates();

        let method = head.method.as_str().as_bytes();
        self.encode_field_bytes(b":method", method, false);
        if head.method.as_str() != "CONNECT" {
            let scheme = head.scheme.unwrap_or(Scheme::Https).as_str().as_bytes();
            self.encode_field_bytes(b":scheme", scheme, false);
            let path = if head.target.is_empty() {
                b"/".as_slice()
            } else {
                head.target.as_slice()
            };
            self.encode_field_bytes(b":path", path, false);
        }
        if let Some(auth) = &head.authority {
            self.encode_field_bytes(b":authority", auth.as_str().as_bytes(), false);
        }
        self.encode_header_list_inner(&head.headers);
        self.finish_piece()
    }

    /// Encodes a validated [`ResponseHead`] into an HPACK header block [`Piece`].
    pub fn encode_response(&mut self, head: &ResponseHead) -> Piece {
        self.scratch.clear();
        self.emit_pending_size_updates();

        let status_buf = [
            b'0' + ((head.status / 100) % 10) as u8,
            b'0' + ((head.status / 10) % 10) as u8,
            b'0' + (head.status % 10) as u8,
        ];
        self.encode_field_bytes(b":status", &status_buf, false);
        self.encode_header_list_inner(&head.headers);
        self.finish_piece()
    }

    /// Encodes a trailer [`HeaderList`] (no pseudo-headers) into an HPACK header block [`Piece`].
    pub fn encode_trailers(&mut self, trailers: &HeaderList) -> Piece {
        self.scratch.clear();
        self.emit_pending_size_updates();
        self.encode_header_list_inner(trailers);
        self.finish_piece()
    }

    /// Encodes an arbitrary sequence of `(name, value, sensitive)` fields into an HPACK block.
    pub fn encode_raw<'a>(
        &mut self,
        fields: impl IntoIterator<Item = (&'a [u8], &'a [u8], bool)>,
    ) -> Piece {
        self.scratch.clear();
        self.emit_pending_size_updates();
        for (name, value, sensitive) in fields {
            self.encode_field_bytes(name, value, sensitive);
        }
        self.finish_piece()
    }

    fn emit_pending_size_updates(&mut self) {
        let Some(final_size) = self.pending_final_size.take() else {
            return;
        };
        if let Some(min_size) = self.pending_min_size.take()
            && min_size < final_size
        {
            encode_int(0x20, 5, min_size as u64, &mut self.scratch);
        }
        encode_int(0x20, 5, final_size as u64, &mut self.scratch);
    }

    fn encode_header_list_inner(&mut self, headers: &HeaderList) {
        for field in headers.iter() {
            let sensitive = field.value.is_sensitive()
                || matches!(field.name, HeaderName::Known(k) if k.is_sensitive_by_default());
            self.encode_field_bytes(field.name.as_bytes(), field.value.as_bytes(), sensitive);
        }
    }

    fn encode_field_bytes(&mut self, name: &[u8], value: &[u8], caller_sensitive: bool) {
        let sensitive = caller_sensitive || is_sensitive_header_name(name);

        let static_hit = lookup_static(name, value);
        if sensitive {
            // Sensitive headers ALWAYS use Literal Header Field Never Indexed (0x10) and are
            // NEVER inserted into the dynamic table.
            let name_index = static_hit
                .map(|(idx, _)| idx)
                .or_else(|| self.table.find(name, value).map(|(idx, _)| idx));
            match name_index {
                Some(idx) => encode_int(0x10, 4, idx as u64, &mut self.scratch),
                None => {
                    self.scratch.push(0x10);
                    self.encode_string(name);
                }
            }
            self.encode_string(value);
            return;
        }

        if let Some((idx, true)) = static_hit {
            encode_int(0x80, 7, idx as u64, &mut self.scratch);
            return;
        }

        let dyn_hit = self.table.find(name, value);
        if let Some((idx, true)) = dyn_hit {
            encode_int(0x80, 7, idx as u64, &mut self.scratch);
            return;
        }

        let name_index = static_hit
            .map(|(idx, _)| idx)
            .or_else(|| dyn_hit.map(|(idx, _)| idx));
        let entry_size = name.len() + value.len() + HPACK_ENTRY_OVERHEAD;
        let should_index = entry_size <= self.table.max_size_bytes();

        if should_index {
            match name_index {
                Some(idx) => encode_int(0x40, 6, idx as u64, &mut self.scratch),
                None => {
                    self.scratch.push(0x40);
                    self.encode_string(name);
                }
            }
            self.encode_string(value);
            self.table
                .insert(Piece::from(name.to_vec()), Piece::from(value.to_vec()));
        } else {
            match name_index {
                Some(idx) => encode_int(0x00, 4, idx as u64, &mut self.scratch),
                None => {
                    self.scratch.push(0x00);
                    self.encode_string(name);
                }
            }
            self.encode_string(value);
        }
    }

    fn encode_string(&mut self, bytes: &[u8]) {
        let use_huff = match self.huffman_mode {
            HuffmanMode::Auto => huffman_encoded_len(bytes) < bytes.len(),
            HuffmanMode::Always => true,
            HuffmanMode::Never => false,
        };
        if use_huff {
            let huff_len = huffman_encoded_len(bytes);
            encode_int(0x80, 7, huff_len as u64, &mut self.scratch);
            huffman_encode(bytes, &mut self.scratch);
        } else {
            encode_int(0x00, 7, bytes.len() as u64, &mut self.scratch);
            self.scratch.extend_from_slice(bytes);
        }
    }

    fn finish_piece(&mut self) -> Piece {
        let mut out = BytesMut::with_capacity(self.scratch.len());
        out.put_slice(&self.scratch);
        Piece::from_bytes(out.freeze())
    }
}

// ============================================================================
// RFC 9113 Section 8 Header and Pseudo-Header Validation
// ============================================================================

/// Validated HTTP/2 request head plus optional parsed `content-length`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedRequestHead {
    pub head: RequestHead,
    pub content_length: Option<u64>,
}

/// Validated HTTP/2 response head plus optional parsed `content-length`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedResponseHead {
    pub head: ResponseHead,
    pub content_length: Option<u64>,
}

/// Strict RFC 9113 section 8 header validation error (maps to `PROTOCOL_ERROR`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderValidationError {
    /// Header name was empty or contained invalid token bytes.
    InvalidHeaderName,
    /// Header name contained uppercase ASCII bytes (`A..=Z`).
    UppercaseHeaderName,
    /// Header value contained invalid bytes or leading/trailing whitespace.
    InvalidHeaderValue,
    /// Pseudo-header appeared after a regular header field.
    PseudoHeaderAfterRegular,
    /// Unknown or disallowed pseudo-header name.
    UnknownPseudoHeader,
    /// Duplicate pseudo-header field.
    DuplicatePseudoHeader,
    /// Required pseudo-header (`:method`, `:scheme`, `:path`, `:authority` for `CONNECT`, or
    /// `:status`) was missing.
    MissingPseudoHeader,
    /// Invalid `:method` token.
    InvalidMethod,
    /// Invalid or unsupported `:scheme`.
    InvalidScheme,
    /// Invalid or empty `:path` (or `:scheme`/`:path` present on `CONNECT`).
    InvalidPath,
    /// Invalid `:authority` or `host`, or mismatch between `:authority` and `host`.
    InvalidAuthority,
    /// Invalid `:status` code (must be 3 ASCII digits in `100..=599`).
    InvalidStatus,
    /// `101 Switching Protocols` is forbidden in HTTP/2 (RFC 9113 section 8.6).
    SwitchingProtocolsForbidden,
    /// Connection-specific header (`connection`, `keep-alive`, `proxy-connection`,
    /// `transfer-encoding`, `upgrade`, or `te` != `"trailers"`).
    ConnectionSpecificHeader,
    /// Malformed or conflicting `content-length` header.
    InvalidContentLength,
    /// Pseudo-header or forbidden header field inside trailers.
    ForbiddenTrailerHeader,
}

impl HeaderValidationError {
    /// Returns the RFC 9113 wire error code (`PROTOCOL_ERROR`).
    #[inline]
    pub const fn h2_error_code(self) -> H2ErrorCode {
        H2ErrorCode::ProtocolError
    }
}

impl fmt::Display for HeaderValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for HeaderValidationError {}

fn validate_raw_value(value: &[u8]) -> Result<(), HeaderValidationError> {
    if let (Some(&first), Some(&last)) = (value.first(), value.last())
        && (first == b' ' || first == b'\t' || last == b' ' || last == b'\t')
    {
        return Err(HeaderValidationError::InvalidHeaderValue);
    }
    if !value.iter().all(|&b| is_valid_header_value_byte(b)) {
        return Err(HeaderValidationError::InvalidHeaderValue);
    }
    Ok(())
}

fn validate_regular_name(name: &Piece) -> Result<HeaderName, HeaderValidationError> {
    let bytes = name.as_slice();
    if bytes.is_empty() {
        return Err(HeaderValidationError::InvalidHeaderName);
    }
    for &b in bytes {
        if b.is_ascii_uppercase() {
            return Err(HeaderValidationError::UppercaseHeaderName);
        }
        if !is_tchar(b) {
            return Err(HeaderValidationError::InvalidHeaderName);
        }
    }
    if let Some(known) = KnownHeader::from_lowercase_bytes(bytes) {
        return Ok(HeaderName::Known(known));
    }
    Ok(HeaderName::Custom(name.clone()))
}

fn check_connection_specific(
    name: &HeaderName,
    value: &[u8],
    allow_te_trailers: bool,
) -> Result<(), HeaderValidationError> {
    let HeaderName::Known(known) = name else {
        return Ok(());
    };
    match known {
        KnownHeader::Connection
        | KnownHeader::KeepAlive
        | KnownHeader::ProxyConnection
        | KnownHeader::TransferEncoding
        | KnownHeader::Upgrade => Err(HeaderValidationError::ConnectionSpecificHeader),
        KnownHeader::Te => {
            if allow_te_trailers && value == b"trailers" {
                Ok(())
            } else {
                Err(HeaderValidationError::ConnectionSpecificHeader)
            }
        }
        _ => Ok(()),
    }
}

fn parse_content_length_value(bytes: &[u8]) -> Result<u64, HeaderValidationError> {
    if bytes.is_empty() || !bytes.iter().all(u8::is_ascii_digit) {
        return Err(HeaderValidationError::InvalidContentLength);
    }
    let s = std::str::from_utf8(bytes).map_err(|_| HeaderValidationError::InvalidContentLength)?;
    s.parse::<u64>()
        .map_err(|_| HeaderValidationError::InvalidContentLength)
}

fn record_content_length(
    slot: &mut Option<u64>,
    value: &[u8],
) -> Result<(), HeaderValidationError> {
    let parsed = parse_content_length_value(value)?;
    match *slot {
        None => {
            *slot = Some(parsed);
            Ok(())
        }
        Some(prev) if prev == parsed => Ok(()),
        Some(_) => Err(HeaderValidationError::InvalidContentLength),
    }
}

/// Validates decoded request headers per RFC 9113 section 8.1-8.3 and builds a [`RequestHead`].
pub fn validate_request_headers(
    raw: &[RawHeader],
) -> Result<ValidatedRequestHead, HeaderValidationError> {
    let mut seen_regular = false;
    let mut method_raw: Option<Piece> = None;
    let mut scheme_raw: Option<Piece> = None;
    let mut authority_raw: Option<Piece> = None;
    let mut path_raw: Option<Piece> = None;
    let mut headers = HeaderList::with_capacity(raw.len());
    let mut content_length: Option<u64> = None;
    let mut host_header: Option<Authority> = None;

    for field in raw {
        let name_bytes = field.name.as_slice();
        if name_bytes.is_empty() {
            return Err(HeaderValidationError::InvalidHeaderName);
        }
        if name_bytes.iter().any(u8::is_ascii_uppercase) {
            return Err(HeaderValidationError::UppercaseHeaderName);
        }
        validate_raw_value(field.value.as_slice())?;

        if name_bytes[0] == b':' {
            if seen_regular {
                return Err(HeaderValidationError::PseudoHeaderAfterRegular);
            }
            match name_bytes {
                b":method" => {
                    if method_raw.is_some() {
                        return Err(HeaderValidationError::DuplicatePseudoHeader);
                    }
                    method_raw = Some(field.value.clone());
                }
                b":scheme" => {
                    if scheme_raw.is_some() {
                        return Err(HeaderValidationError::DuplicatePseudoHeader);
                    }
                    scheme_raw = Some(field.value.clone());
                }
                b":authority" => {
                    if authority_raw.is_some() {
                        return Err(HeaderValidationError::DuplicatePseudoHeader);
                    }
                    authority_raw = Some(field.value.clone());
                }
                b":path" => {
                    if path_raw.is_some() {
                        return Err(HeaderValidationError::DuplicatePseudoHeader);
                    }
                    path_raw = Some(field.value.clone());
                }
                _ => return Err(HeaderValidationError::UnknownPseudoHeader),
            }
            continue;
        }

        seen_regular = true;
        let name = validate_regular_name(&field.name)?;
        check_connection_specific(&name, field.value.as_slice(), true)?;
        if name == HeaderName::Known(KnownHeader::ContentLength) {
            record_content_length(&mut content_length, field.value.as_slice())?;
        } else if name == HeaderName::Known(KnownHeader::Host) {
            if host_header.is_some() {
                return Err(HeaderValidationError::InvalidAuthority);
            }
            let parsed_host = Authority::parse(field.value.clone())
                .map_err(|_| HeaderValidationError::InvalidAuthority)?;
            host_header = Some(parsed_host);
        }
        let mut hv = HeaderValue::from_piece(field.value.clone())
            .map_err(|_| HeaderValidationError::InvalidHeaderValue)?;
        if field.never_indexed
            || matches!(name, HeaderName::Known(k) if k.is_sensitive_by_default())
        {
            hv.set_sensitive(true);
        }
        headers.push_field(HeaderField { name, value: hv });
    }

    let method_piece = method_raw.ok_or(HeaderValidationError::MissingPseudoHeader)?;
    let method_bytes = method_piece.as_slice();
    if method_bytes.is_empty() || !method_bytes.iter().all(|&b| is_tchar(b)) {
        return Err(HeaderValidationError::InvalidMethod);
    }
    let method_str =
        std::str::from_utf8(method_bytes).map_err(|_| HeaderValidationError::InvalidMethod)?;
    let method = Method::from_token(method_str);

    let authority = match authority_raw {
        Some(raw_auth) => {
            let parsed =
                Authority::parse(raw_auth).map_err(|_| HeaderValidationError::InvalidAuthority)?;
            if let Some(ref host) = host_header
                && !parsed.as_str().eq_ignore_ascii_case(host.as_str())
            {
                return Err(HeaderValidationError::InvalidAuthority);
            }
            Some(parsed)
        }
        None => host_header,
    };

    let (scheme, target) = if method.as_str() == "CONNECT" {
        if scheme_raw.is_some() || path_raw.is_some() {
            return Err(HeaderValidationError::InvalidPath);
        }
        let auth = authority
            .as_ref()
            .ok_or(HeaderValidationError::MissingPseudoHeader)?;
        if auth.port().is_none() {
            return Err(HeaderValidationError::InvalidAuthority);
        }
        (None, Piece::default())
    } else {
        let scheme_piece = scheme_raw.ok_or(HeaderValidationError::MissingPseudoHeader)?;
        let scheme = Scheme::from_bytes_ignore_ascii_case(scheme_piece.as_slice())
            .ok_or(HeaderValidationError::InvalidScheme)?;
        let path_piece = path_raw.ok_or(HeaderValidationError::MissingPseudoHeader)?;
        let path_bytes = path_piece.as_slice();
        if path_bytes.is_empty() {
            return Err(HeaderValidationError::InvalidPath);
        }
        if !path_bytes
            .iter()
            .all(|&b| (0x21..=0x7e).contains(&b) && b != b'#')
        {
            return Err(HeaderValidationError::InvalidPath);
        }
        if path_bytes == b"*" {
            if method.as_str() != "OPTIONS" {
                return Err(HeaderValidationError::InvalidPath);
            }
        } else if path_bytes[0] != b'/' {
            return Err(HeaderValidationError::InvalidPath);
        }
        (Some(scheme), path_piece)
    };

    let mut head = RequestHead::new(method, target).with_version(Version::Http2);
    head.scheme = scheme;
    head.authority = authority;
    head.headers = headers;
    Ok(ValidatedRequestHead {
        head,
        content_length,
    })
}

/// Validates decoded response headers per RFC 9113 section 8.1-8.3 and builds a [`ResponseHead`].
pub fn validate_response_headers(
    raw: &[RawHeader],
) -> Result<ValidatedResponseHead, HeaderValidationError> {
    let mut seen_regular = false;
    let mut status_raw: Option<Piece> = None;
    let mut headers = HeaderList::with_capacity(raw.len());
    let mut content_length: Option<u64> = None;

    for field in raw {
        let name_bytes = field.name.as_slice();
        if name_bytes.is_empty() {
            return Err(HeaderValidationError::InvalidHeaderName);
        }
        if name_bytes.iter().any(u8::is_ascii_uppercase) {
            return Err(HeaderValidationError::UppercaseHeaderName);
        }
        validate_raw_value(field.value.as_slice())?;

        if name_bytes[0] == b':' {
            if seen_regular {
                return Err(HeaderValidationError::PseudoHeaderAfterRegular);
            }
            if name_bytes != b":status" {
                return Err(HeaderValidationError::UnknownPseudoHeader);
            }
            if status_raw.is_some() {
                return Err(HeaderValidationError::DuplicatePseudoHeader);
            }
            status_raw = Some(field.value.clone());
            continue;
        }

        seen_regular = true;
        let name = validate_regular_name(&field.name)?;
        check_connection_specific(&name, field.value.as_slice(), false)?;
        if name == HeaderName::Known(KnownHeader::ContentLength) {
            record_content_length(&mut content_length, field.value.as_slice())?;
        }
        let mut hv = HeaderValue::from_piece(field.value.clone())
            .map_err(|_| HeaderValidationError::InvalidHeaderValue)?;
        if field.never_indexed
            || matches!(name, HeaderName::Known(k) if k.is_sensitive_by_default())
        {
            hv.set_sensitive(true);
        }
        headers.push_field(HeaderField { name, value: hv });
    }

    let status_piece = status_raw.ok_or(HeaderValidationError::MissingPseudoHeader)?;
    let sb = status_piece.as_slice();
    if sb.len() != 3 || !sb.iter().all(u8::is_ascii_digit) {
        return Err(HeaderValidationError::InvalidStatus);
    }
    let status =
        u16::from(sb[0] - b'0') * 100 + u16::from(sb[1] - b'0') * 10 + u16::from(sb[2] - b'0');
    if !(100..=599).contains(&status) {
        return Err(HeaderValidationError::InvalidStatus);
    }
    if status == 101 {
        return Err(HeaderValidationError::SwitchingProtocolsForbidden);
    }

    let mut head = ResponseHead::new(status).with_version(Version::Http2);
    head.headers = headers;
    Ok(ValidatedResponseHead {
        head,
        content_length,
    })
}

/// Validates decoded HTTP/2 trailer fields per RFC 9113 section 8.1 and RFC 9110 section 6.5.1.
pub fn validate_trailers(raw: &[RawHeader]) -> Result<HeaderList, HeaderValidationError> {
    let mut trailers = HeaderList::with_capacity(raw.len());
    for field in raw {
        let name_bytes = field.name.as_slice();
        if name_bytes.is_empty() {
            return Err(HeaderValidationError::InvalidHeaderName);
        }
        if name_bytes[0] == b':' {
            return Err(HeaderValidationError::ForbiddenTrailerHeader);
        }
        if name_bytes.iter().any(u8::is_ascii_uppercase) {
            return Err(HeaderValidationError::UppercaseHeaderName);
        }
        validate_raw_value(field.value.as_slice())?;
        let name = validate_regular_name(&field.name)?;
        if is_forbidden_trailer_header(&name)
            || matches!(name, HeaderName::Known(KnownHeader::ProxyConnection))
        {
            return Err(HeaderValidationError::ForbiddenTrailerHeader);
        }
        let mut hv = HeaderValue::from_piece(field.value.clone())
            .map_err(|_| HeaderValidationError::InvalidHeaderValue)?;
        if field.never_indexed {
            hv.set_sensitive(true);
        }
        trailers.push_field(HeaderField { name, value: hv });
    }
    Ok(trailers)
}

#[cfg(test)]
mod tests {
    use crate::message::{
        Authority, HeaderField, HeaderList, HeaderName, HeaderValue, KnownHeader, Method,
        RequestHead, ResponseHead, Scheme, Version,
    };
    use crate::piece::Piece;

    use super::{
        DEFAULT_HEADER_TABLE_SIZE, HUFFMAN_TABLE, HeaderValidationError, HpackDecoder,
        HpackEncoder, HpackError, HuffmanMode, RawHeader, STATIC_TABLE, STATIC_TABLE_LEN,
        decode_int, encode_int, huffman_decode, huffman_encode, static_index_for_known,
        static_table_get, validate_request_headers, validate_response_headers, validate_trailers,
    };

    fn from_hex(hex: &str) -> Vec<u8> {
        let clean: Vec<u8> = hex.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
        assert_eq!(clean.len() % 2, 0);
        let mut out = Vec::with_capacity(clean.len() / 2);
        for pair in clean.as_chunks::<2>().0 {
            let s = std::str::from_utf8(pair).unwrap();
            out.push(u8::from_str_radix(s, 16).unwrap());
        }
        out
    }

    fn raw(name: &'static str, value: &'static str) -> RawHeader {
        RawHeader {
            name: Piece::from_static(name.as_bytes()),
            value: Piece::from_static(value.as_bytes()),
            never_indexed: false,
        }
    }

    #[test]
    fn huffman_table_satisfies_kraft_equality_and_canonical_order() {
        // Exact Kraft equality sum 2^(30 - len) == 2^30 proves completeness and zero length typos.
        let mut kraft: u64 = 0;
        for &(_, len) in &HUFFMAN_TABLE {
            assert!((5..=30).contains(&len));
            kraft += 1u64 << (30 - len);
        }
        assert_eq!(kraft, 1u64 << 30);

        // Verify strict canonical code assignment across all 257 symbols.
        let mut next_code: u32 = 0;
        let mut prev_len: u8 = 0;
        for bit_len in 5u8..=30 {
            let mut any_at_len = false;
            for &(code, len) in &HUFFMAN_TABLE {
                if len == bit_len {
                    if !any_at_len && prev_len > 0 {
                        next_code <<= bit_len - prev_len;
                    }
                    any_at_len = true;
                    assert_eq!(code, next_code, "canonical mismatch at len={bit_len}");
                    next_code += 1;
                    prev_len = bit_len;
                }
            }
        }
    }

    #[test]
    fn huffman_round_trips_all_256_bytes_and_refuses_malformed_inputs() {
        let all_bytes: Vec<u8> = (0u8..=255).collect();
        let mut encoded = Vec::new();
        huffman_encode(&all_bytes, &mut encoded);
        let mut decoded = Vec::new();
        huffman_decode(&encoded, &mut decoded, 1024).unwrap();
        assert_eq!(decoded, all_bytes);

        // Padding longer than 7 bits (extra 0xff byte appended after byte-aligned code).
        // 'a' (5 bits: 00011) + 'c' (5 bits: 00100) + 'e' (5 bits: 00101) + 'i' (5 bits: 00110)
        // + 'o' (5 bits: 00111) + 's' (5 bits: 01000) + 't' (5 bits: 01001) + '0' (5 bits: 00000)
        // = 40 bits = exact 5 bytes. Appending 0xff gives 8 bits of 1-padding -> must fail!
        let mut exact_5_bytes = Vec::new();
        huffman_encode(b"aceiost0", &mut exact_5_bytes);
        assert_eq!(exact_5_bytes.len(), 5);
        exact_5_bytes.push(0xff);
        decoded.clear();
        assert_eq!(
            huffman_decode(&exact_5_bytes, &mut decoded, 1024),
            Err(HpackError::InvalidHuffman)
        );

        // Padding bits not all 1s ('0' = 00000, valid pad is 111 -> 0x07; 0x06 has trailing 0).
        decoded.clear();
        assert_eq!(
            huffman_decode(&[0x06], &mut decoded, 1024),
            Err(HpackError::InvalidHuffman)
        );
        decoded.clear();
        huffman_decode(&[0x07], &mut decoded, 1024).unwrap();
        assert_eq!(decoded, b"0");

        // Embedded EOS (30 consecutive 1 bits: 0xff, 0xff, 0xff, 0xfc) -> must fail.
        decoded.clear();
        assert_eq!(
            huffman_decode(&[0xff, 0xff, 0xff, 0xfc], &mut decoded, 1024),
            Err(HpackError::InvalidHuffman)
        );

        // Truncated multi-byte symbol (first byte of a 13-bit code).
        decoded.clear();
        assert_eq!(
            huffman_decode(&[0xfe], &mut decoded, 1024),
            Err(HpackError::InvalidHuffman)
        );
    }

    #[test]
    fn static_table_and_known_header_reverse_index_match() {
        assert_eq!(STATIC_TABLE.len(), STATIC_TABLE_LEN);
        assert_eq!(static_table_get(0), None);
        assert_eq!(static_table_get(1), Some((":authority", "")));
        assert_eq!(static_table_get(61), Some(("www-authenticate", "")));
        assert_eq!(static_table_get(62), None);

        for idx in 15..=STATIC_TABLE_LEN {
            let (name, _) = STATIC_TABLE[idx - 1];
            let known = KnownHeader::from_lowercase_bytes(name.as_bytes())
                .expect("every regular HPACK static header must be in KnownHeader");
            assert_eq!(static_index_for_known(known), Some(idx));
        }
    }

    #[test]
    fn rfc_7541_appendix_c1_integer_examples_and_overflow_refusal() {
        // C.1.1: 10 with 5-bit prefix -> 0x0a
        let mut buf = Vec::new();
        encode_int(0x00, 5, 10, &mut buf);
        assert_eq!(buf, [0x0a]);
        assert_eq!(decode_int(&buf, 5), Ok((10, 1)));

        // C.1.2: 1337 with 5-bit prefix -> 0x1f 0x9a 0x0a
        buf.clear();
        encode_int(0x00, 5, 1337, &mut buf);
        assert_eq!(buf, [0x1f, 0x9a, 0x0a]);
        assert_eq!(decode_int(&buf, 5), Ok((1337, 3)));

        // C.1.3: 42 starting at octet boundary (8-bit prefix) -> 0x2a
        buf.clear();
        encode_int(0x00, 8, 42, &mut buf);
        assert_eq!(buf, [0x2a]);
        assert_eq!(decode_int(&buf, 8), Ok((42, 1)));

        // Overflow refusal (11 continuation bytes / > u64::MAX).
        let overflow = [
            0x1f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02,
        ];
        assert_eq!(decode_int(&overflow, 5), Err(HpackError::IntegerOverflow));
        assert_eq!(decode_int(&[0x1f, 0x80], 5), Err(HpackError::Truncated));
    }

    #[test]
    fn rfc_7541_appendix_c2_header_field_examples() {
        // C.2.1: Literal Header Field with Indexing -> custom-key: custom-header
        let mut dec = HpackDecoder::new(DEFAULT_HEADER_TABLE_SIZE, 64 * 1024, 128);
        let mut out = Vec::new();
        let c21 = from_hex("400a 6375 7374 6f6d 2d6b 6579 0d63 7573 746f 6d2d 6865 6164 6572");
        dec.decode(&c21, &mut out).unwrap();
        assert_eq!(out, vec![raw("custom-key", "custom-header")]);
        assert_eq!(dec.dynamic_table_len(), 1);
        assert_eq!(dec.dynamic_table_size(), 55);

        // C.2.2: Literal Header Field without Indexing -> :path: /sample/path
        out.clear();
        let c22 = from_hex("040c 2f73 616d 706c 652f 7061 7468");
        dec.decode(&c22, &mut out).unwrap();
        assert_eq!(out, vec![raw(":path", "/sample/path")]);
        assert_eq!(dec.dynamic_table_len(), 1);

        // C.2.3: Literal Header Field Never Indexed -> password: secret
        out.clear();
        let c23 = from_hex("1008 7061 7373 776f 7264 0673 6563 7265 74");
        dec.decode(&c23, &mut out).unwrap();
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].name.as_slice(), b"password");
        assert_eq!(out[0].value.as_slice(), b"secret");
        assert!(out[0].never_indexed);
        assert_eq!(dec.dynamic_table_len(), 1);

        // C.2.4: Indexed Header Field -> :method: GET
        out.clear();
        dec.decode(&[0x82], &mut out).unwrap();
        assert_eq!(out, vec![raw(":method", "GET")]);
    }

    #[test]
    fn rfc_7541_appendix_c3_and_c4_request_vectors_without_and_with_huffman() {
        // C.3 (Without Huffman)
        let mut dec = HpackDecoder::new(DEFAULT_HEADER_TABLE_SIZE, 64 * 1024, 128);
        let mut enc = HpackEncoder::new(DEFAULT_HEADER_TABLE_SIZE, DEFAULT_HEADER_TABLE_SIZE);
        enc.set_huffman_mode(HuffmanMode::Never);

        let c31_wire = from_hex("8286 8441 0f77 7777 2e65 7861 6d70 6c65 2e63 6f6d");
        let r1 = [
            (b":method".as_slice(), b"GET".as_slice(), false),
            (b":scheme".as_slice(), b"http".as_slice(), false),
            (b":path".as_slice(), b"/".as_slice(), false),
            (
                b":authority".as_slice(),
                b"www.example.com".as_slice(),
                false,
            ),
        ];
        assert_eq!(enc.encode_raw(r1).as_slice(), c31_wire.as_slice());
        let mut out = Vec::new();
        dec.decode(&c31_wire, &mut out).unwrap();
        assert_eq!(
            out,
            vec![
                raw(":method", "GET"),
                raw(":scheme", "http"),
                raw(":path", "/"),
                raw(":authority", "www.example.com"),
            ]
        );
        assert_eq!(dec.dynamic_table_size(), 57);

        let c32_wire = from_hex("8286 84be 5808 6e6f 2d63 6163 6865");
        let r2 = [
            (b":method".as_slice(), b"GET".as_slice(), false),
            (b":scheme".as_slice(), b"http".as_slice(), false),
            (b":path".as_slice(), b"/".as_slice(), false),
            (
                b":authority".as_slice(),
                b"www.example.com".as_slice(),
                false,
            ),
            (b"cache-control".as_slice(), b"no-cache".as_slice(), false),
        ];
        assert_eq!(enc.encode_raw(r2).as_slice(), c32_wire.as_slice());
        out.clear();
        dec.decode(&c32_wire, &mut out).unwrap();
        assert_eq!(out.len(), 5);
        assert_eq!(out[4], raw("cache-control", "no-cache"));
        assert_eq!(dec.dynamic_table_size(), 110);

        let c33_wire =
            from_hex("8287 85bf 400a 6375 7374 6f6d 2d6b 6579 0c63 7573 746f 6d2d 7661 6c75 65");
        let r3 = [
            (b":method".as_slice(), b"GET".as_slice(), false),
            (b":scheme".as_slice(), b"https".as_slice(), false),
            (b":path".as_slice(), b"/index.html".as_slice(), false),
            (
                b":authority".as_slice(),
                b"www.example.com".as_slice(),
                false,
            ),
            (b"custom-key".as_slice(), b"custom-value".as_slice(), false),
        ];
        assert_eq!(enc.encode_raw(r3).as_slice(), c33_wire.as_slice());
        out.clear();
        dec.decode(&c33_wire, &mut out).unwrap();
        assert_eq!(out[4], raw("custom-key", "custom-value"));
        assert_eq!(dec.dynamic_table_size(), 164);

        // C.4 (With Huffman)
        let mut hdec = HpackDecoder::new(DEFAULT_HEADER_TABLE_SIZE, 64 * 1024, 128);
        let mut henc = HpackEncoder::new(DEFAULT_HEADER_TABLE_SIZE, DEFAULT_HEADER_TABLE_SIZE);
        henc.set_huffman_mode(HuffmanMode::Always);

        let c41_wire = from_hex("8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff");
        assert_eq!(henc.encode_raw(r1).as_slice(), c41_wire.as_slice());
        out.clear();
        hdec.decode(&c41_wire, &mut out).unwrap();
        assert_eq!(out[3], raw(":authority", "www.example.com"));

        let c42_wire = from_hex("8286 84be 5886 a8eb 1064 9cbf");
        assert_eq!(henc.encode_raw(r2).as_slice(), c42_wire.as_slice());
        out.clear();
        hdec.decode(&c42_wire, &mut out).unwrap();
        assert_eq!(out[4], raw("cache-control", "no-cache"));

        let c43_wire = from_hex("8287 85bf 4088 25a8 49e9 5ba9 7d7f 8925 a849 e95b b8e8 b4bf");
        assert_eq!(henc.encode_raw(r3).as_slice(), c43_wire.as_slice());
        out.clear();
        hdec.decode(&c43_wire, &mut out).unwrap();
        assert_eq!(out[4], raw("custom-key", "custom-value"));
        assert_eq!(hdec.dynamic_table_size(), 164);
    }

    #[test]
    fn rfc_7541_appendix_c5_and_c6_response_vectors_with_eviction() {
        // C.5: 256-byte dynamic table without Huffman (tests FIFO eviction across 3 responses).
        let mut dec = HpackDecoder::new(256, 64 * 1024, 128);
        let mut out = Vec::new();

        let c51 = from_hex(
            "4803 3330 3258 0770 7269 7661 7465 611d \
             4d6f 6e2c 2032 3120 4f63 7420 3230 3133 \
             2032 303a 3133 3a32 3120 474d 546e 1768 \
             7474 7073 3a2f 2f77 7777 2e65 7861 6d70 \
             6c65 2e63 6f6d",
        );
        dec.decode(&c51, &mut out).unwrap();
        assert_eq!(
            out,
            vec![
                raw(":status", "302"),
                raw("cache-control", "private"),
                raw("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
                raw("location", "https://www.example.com"),
            ]
        );
        assert_eq!(dec.dynamic_table_size(), 222);

        let c52 = from_hex("4803 3330 37c1 c0bf");
        out.clear();
        dec.decode(&c52, &mut out).unwrap();
        assert_eq!(out[0], raw(":status", "307"));
        assert_eq!(out[1], raw("cache-control", "private"));
        assert_eq!(out[2], raw("date", "Mon, 21 Oct 2013 20:13:21 GMT"));
        assert_eq!(out[3], raw("location", "https://www.example.com"));
        assert_eq!(dec.dynamic_table_size(), 222);

        let c53 = from_hex(
            "88c1 611d 4d6f 6e2c 2032 3120 4f63 7420 \
             3230 3133 2032 303a 3133 3a32 3220 474d \
             54c0 5a04 677a 6970 7738 666f 6f3d 4153 \
             444a 4b48 514b 425a 584f 5157 454f 5049 \
             5541 5851 5745 4f49 553b 206d 6178 2d61 \
             6765 3d33 3630 303b 2076 6572 7369 6f6e \
             3d31",
        );
        out.clear();
        dec.decode(&c53, &mut out).unwrap();
        assert_eq!(out[0], raw(":status", "200"));
        assert_eq!(out[1], raw("cache-control", "private"));
        assert_eq!(out[2], raw("date", "Mon, 21 Oct 2013 20:13:22 GMT"));
        assert_eq!(out[3], raw("location", "https://www.example.com"));
        assert_eq!(out[4], raw("content-encoding", "gzip"));
        assert_eq!(
            out[5],
            raw(
                "set-cookie",
                "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
            )
        );
        assert_eq!(dec.dynamic_table_size(), 215);

        // C.6: Same sequence with Huffman coding.
        let mut hdec = HpackDecoder::new(256, 64 * 1024, 128);
        let c61 = from_hex(
            "4882 6402 5885 aec3 771a 4b61 96d0 7abe \
             9410 54d4 44a8 2005 9504 0b81 66e0 82a6 \
             2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 \
             e9ae 82ae 43d3",
        );
        out.clear();
        hdec.decode(&c61, &mut out).unwrap();
        assert_eq!(out[0], raw(":status", "302"));
        assert_eq!(out[3], raw("location", "https://www.example.com"));
        assert_eq!(hdec.dynamic_table_size(), 222);

        let c62 = from_hex("4883 640e ffc1 c0bf");
        out.clear();
        hdec.decode(&c62, &mut out).unwrap();
        assert_eq!(out[0], raw(":status", "307"));
        assert_eq!(hdec.dynamic_table_size(), 222);

        let c63 = from_hex(
            "88c1 6196 d07a be94 1054 d444 a820 0595 \
             040b 8166 e084 a62d 1bff c05a 839b d9ab \
             77ad 94e7 821d d7f2 e6c7 b335 dfdf cd5b \
             3960 d5af 2708 7f36 72c1 ab27 0fb5 291f \
             9587 3160 65c0 03ed 4ee5 b106 3d50 07",
        );
        out.clear();
        hdec.decode(&c63, &mut out).unwrap();
        assert_eq!(out[4], raw("content-encoding", "gzip"));
        assert_eq!(
            out[5],
            raw(
                "set-cookie",
                "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
            )
        );
        assert_eq!(hdec.dynamic_table_size(), 215);
    }

    #[test]
    fn dynamic_table_size_updates_enforced_only_at_start_and_within_limit() {
        let mut dec = HpackDecoder::new(256, 64 * 1024, 128);
        let mut out = Vec::new();
        // Size update 128 at start followed by :method: GET -> OK.
        let mut wire = Vec::new();
        encode_int(0x20, 5, 128, &mut wire);
        wire.push(0x82);
        dec.decode(&wire, &mut out).unwrap();
        assert_eq!(dec.dynamic_table_max_size(), 128);

        // Mid-block size update after :method: GET -> CompressionError.
        out.clear();
        let mid_block = [0x82, 0x20];
        assert_eq!(
            dec.decode(&mid_block, &mut out),
            Err(HpackError::DynamicTableSizeUpdateNotAtStart)
        );

        // Exceeding negotiated limit (257 > 256) -> CompressionError.
        let mut over = Vec::new();
        encode_int(0x20, 5, 257, &mut over);
        assert_eq!(
            dec.decode(&over, &mut out),
            Err(HpackError::DynamicTableSizeExceedsLimit {
                requested: 257,
                max: 256,
            })
        );

        // Encoder emits min-then-final size update when resized twice between blocks.
        let mut enc = HpackEncoder::new(4096, 4096);
        enc.update_max_table_size(64);
        enc.update_max_table_size(256);
        let encoded = enc.encode_raw([(b":method".as_slice(), b"GET".as_slice(), false)]);
        let mut peer_dec = HpackDecoder::new(4096, 64 * 1024, 128);
        out.clear();
        peer_dec.decode(encoded.as_slice(), &mut out).unwrap();
        assert_eq!(peer_dec.dynamic_table_max_size(), 256);
        assert_eq!(out, vec![raw(":method", "GET")]);
    }

    #[test]
    fn sensitive_headers_always_encode_as_never_indexed_0x10_on_wire() {
        let mut enc = HpackEncoder::new(4096, 4096);
        enc.set_huffman_mode(HuffmanMode::Never);

        let mut list = HeaderList::new();
        list.push(
            KnownHeader::Authorization,
            HeaderValue::from_static("Bearer topsecret").unwrap(),
        );
        list.push(
            KnownHeader::ProxyAuthorization,
            HeaderValue::from_static("Basic abc").unwrap(),
        );
        list.push(
            KnownHeader::Cookie,
            HeaderValue::from_static("sid=123").unwrap(),
        );
        list.push(
            KnownHeader::SetCookie,
            HeaderValue::from_static("sid=456").unwrap(),
        );
        list.push(
            HeaderName::from_static("x-api-key").unwrap(),
            HeaderValue::from_static("custom-secret")
                .unwrap()
                .with_sensitive(true),
        );

        let wire = enc.encode_trailers(&list);
        assert_eq!(enc.dynamic_table_len(), 0);
        // First byte must have 0x10 never-indexed prefix (high nibble == 0x1).
        assert_eq!(wire.as_slice()[0] & 0xf0, 0x10);

        let mut dec = HpackDecoder::new(4096, 64 * 1024, 128);
        let mut decoded = Vec::new();
        dec.decode(wire.as_slice(), &mut decoded).unwrap();
        assert_eq!(decoded.len(), 5);
        for hdr in &decoded {
            assert!(
                hdr.never_indexed,
                "header {} must be never_indexed",
                std::str::from_utf8(hdr.name.as_slice()).unwrap()
            );
        }
        assert_eq!(dec.dynamic_table_len(), 0);
    }

    #[test]
    fn rfc_9113_section_8_request_response_and_trailer_validation() {
        // Valid request with te: trailers and matching identical content-length.
        let valid_req = vec![
            raw(":method", "POST"),
            raw(":scheme", "https"),
            raw(":authority", "api.example.com:8443"),
            raw(":path", "/v1/items"),
            raw("te", "trailers"),
            raw("content-length", "42"),
            raw("content-length", "42"),
            raw("x-trace", "abc"),
        ];
        let parsed = validate_request_headers(&valid_req).unwrap();
        assert_eq!(parsed.head.version, Version::Http2);
        assert_eq!(parsed.head.method, Method::Post);
        assert_eq!(parsed.head.scheme, Some(Scheme::Https));
        assert_eq!(
            parsed.head.authority,
            Some(Authority::parse_static("api.example.com:8443").unwrap())
        );
        assert_eq!(parsed.head.target.as_slice(), b"/v1/items");
        assert_eq!(parsed.content_length, Some(42));

        // Valid OPTIONS * and CONNECT.
        let opt = vec![
            raw(":method", "OPTIONS"),
            raw(":scheme", "https"),
            raw(":path", "*"),
        ];
        assert!(validate_request_headers(&opt).is_ok());
        let conn = vec![
            raw(":method", "CONNECT"),
            raw(":authority", "proxy.example.com:443"),
        ];
        assert!(validate_request_headers(&conn).is_ok());

        // CONNECT with :scheme or :path -> refused.
        let bad_conn = vec![
            raw(":method", "CONNECT"),
            raw(":scheme", "https"),
            raw(":authority", "proxy.example.com:443"),
        ];
        assert_eq!(
            validate_request_headers(&bad_conn),
            Err(HeaderValidationError::InvalidPath)
        );

        // Uppercase header name -> refused.
        let upper = vec![
            raw(":method", "GET"),
            raw(":scheme", "https"),
            raw(":path", "/"),
            raw("X-Upper", "1"),
        ];
        assert_eq!(
            validate_request_headers(&upper),
            Err(HeaderValidationError::UppercaseHeaderName)
        );

        // Misordered pseudo-header -> refused.
        let misordered = vec![
            raw(":method", "GET"),
            raw("x-early", "1"),
            raw(":scheme", "https"),
            raw(":path", "/"),
        ];
        assert_eq!(
            validate_request_headers(&misordered),
            Err(HeaderValidationError::PseudoHeaderAfterRegular)
        );

        // Duplicate pseudo-header -> refused.
        let dup_pseudo = vec![
            raw(":method", "GET"),
            raw(":method", "POST"),
            raw(":scheme", "https"),
            raw(":path", "/"),
        ];
        assert_eq!(
            validate_request_headers(&dup_pseudo),
            Err(HeaderValidationError::DuplicatePseudoHeader)
        );

        // Unknown pseudo-header -> refused.
        let unknown_pseudo = vec![
            raw(":method", "GET"),
            raw(":scheme", "https"),
            raw(":path", "/"),
            raw(":status", "200"),
        ];
        assert_eq!(
            validate_request_headers(&unknown_pseudo),
            Err(HeaderValidationError::UnknownPseudoHeader)
        );

        // Empty :path -> refused.
        let empty_path = vec![
            raw(":method", "GET"),
            raw(":scheme", "https"),
            raw(":path", ""),
        ];
        assert_eq!(
            validate_request_headers(&empty_path),
            Err(HeaderValidationError::InvalidPath)
        );

        // Connection-specific headers and te != trailers -> refused.
        for (bad_name, bad_val) in [
            ("connection", "keep-alive"),
            ("keep-alive", "timeout=5"),
            ("proxy-connection", "keep-alive"),
            ("transfer-encoding", "chunked"),
            ("upgrade", "h2c"),
            ("te", "gzip"),
            ("te", "trailers, deflate"),
        ] {
            let bad = vec![
                raw(":method", "GET"),
                raw(":scheme", "https"),
                raw(":path", "/"),
                raw(bad_name, bad_val),
            ];
            assert_eq!(
                validate_request_headers(&bad),
                Err(HeaderValidationError::ConnectionSpecificHeader),
                "header {bad_name}: {bad_val}"
            );
        }

        // Conflicting content-length -> refused.
        let bad_cl = vec![
            raw(":method", "POST"),
            raw(":scheme", "https"),
            raw(":path", "/"),
            raw("content-length", "10"),
            raw("content-length", "20"),
        ];
        assert_eq!(
            validate_request_headers(&bad_cl),
            Err(HeaderValidationError::InvalidContentLength)
        );

        // Response 101 Switching Protocols -> refused.
        let r101 = vec![raw(":status", "101")];
        assert_eq!(
            validate_response_headers(&r101),
            Err(HeaderValidationError::SwitchingProtocolsForbidden)
        );

        // Valid response + round-trip via HpackEncoder.
        let mut resp = ResponseHead::new(200).with_version(Version::Http2);
        resp.headers.push_field(HeaderField::new(
            KnownHeader::ContentType,
            HeaderValue::from_static("text/plain").unwrap(),
        ));
        let mut enc = HpackEncoder::new(4096, 4096);
        let mut dec = HpackDecoder::new(4096, 64 * 1024, 128);
        let wire = enc.encode_response(&resp);
        let mut raw_out = Vec::new();
        dec.decode(wire.as_slice(), &mut raw_out).unwrap();
        let validated = validate_response_headers(&raw_out).unwrap();
        assert_eq!(validated.head, resp);

        // Request encode/decode round-trip.
        let mut req = RequestHead::new(Method::Get, Piece::from_static(b"/hello"))
            .with_version(Version::Http2)
            .with_scheme(Scheme::Https)
            .with_authority(Authority::parse_static("example.com").unwrap());
        req.headers.push(
            KnownHeader::UserAgent,
            HeaderValue::from_static("euhedral-test").unwrap(),
        );
        let req_wire = enc.encode_request(&req);
        raw_out.clear();
        dec.decode(req_wire.as_slice(), &mut raw_out).unwrap();
        let validated_req = validate_request_headers(&raw_out).unwrap();
        assert_eq!(validated_req.head, req);

        // Trailers: valid custom trailer passes; pseudo-header and forbidden trailers rejected.
        assert!(validate_trailers(&[raw("grpc-status", "0")]).is_ok());
        assert_eq!(
            validate_trailers(&[raw(":status", "200")]),
            Err(HeaderValidationError::ForbiddenTrailerHeader)
        );
        for forbidden in [
            "content-length",
            "transfer-encoding",
            "host",
            "authorization",
            "cookie",
        ] {
            assert_eq!(
                validate_trailers(&[raw(forbidden, "1")]),
                Err(HeaderValidationError::ForbiddenTrailerHeader)
            );
        }
    }

    #[test]
    fn hpack_decoder_rejects_invalid_index_truncation_and_header_list_limit() {
        let mut dec = HpackDecoder::new(4096, 100, 4);
        let mut out = Vec::new();
        // Index 0 is forbidden (0x80).
        assert_eq!(
            dec.decode(&[0x80], &mut out),
            Err(HpackError::InvalidIndex(0))
        );
        // Index 62 when dynamic table is empty -> InvalidIndex(62).
        assert_eq!(
            dec.decode(&[0x80 | 62], &mut out),
            Err(HpackError::InvalidIndex(62))
        );
        // Truncated literal string.
        assert_eq!(
            dec.decode(&[0x00, 0x05, b'a', b'b'], &mut out),
            Err(HpackError::Truncated)
        );
        // Header list byte budget exceeded (3 static headers exceed 100 bytes with 32 B overhead each).
        assert_eq!(
            dec.decode(&[0x82, 0x86, 0x84], &mut out),
            Err(HpackError::HeaderListTooLarge)
        );
    }
}
