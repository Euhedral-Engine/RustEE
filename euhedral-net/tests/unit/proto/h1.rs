use bytes::BytesMut;

use crate::message::{
    Authority, ConnectionMode, HeaderList, HeaderName, HeaderValue, KnownHeader, Method,
    RequestHead, ResponseHead, Version, WriteError,
};
use crate::piece::{Piece, PieceChain};
use crate::proto::TlsCloseKind;

use super::{
    ChunkedDecoder, ChunkedProgress, H1ClientConn, H1ConnError, H1Limits, H1LimitsError,
    H1ParseError, H1RequestEvent, H1RequestParser, H1ResponseEvent, H1ResponseParser, H1ServerConn,
    RequestBodyFraming, ResponseBodyFraming, TrailerPolicy, encode_chunk,
    encode_final_chunk_and_trailers, encode_request_chunked_head, encode_request_fixed,
    encode_response_chunked_head, encode_response_fixed,
};

#[derive(Debug, PartialEq, Eq)]
struct ParsedReq {
    head: RequestHead,
    framing: RequestBodyFraming,
    expect_continue: bool,
    keep_alive: bool,
    body: Vec<u8>,
    trailers: Option<HeaderList>,
}

#[derive(Debug, PartialEq, Eq)]
enum ParsedRespItem {
    Interim(ResponseHead),
    Final {
        head: ResponseHead,
        framing: ResponseBodyFraming,
        keep_alive: bool,
        body: Vec<u8>,
        trailers: Option<HeaderList>,
    },
}

fn run_requests(
    limits: H1Limits,
    wire: &[u8],
    chunk_size: usize,
) -> (Vec<ParsedReq>, Option<(H1ParseError, u64)>) {
    let mut parser = H1RequestParser::new(limits).expect("valid limits");
    let mut out = Vec::new();
    let mut cur: Option<ParsedReq> = None;

    for slice in wire.chunks(chunk_size) {
        let mut piece = Piece::from(slice.to_vec());
        while !piece.is_empty() {
            match parser.feed(&piece) {
                Ok((used, ev)) => {
                    assert!(used <= piece.len());
                    let _ = piece.split_to(used);
                    match ev {
                        H1RequestEvent::NeedMore => {
                            assert!(piece.is_empty());
                        }
                        H1RequestEvent::Head {
                            head,
                            framing,
                            expect_continue,
                            keep_alive,
                            end_stream,
                        } => {
                            let req = ParsedReq {
                                head,
                                framing,
                                expect_continue,
                                keep_alive,
                                body: Vec::new(),
                                trailers: None,
                            };
                            if end_stream {
                                out.push(req);
                            } else {
                                cur = Some(req);
                            }
                        }
                        H1RequestEvent::BodyPiece {
                            piece: p,
                            end_stream,
                        } => {
                            let req = cur.as_mut().expect("head before body");
                            req.body.extend_from_slice(p.as_slice());
                            if end_stream {
                                out.push(cur.take().unwrap());
                            }
                        }
                        H1RequestEvent::Complete { trailers } => {
                            let mut req = cur.take().expect("head before complete");
                            req.trailers = trailers;
                            out.push(req);
                        }
                    }
                }
                Err(err) => return (out, Some((err, parser.consumed_wire_bytes()))),
            }
        }
    }
    (out, None)
}

fn run_responses(
    limits: H1Limits,
    is_head: bool,
    wire: &[u8],
    chunk_size: usize,
    eof: Option<TlsCloseKind>,
) -> (Vec<ParsedRespItem>, Option<(H1ParseError, u64)>) {
    let mut parser = H1ResponseParser::new(limits).expect("valid limits");
    parser.set_response_to_head(is_head);
    let mut out = Vec::new();
    let mut cur: Option<(ResponseHead, ResponseBodyFraming, bool, Vec<u8>)> = None;

    for slice in wire.chunks(chunk_size) {
        let mut piece = Piece::from(slice.to_vec());
        while !piece.is_empty() {
            match parser.feed(&piece) {
                Ok((used, ev)) => {
                    assert!(used <= piece.len());
                    let _ = piece.split_to(used);
                    match ev {
                        H1ResponseEvent::NeedMore => assert!(piece.is_empty()),
                        H1ResponseEvent::InterimHead(h) => out.push(ParsedRespItem::Interim(h)),
                        H1ResponseEvent::Head {
                            head,
                            framing,
                            keep_alive,
                            end_stream,
                        } => {
                            if end_stream {
                                out.push(ParsedRespItem::Final {
                                    head,
                                    framing,
                                    keep_alive,
                                    body: Vec::new(),
                                    trailers: None,
                                });
                            } else {
                                cur = Some((head, framing, keep_alive, Vec::new()));
                            }
                        }
                        H1ResponseEvent::BodyPiece {
                            piece: p,
                            end_stream,
                        } => {
                            let entry = cur.as_mut().expect("head before body");
                            entry.3.extend_from_slice(p.as_slice());
                            if end_stream {
                                let (head, framing, keep_alive, body) = cur.take().unwrap();
                                out.push(ParsedRespItem::Final {
                                    head,
                                    framing,
                                    keep_alive,
                                    body,
                                    trailers: None,
                                });
                            }
                        }
                        H1ResponseEvent::Complete { trailers } => {
                            let (head, framing, keep_alive, body) = cur.take().unwrap();
                            out.push(ParsedRespItem::Final {
                                head,
                                framing,
                                keep_alive,
                                body,
                                trailers,
                            });
                        }
                    }
                }
                Err(err) => return (out, Some((err, parser.consumed_wire_bytes()))),
            }
        }
    }
    if let Some(kind) = eof {
        match parser.eof(kind) {
            Ok(H1ResponseEvent::Complete { trailers }) => {
                let (head, framing, keep_alive, body) = cur.take().unwrap();
                out.push(ParsedRespItem::Final {
                    head,
                    framing,
                    keep_alive,
                    body,
                    trailers,
                });
            }
            Ok(_) => {}
            Err(err) => return (out, Some((err, parser.consumed_wire_bytes()))),
        }
    }
    (out, None)
}

fn assert_request_split_invariance(
    limits: H1Limits,
    wire: &[u8],
) -> (Vec<ParsedReq>, Option<(H1ParseError, u64)>) {
    let baseline = run_requests(limits, wire, wire.len().max(1));
    for split in [1usize, 7, 31, 127] {
        let actual = run_requests(limits, wire, split);
        assert_eq!(
            actual, baseline,
            "split invariance violated for chunk_size={split}"
        );
    }
    baseline
}

fn assert_response_split_invariance(
    limits: H1Limits,
    is_head: bool,
    wire: &[u8],
    eof: Option<TlsCloseKind>,
) -> (Vec<ParsedRespItem>, Option<(H1ParseError, u64)>) {
    let baseline = run_responses(limits, is_head, wire, wire.len().max(1), eof);
    for split in [1usize, 7, 31, 127] {
        let actual = run_responses(limits, is_head, wire, split, eof);
        assert_eq!(
            actual, baseline,
            "response split invariance violated for chunk_size={split}"
        );
    }
    baseline
}

#[test]
fn limits_validation_rejects_invalid_configurations() {
    let mut bad = H1Limits {
        max_chunk_hex_digits: 0,
        ..H1Limits::default()
    };
    assert_eq!(bad.validate(), Err(H1LimitsError::InvalidChunkHexDigits(0)));
    bad.max_chunk_hex_digits = 17;
    assert_eq!(
        bad.validate(),
        Err(H1LimitsError::InvalidChunkHexDigits(17))
    );

    let zero_start = H1Limits {
        max_start_line_bytes: 0,
        ..H1Limits::default()
    };
    assert_eq!(
        zero_start.validate(),
        Err(H1LimitsError::ZeroStartLineLimit)
    );
}

#[test]
fn split_invariance_covers_pipelined_fixed_chunked_extensions_and_trailers() {
    let limits = H1Limits {
        max_chunk_ext_bytes: 32,
        trailer_policy: TrailerPolicy::Accept {
            max_bytes: 256,
            max_headers: 8,
        },
        ..H1Limits::default()
    };
    let wire = concat!(
        "\r\n\r\n",
        "GET /one HTTP/1.1\r\nHost: example.com\r\n\r\n",
        "POST /two HTTP/1.1\r\nHost: example.com\r\nContent-Length: 5\r\nContent-Length: 5\r\nExpect: 100-continue\r\n\r\nhello",
        "POST /three HTTP/1.1\r\nHost: example.com\r\nTransfer-Encoding: \tchunked\r\n\r\n",
        "5;ext=\"a\\\"b\";flag\r\nworld\r\n",
        "1\r\n!\r\n",
        "0\r\nX-Checksum: abc123\r\n\r\n"
    )
    .as_bytes();

    let (reqs, err) = assert_request_split_invariance(limits, wire);
    assert_eq!(err, None);
    assert_eq!(reqs.len(), 3);
    assert_eq!(reqs[0].head.target.as_slice(), b"/one");
    assert_eq!(reqs[0].framing, RequestBodyFraming::None);
    assert_eq!(reqs[1].body, b"hello");
    assert!(reqs[1].expect_continue);
    assert_eq!(reqs[2].body, b"world!");
    assert_eq!(reqs[2].framing, RequestBodyFraming::Chunked);
    let trailers = reqs[2].trailers.as_ref().expect("accepted trailers");
    assert_eq!(
        trailers.get_str("x-checksum").map(HeaderValue::as_str),
        Some("abc123")
    );
}

#[test]
fn request_smuggling_and_rfc9112_corpus_is_split_invariant() {
    let cases: &[(&[u8], H1ParseError, u16)] = &[
        // TE + CL smuggling
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 4\r\n\r\n",
            H1ParseError::TransferEncodingWithContentLength,
            400,
        ),
        // Conflicting dual CL
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\nContent-Length: 5\r\n\r\n",
            H1ParseError::ConflictingContentLength,
            400,
        ),
        // Bad transfer codings
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, cow\r\n\r\n",
            H1ParseError::BadTransferEncoding,
            400,
        ),
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, chunked\r\n\r\n",
            H1ParseError::BadTransferEncoding,
            400,
        ),
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n",
            H1ParseError::BadTransferEncoding,
            400,
        ),
        // HTTP/1.0 Transfer-Encoding forbidden
        (
            b"POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n",
            H1ParseError::BadTransferEncoding,
            400,
        ),
        // Bare LF in headers and chunk sizes
        (
            b"GET / HTTP/1.1\r\nHost: a\n\r\n",
            H1ParseError::BadLineEnding,
            400,
        ),
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\nhello\r\n0\r\n\r\n",
            H1ParseError::BadLineEnding,
            400,
        ),
        // Interior CR
        (
            b"GET / HTTP/1.1\r\nHost: a\rb\r\n\r\n",
            H1ParseError::BadLineEnding,
            400,
        ),
        // Obsolete folding and space before colon
        (
            b"GET / HTTP/1.1\r\nHost: a\r\n folded: 1\r\n\r\n",
            H1ParseError::ObsoleteFolding,
            400,
        ),
        (
            b"GET / HTTP/1.1\r\nHost : a\r\n\r\n",
            H1ParseError::SpaceBeforeColon,
            400,
        ),
        // 17-digit hex chunk size (including leading zeros)
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n00000000000000001\r\na\r\n0\r\n\r\n",
            H1ParseError::BadChunkSize,
            400,
        ),
        // u64::MAX + 1 hex chunk size (17 digits)
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n10000000000000000\r\n",
            H1ParseError::BadChunkSize,
            400,
        ),
        // BWS / sign around hex chunk size
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n+5\r\nhello\r\n0\r\n\r\n",
            H1ParseError::BadChunkSize,
            400,
        ),
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5 \r\nhello\r\n0\r\n\r\n",
            H1ParseError::BadChunkSize,
            400,
        ),
        // Default max_chunk_ext_bytes == 0 refuses extensions
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;a=1\r\nhello\r\n0\r\n\r\n",
            H1ParseError::ChunkExtensionRefused,
            400,
        ),
        // Default TrailerPolicy::Refuse rejects trailers
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nEvil: 1\r\n\r\n",
            H1ParseError::TrailersRefused,
            400,
        ),
        // Missing CRLF after chunk payload
        (
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhelloX\n0\r\n\r\n",
            H1ParseError::BadChunkFraming,
            400,
        ),
        // Unsupported version -> 505
        (
            b"GET / HTTP/1.2\r\nHost: a\r\n\r\n",
            H1ParseError::UnsupportedVersion,
            505,
        ),
    ];

    for &(wire, expected_err, expected_status) in cases {
        let (_, err) = assert_request_split_invariance(H1Limits::default(), wire);
        let (actual_err, _) = err.expect("expected parse error");
        assert_eq!(
            actual_err,
            expected_err,
            "wire={:?}",
            String::from_utf8_lossy(wire)
        );
        assert_eq!(actual_err.status(), Some(expected_status));
    }

    // allow_chunked_requests = false -> 411 LengthRequired
    let no_chunked = H1Limits {
        allow_chunked_requests: false,
        ..H1Limits::default()
    };
    let (_, err) = assert_request_split_invariance(
        no_chunked,
        b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
    );
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::LengthRequired));
    assert_eq!(H1ParseError::LengthRequired.status(), Some(411));
}

#[test]
fn forbidden_trailers_are_rejected_under_both_ignore_and_accept_policies() {
    let forbidden = [
        "Transfer-Encoding",
        "Content-Length",
        "Host",
        "Connection",
        "Keep-Alive",
        "TE",
        "Trailer",
        "Upgrade",
        "Authorization",
        "Proxy-Authorization",
        "Cookie",
        "Set-Cookie",
        "Expect",
        "Range",
        "Content-Range",
        "Cache-Control",
        "Max-Forwards",
    ];

    for policy in [
        TrailerPolicy::Ignore {
            max_bytes: 512,
            max_headers: 16,
        },
        TrailerPolicy::Accept {
            max_bytes: 512,
            max_headers: 16,
        },
    ] {
        let limits = H1Limits {
            trailer_policy: policy,
            ..H1Limits::default()
        };
        // Valid non-forbidden trailer succeeds under Ignore (dropped) and Accept (delivered).
        let ok_wire = b"0\r\nX-Good: ok\r\n\r\n";
        let mut dec = ChunkedDecoder::new(limits).unwrap();
        let piece = Piece::from_static(ok_wire);
        let (used, progress) = dec.feed(&piece).expect("valid trailer");
        assert_eq!(used, ok_wire.len());
        match (policy, progress) {
            (TrailerPolicy::Ignore { .. }, ChunkedProgress::Complete { trailers }) => {
                assert!(trailers.is_none());
            }
            (TrailerPolicy::Accept { .. }, ChunkedProgress::Complete { trailers }) => {
                let list = trailers.expect("delivered");
                assert_eq!(list.get_str("x-good").map(HeaderValue::as_str), Some("ok"));
            }
            other => panic!("unexpected outcome: {other:?}"),
        }

        // Every forbidden trailer is rejected unconditionally.
        for name in forbidden {
            let wire = format!(
                "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n{name}: val\r\n\r\n"
            );
            let (_, err) = assert_request_split_invariance(limits, wire.as_bytes());
            assert_eq!(
                err.map(|(e, _)| e),
                Some(H1ParseError::ForbiddenTrailerHeader),
                "forbidden trailer {name} must fail under {policy:?}"
            );
        }
    }
}

#[test]
fn response_parser_handles_interim_bounds_unsolicited_101_and_tls_read_to_close() {
    let limits = H1Limits {
        max_interim_responses: 2,
        ..H1Limits::default()
    };
    let wire = concat!(
        "HTTP/1.1 100 Continue\r\n\r\n",
        "HTTP/1.1 103 Early Hints\r\nLink: </a.css>; rel=preload\r\n\r\n",
        "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\ndone"
    )
    .as_bytes();
    let (items, err) = assert_response_split_invariance(limits, false, wire, None);
    assert_eq!(err, None);
    assert_eq!(items.len(), 3);
    assert!(matches!(&items[0], ParsedRespItem::Interim(h) if h.status == 100));
    assert!(matches!(&items[1], ParsedRespItem::Interim(h) if h.status == 103));
    assert!(
        matches!(&items[2], ParsedRespItem::Final { head, body, .. } if head.status == 200 && body == b"done")
    );

    // 3rd interim exceeds max_interim_responses = 2.
    let too_many = concat!(
        "HTTP/1.1 100 Continue\r\n\r\n",
        "HTTP/1.1 102 Processing\r\n\r\n",
        "HTTP/1.1 103 Early Hints\r\n\r\n"
    )
    .as_bytes();
    let (_, err) = assert_response_split_invariance(limits, false, too_many, None);
    assert_eq!(
        err.map(|(e, _)| e),
        Some(H1ParseError::TooManyInterimResponses)
    );

    // Unsolicited 101 Switching Protocols is refused.
    let (_, err) = assert_response_split_invariance(
        limits,
        false,
        b"HTTP/1.1 101 Switching Protocols\r\n\r\n",
        None,
    );
    assert_eq!(
        err.map(|(e, _)| e),
        Some(H1ParseError::UnexpectedSwitchingProtocols)
    );

    // Read-to-close over TLS: CloseNotify completes cleanly, RawEof fails with TlsTruncated.
    let rtc = b"HTTP/1.1 200 OK\r\nConnection: close\r\n\r\nstreamed-until-eof";
    let (items, err) =
        assert_response_split_invariance(limits, false, rtc, Some(TlsCloseKind::CloseNotify));
    assert_eq!(err, None);
    assert_eq!(items.len(), 1);
    assert!(matches!(
        &items[0],
        ParsedRespItem::Final {
            framing: ResponseBodyFraming::ReadToClose,
            keep_alive: false,
            body,
            ..
        } if body == b"streamed-until-eof"
    ));

    let (_, err) = assert_response_split_invariance(limits, false, rtc, Some(TlsCloseKind::RawEof));
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::TlsTruncated));
}

#[test]
fn chunked_decoder_slices_pieces_zero_copy() {
    let mut dec = ChunkedDecoder::new(H1Limits::default()).unwrap();
    let wire = Piece::from(b"5\r\nhello\r\n0\r\n\r\n".to_vec());
    let expected_ptr = wire.as_slice()[3..8].as_ptr().addr();

    let (used, progress) = dec.feed(&wire).expect("chunk 1");
    let slice = match progress {
        ChunkedProgress::Piece(p) => p,
        other => panic!("expected Piece, got {other:?}"),
    };
    assert_eq!(slice.as_slice(), b"hello");
    assert_eq!(
        slice.as_slice().as_ptr().addr(),
        expected_ptr,
        "ChunkData must slice input Piece with zero byte copy"
    );
    let rest = wire.slice(used..);
    let (used2, progress2) = dec.feed(&rest).expect("complete");
    assert_eq!(used2, rest.len());
    assert_eq!(progress2, ChunkedProgress::Complete { trailers: None });
}

#[test]
fn vectored_encoder_round_trips_fixed_chunked_and_trailers_across_splits() {
    let mut scratch = BytesMut::with_capacity(256);
    let mut out = PieceChain::empty();

    // 1. Fixed request with zero-copy body piece.
    let mut req_head = RequestHead::new(Method::Post, Piece::from_static(b"/upload"))
        .with_authority(Authority::parse_static("api.example.com:8443").unwrap());
    req_head.headers.push(
        KnownHeader::ContentType,
        HeaderValue::from_static("text/plain").unwrap(),
    );
    let payload = Piece::from_static(b"zero-copy-body");
    let payload_addr = payload.as_slice().as_ptr().addr();
    encode_request_fixed(
        &req_head,
        PieceChain::single(payload),
        ConnectionMode::Unspecified,
        &mut scratch,
        &mut out,
    )
    .expect("encode fixed request");
    assert_eq!(
        out.iter().nth(1).unwrap().as_slice().as_ptr().addr(),
        payload_addr,
        "encode_request_fixed must not copy body Piece bytes"
    );

    let mut wire = Vec::new();
    for p in out.iter() {
        wire.extend_from_slice(p.as_slice());
    }
    let (reqs, err) = assert_request_split_invariance(H1Limits::default(), &wire);
    assert_eq!(err, None);
    assert_eq!(reqs.len(), 1);
    assert_eq!(
        reqs[0].head.authority.as_ref().unwrap().as_str(),
        "api.example.com:8443"
    );
    assert_eq!(reqs[0].body, b"zero-copy-body");

    // 2. Chunked request + trailers round-trip.
    out.clear();
    encode_request_chunked_head(
        &req_head,
        ConnectionMode::Unspecified,
        &mut scratch,
        &mut out,
    )
    .expect("encode chunked head");
    let mut body_chain = PieceChain::empty();
    body_chain.push(Piece::from_static(b"part-one-"));
    body_chain.push(Piece::from_static(b"part-two"));
    encode_chunk(body_chain, &mut scratch, &mut out);
    let mut trailers = HeaderList::new();
    trailers.push(
        HeaderName::from_static("x-digest").unwrap(),
        HeaderValue::from_static("sha256=deadbeef").unwrap(),
    );
    encode_final_chunk_and_trailers(Some(&trailers), &mut scratch, &mut out)
        .expect("encode trailers");

    wire.clear();
    for p in out.iter() {
        wire.extend_from_slice(p.as_slice());
    }
    let limits = H1Limits {
        trailer_policy: TrailerPolicy::Accept {
            max_bytes: 256,
            max_headers: 8,
        },
        ..H1Limits::default()
    };
    let (reqs, err) = assert_request_split_invariance(limits, &wire);
    assert_eq!(err, None);
    assert_eq!(reqs.len(), 1);
    assert_eq!(reqs[0].body, b"part-one-part-two");
    assert_eq!(
        reqs[0]
            .trailers
            .as_ref()
            .unwrap()
            .get_str("x-digest")
            .map(HeaderValue::as_str),
        Some("sha256=deadbeef")
    );

    // 3. Chunked response + HEAD response suppression + forbidden trailer refusal.
    out.clear();
    let resp_head = ResponseHead::new(200);
    encode_response_chunked_head(
        &resp_head,
        ConnectionMode::Unspecified,
        &mut scratch,
        &mut out,
    )
    .expect("chunked resp head");
    encode_chunk(
        PieceChain::single(Piece::from_static(b"abc")),
        &mut scratch,
        &mut out,
    );
    encode_final_chunk_and_trailers(None, &mut scratch, &mut out).expect("final chunk");
    wire.clear();
    for p in out.iter() {
        wire.extend_from_slice(p.as_slice());
    }
    let (resps, err) = assert_response_split_invariance(H1Limits::default(), false, &wire, None);
    assert_eq!(err, None);
    assert!(matches!(
        &resps[0],
        ParsedRespItem::Final {
            framing: ResponseBodyFraming::Chunked,
            body,
            ..
        } if body == b"abc"
    ));

    // Reserved header refusal leaves output untouched.
    out.clear();
    let mut bad_resp = ResponseHead::new(200);
    bad_resp.headers.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("1").unwrap(),
    );
    assert_eq!(
        encode_response_fixed(
            &bad_resp,
            PieceChain::empty(),
            false,
            ConnectionMode::Unspecified,
            &mut scratch,
            &mut out,
        ),
        Err(WriteError::ReservedHeader)
    );
    assert!(out.is_empty());

    let mut bad_trailers = HeaderList::new();
    bad_trailers.push(KnownHeader::Host, HeaderValue::from_static("evil").unwrap());
    assert_eq!(
        encode_final_chunk_and_trailers(Some(&bad_trailers), &mut scratch, &mut out),
        Err(H1ParseError::ForbiddenTrailerHeader)
    );
    assert!(out.is_empty());
}

#[test]
fn h1_client_and_server_conn_track_keep_alive_and_clean_idle() {
    let mut client = H1ClientConn::new(H1Limits::default()).unwrap();
    let mut server = H1ServerConn::new(H1Limits::default()).unwrap();

    let req_head = RequestHead::new(Method::Get, Piece::from_static(b"/ping"))
        .with_authority(Authority::parse_static("localhost").unwrap())
        .with_version(Version::Http11);
    let mut to_server = PieceChain::empty();
    client
        .start_request_fixed(
            &req_head,
            PieceChain::empty(),
            ConnectionMode::Unspecified,
            &mut to_server,
        )
        .expect("start request");
    assert!(!client.is_clean_idle(true));

    let mut req_bytes = Vec::new();
    for p in to_server.iter() {
        req_bytes.extend_from_slice(p.as_slice());
    }
    let (_, ev) = server.feed(&Piece::from(req_bytes)).expect("server parse");
    assert!(matches!(
        ev,
        H1RequestEvent::Head {
            end_stream: true,
            keep_alive: true,
            ..
        }
    ));
    assert!(server.should_keep_alive());

    let mut to_client = PieceChain::empty();
    server
        .encode_response(
            &ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"pong")),
            &mut to_client,
        )
        .expect("encode response");
    assert!(server.is_idle());

    let mut resp_bytes = Vec::new();
    for p in to_client.iter() {
        resp_bytes.extend_from_slice(p.as_slice());
    }
    let mut resp_piece = Piece::from(resp_bytes);
    while !resp_piece.is_empty() {
        let (used, _) = client.feed_response(&resp_piece).expect("client parse");
        let _ = resp_piece.split_to(used);
    }
    assert!(client.is_clean_idle(true));
    assert!(
        !client.is_clean_idle(false),
        "unread trailing bytes must disallow pooling"
    );
}

#[test]
fn over_limit_sections_fail_before_buffering_past_limits_across_all_splits() {
    let tight = H1Limits {
        max_leading_empty_lines: 2,
        max_start_line_bytes: 20,
        max_header_bytes: 24,
        max_headers: 2,
        max_body_bytes: 5,
        max_chunk_ext_bytes: 4,
        trailer_policy: TrailerPolicy::Accept {
            max_bytes: 16,
            max_headers: 1,
        },
        ..H1Limits::default()
    };

    // 3 leading empty lines > 2 -> 400
    let (_, err) =
        assert_request_split_invariance(tight, b"\r\n\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n");
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::BadRequestLine));

    // Start line 21 bytes > 20 -> 414
    let (_, err) =
        assert_request_split_invariance(tight, b"GET /12345 HTTP/1.1\r\nHost: a\r\n\r\n");
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::RequestLineTooLong));
    assert_eq!(H1ParseError::RequestLineTooLong.status(), Some(414));

    // Header bytes > 24 -> 431
    let (_, err) = assert_request_split_invariance(
        tight,
        b"GET / HTTP/1.1\r\nHost: a\r\nX-Long-Header: 123456\r\n\r\n",
    );
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::HeadersTooLarge));
    assert_eq!(H1ParseError::HeadersTooLarge.status(), Some(431));

    // Header count 3 > 2 -> 431
    let (_, err) = assert_request_split_invariance(
        tight,
        b"GET / HTTP/1.1\r\nHost: a\r\nA: 1\r\nB: 2\r\n\r\n",
    );
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::TooManyHeaders));

    // Cumulative chunked body 3 + 3 = 6 > 5 fails right after second chunk-size CRLF -> 413
    let (_, err) = assert_request_split_invariance(
        tight,
        b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n3\r\ndef\r\n0\r\n\r\n",
    );
    let tight_chunked = H1Limits {
        max_header_bytes: 128,
        max_headers: 8,
        ..tight
    };
    let (_, err_body) = assert_request_split_invariance(
        tight_chunked,
        b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n3\r\ndef\r\n0\r\n\r\n",
    );
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::HeadersTooLarge));
    assert_eq!(err_body.map(|(e, _)| e), Some(H1ParseError::BodyTooLarge));
    assert_eq!(H1ParseError::BodyTooLarge.status(), Some(413));

    // Chunk extension > 4 bytes -> 400
    let (_, err) = assert_request_split_invariance(
        tight_chunked,
        b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n1;abcd\r\na\r\n0\r\n\r\n",
    );
    assert_eq!(
        err.map(|(e, _)| e),
        Some(H1ParseError::ChunkExtensionRefused)
    );

    // Trailers > 16 bytes -> 431
    let (_, err) = assert_request_split_invariance(
        tight_chunked,
        b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX-Very-Long-Trailer: 1\r\n\r\n",
    );
    assert_eq!(err.map(|(e, _)| e), Some(H1ParseError::TrailersTooLarge));
    assert_eq!(H1ParseError::TrailersTooLarge.status(), Some(431));
}

#[test]
fn target_authority_wins_over_host_and_head_error_reply_suppresses_body() {
    let wire = b"GET http://target.example:8080/p HTTP/1.1\r\nHost: other.example\r\n\r\n";
    let (reqs, err) = assert_request_split_invariance(H1Limits::default(), wire);
    assert_eq!(err, None);
    assert_eq!(reqs.len(), 1);
    assert_eq!(
        reqs[0].head.authority.as_ref().map(Authority::as_str),
        Some("target.example:8080")
    );

    // HEAD request + ErrorReply with body -> records Content-Length, omits body, forces close.
    let mut server = H1ServerConn::new(H1Limits::default()).unwrap();
    let (_, ev) = server
        .feed(&Piece::from_static(b"HEAD /x HTTP/1.1\r\nHost: a\r\n\r\n"))
        .expect("HEAD parsed");
    assert!(matches!(ev, H1RequestEvent::Head { .. }));

    let reply = crate::error::ErrorReply {
        status: 404,
        headers: HeaderList::new(),
        body: PieceChain::single(Piece::from_static(b"not found")),
    };
    let mut out = PieceChain::empty();
    server
        .encode_error_reply(&reply, true, &mut out)
        .expect("encode error reply");
    assert!(!server.should_keep_alive());
    let mut bytes = Vec::new();
    for p in out.iter() {
        bytes.extend_from_slice(p.as_slice());
    }
    let s = String::from_utf8(bytes).expect("valid utf8");
    assert!(s.contains("HTTP/1.1 404 Not Found\r\n"));
    assert!(s.contains("content-length: 9\r\n"));
    assert!(s.contains("connection: close\r\n"));
    assert!(
        s.ends_with("\r\n\r\n"),
        "HEAD error reply must omit body bytes"
    );
}

#[test]
fn encoders_preserve_non_empty_scratch_prefix_across_all_six_functions() {
    let mut scratch = BytesMut::from(&b"KEEPME"[..]);
    let mut out = PieceChain::empty();
    let req_head = RequestHead::new(Method::Post, Piece::from_static(b"/p"))
        .with_authority(Authority::parse_static("example.com").unwrap());
    let resp_head = ResponseHead::new(200);

    encode_request_fixed(
        &req_head,
        PieceChain::single(Piece::from_static(b"hi")),
        ConnectionMode::Unspecified,
        &mut scratch,
        &mut out,
    )
    .unwrap();
    assert_eq!(scratch.as_ref(), b"KEEPME");
    assert!(
        out.iter()
            .next()
            .unwrap()
            .as_slice()
            .starts_with(b"POST /p HTTP/1.1\r\n")
    );

    out.clear();
    encode_request_chunked_head(
        &req_head,
        ConnectionMode::Unspecified,
        &mut scratch,
        &mut out,
    )
    .unwrap();
    assert_eq!(scratch.as_ref(), b"KEEPME");
    assert!(
        out.iter()
            .next()
            .unwrap()
            .as_slice()
            .starts_with(b"POST /p HTTP/1.1\r\n")
    );

    out.clear();
    encode_response_fixed(
        &resp_head,
        PieceChain::single(Piece::from_static(b"ok")),
        false,
        ConnectionMode::Unspecified,
        &mut scratch,
        &mut out,
    )
    .unwrap();
    assert_eq!(scratch.as_ref(), b"KEEPME");
    assert!(
        out.iter()
            .next()
            .unwrap()
            .as_slice()
            .starts_with(b"HTTP/1.1 200 OK\r\n")
    );

    out.clear();
    encode_response_chunked_head(
        &resp_head,
        ConnectionMode::Unspecified,
        &mut scratch,
        &mut out,
    )
    .unwrap();
    assert_eq!(scratch.as_ref(), b"KEEPME");
    assert!(
        out.iter()
            .next()
            .unwrap()
            .as_slice()
            .starts_with(b"HTTP/1.1 200 OK\r\n")
    );

    out.clear();
    encode_chunk(
        PieceChain::single(Piece::from_static(b"abc")),
        &mut scratch,
        &mut out,
    );
    assert_eq!(scratch.as_ref(), b"KEEPME");
    assert_eq!(out.iter().next().unwrap().as_slice(), b"3\r\n");

    out.clear();
    let mut trailers = HeaderList::new();
    trailers.push(
        HeaderName::from_static("x-t").unwrap(),
        HeaderValue::from_static("1").unwrap(),
    );
    encode_final_chunk_and_trailers(Some(&trailers), &mut scratch, &mut out).unwrap();
    assert_eq!(scratch.as_ref(), b"KEEPME");
    assert_eq!(
        out.iter().next().unwrap().as_slice(),
        b"0\r\nx-t: 1\r\n\r\n"
    );
}

#[test]
fn read_to_close_body_limit_overflow_is_split_invariant() {
    let limits = H1Limits {
        max_body_bytes: 5,
        ..H1Limits::default()
    };
    let wire = b"HTTP/1.1 200 OK\r\nConnection: close\r\n\r\nabcdefgh";
    let head_len = b"HTTP/1.1 200 OK\r\nConnection: close\r\n\r\n".len() as u64;

    let (_, err) = assert_response_split_invariance(limits, false, wire, None);
    assert_eq!(err, Some((H1ParseError::BodyTooLarge, head_len + 5)));
}

#[test]
fn h1_server_and_client_conn_enforce_http10_chunked_interim_and_inflight_guards() {
    // 1. H1ServerConn rejects chunked response on HTTP/1.0.
    let mut server = H1ServerConn::new(H1Limits::default()).unwrap();
    let (_, _) = server
        .feed(&Piece::from_static(b"GET / HTTP/1.0\r\n\r\n"))
        .unwrap();
    let mut out = PieceChain::empty();
    assert_eq!(
        server.encode_chunked_response_head(&ResponseHead::new(200), &mut out),
        Err(H1ConnError::ChunkedNotAllowedOnHttp10)
    );
    assert!(out.is_empty());

    // 2. H1ServerConn keeps active_request and HEAD state across interim 1xx responses.
    let mut server_head = H1ServerConn::new(H1Limits::default()).unwrap();
    let (_, _) = server_head
        .feed(&Piece::from_static(b"HEAD /r HTTP/1.1\r\nHost: a\r\n\r\n"))
        .unwrap();
    server_head
        .encode_response(&ResponseHead::new(103), PieceChain::empty(), &mut out)
        .unwrap();
    assert!(
        !server_head.is_idle(),
        "interim 1xx must not clear active_request"
    );
    out.clear();
    server_head
        .encode_response(
            &ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"secret-body")),
            &mut out,
        )
        .unwrap();
    assert!(server_head.is_idle());
    let mut final_bytes = Vec::new();
    for p in out.iter() {
        final_bytes.extend_from_slice(p.as_slice());
    }
    assert!(
        final_bytes.ends_with(b"\r\n\r\n"),
        "HEAD body suppression must survive interim 1xx"
    );

    // 3. H1ClientConn rejects concurrent in-flight, closed, and tainted requests.
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/"))
        .with_authority(Authority::parse_static("localhost").unwrap());
    let mut client = H1ClientConn::new(H1Limits::default()).unwrap();
    out.clear();
    client
        .start_request_fixed(&req, PieceChain::empty(), ConnectionMode::Close, &mut out)
        .unwrap();
    assert_eq!(
        client.start_request_fixed(
            &req,
            PieceChain::empty(),
            ConnectionMode::Unspecified,
            &mut out
        ),
        Err(H1ConnError::RequestAlreadyInFlight)
    );
    // Complete the Connection: close exchange -> next request must be refused as closed.
    let (_, _) = client
        .feed_response(&Piece::from_static(
            b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
        ))
        .unwrap();
    assert_eq!(
        client.start_request_fixed(
            &req,
            PieceChain::empty(),
            ConnectionMode::Unspecified,
            &mut out
        ),
        Err(H1ConnError::ConnectionClosed)
    );

    let mut tainted_client = H1ClientConn::new(H1Limits::default()).unwrap();
    tainted_client.mark_tainted();
    assert_eq!(
        tainted_client.start_request_chunked(&req, ConnectionMode::Unspecified, &mut out),
        Err(H1ConnError::ConnectionTainted)
    );

    // 4. H1ResponseParser resets response_to_head after one final response.
    let mut rp = H1ResponseParser::new(H1Limits::default()).unwrap();
    rp.set_response_to_head(true);
    let wire = concat!(
        "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n",
        "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nbody"
    );
    let mut rest = Piece::from_static(wire.as_bytes());
    let (u1, ev1) = rp.feed(&rest).unwrap();
    let _ = rest.split_to(u1);
    assert!(matches!(
        ev1,
        H1ResponseEvent::Head {
            framing: ResponseBodyFraming::None,
            end_stream: true,
            ..
        }
    ));
    let (u2, ev2) = rp.feed(&rest).unwrap();
    let _ = rest.split_to(u2);
    assert!(matches!(
        ev2,
        H1ResponseEvent::Head {
            framing: ResponseBodyFraming::Fixed(4),
            end_stream: false,
            ..
        }
    ));
    let (u3, ev3) = rp.feed(&rest).unwrap();
    assert_eq!(u3, 4);
    assert!(matches!(
        ev3,
        H1ResponseEvent::BodyPiece { piece, end_stream: true } if piece.as_slice() == b"body"
    ));
}

#[test]
fn final_response_close_ends_fixed_and_chunked_http11_exchanges() {
    for chunked in [false, true] {
        let mut server = H1ServerConn::new(H1Limits::default()).unwrap();
        server
            .feed(&Piece::from_static(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n"))
            .unwrap();
        let mut head = ResponseHead::new(200).with_connection_close();
        let mut out = PieceChain::empty();
        if chunked {
            server
                .encode_chunked_response_head(&head, &mut out)
                .unwrap();
        } else {
            server
                .encode_response(&head, PieceChain::empty(), &mut out)
                .unwrap();
        }
        assert!(!server.should_keep_alive());
        let bytes: Vec<_> = out
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect();
        assert!(
            std::str::from_utf8(&bytes)
                .unwrap()
                .contains("connection: close\r\n")
        );
        head.clear_for_reuse();
        assert_eq!(head, ResponseHead::new(200));
    }
}
