use crate::error::ProtocolError;
use crate::piece::{Piece, PieceChain};

use super::{
    CLIENT_PREFACE, DEFAULT_MAX_FRAME_SIZE, FRAME_HEADER_LEN, Frame, FrameConfigError,
    FrameEncodeError, FrameEncoder, FrameFlags, FrameHeader, FrameParseError, FrameParseErrorKind,
    FrameParser, FrameParserConfig, FrameType, H2ErrorCode, MAX_MAX_FRAME_SIZE, MAX_STREAM_ID,
    PrioritySpec, Setting, SettingId,
};

fn collect_chain(chain: &PieceChain) -> Vec<u8> {
    let mut out = Vec::with_capacity(chain.len_bytes());
    for seg in chain.iter() {
        out.extend_from_slice(seg.as_slice());
    }
    out
}

fn parse_with_chunk_size(
    wire: &[u8],
    config: FrameParserConfig,
    chunk_size: usize,
) -> (Vec<Frame>, Option<(FrameParseError, u64)>) {
    let mut parser = FrameParser::new(config).expect("valid config");
    let mut frames = Vec::new();
    let step = if chunk_size == 0 {
        wire.len().max(1)
    } else {
        chunk_size
    };
    for chunk in wire.chunks(step) {
        parser.push(Piece::from(chunk.to_vec()));
        loop {
            match parser.next_frame() {
                Ok(Some(f)) => frames.push(f),
                Ok(None) => break,
                Err(e) => {
                    let offset = parser.bytes_consumed();
                    if e.stream_id.is_none() {
                        return (frames, Some((e, offset)));
                    }
                    return (frames, Some((e, offset)));
                }
            }
        }
    }
    (frames, None)
}

#[test]
fn frame_type_error_code_and_setting_id_discriminants_round_trip() {
    for raw in 0u8..=9 {
        let ft = FrameType::from_u8(raw).expect("valid frame type");
        assert_eq!(ft as u8, raw);
    }
    assert_eq!(FrameType::from_u8(10), None);
    assert_eq!(FrameType::from_u8(0xff), None);

    for raw in 0u32..=0xd {
        let ec = H2ErrorCode::from_u32(raw).expect("valid H2 error code");
        assert_eq!(ec as u32, raw);
        let pe = ec.to_protocol_error();
        assert_eq!(pe.h2_code(), raw);
        assert_eq!(H2ErrorCode::from_protocol_error(pe), ec);
    }
    assert_eq!(H2ErrorCode::from_u32(0xe), None);
    assert_eq!(
        H2ErrorCode::from_protocol_error(ProtocolError::MessageError),
        H2ErrorCode::ProtocolError
    );

    for raw in 1u16..=6 {
        let sid = SettingId::from_u16(raw).expect("valid setting id");
        assert_eq!(sid as u16, raw);
    }
    assert_eq!(SettingId::from_u16(0), None);
    assert_eq!(SettingId::from_u16(7), None);
}

#[test]
fn client_preface_and_header_reserved_msb_masking() {
    assert_eq!(CLIENT_PREFACE.len(), 24);
    assert_eq!(CLIENT_PREFACE, b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n");

    // Reserved MSB set in wire stream_id must be masked off on decode.
    let raw = [0x00, 0x00, 0x05, 0x00, 0x01, 0x80, 0x00, 0x00, 0x03];
    let hdr = FrameHeader::decode(raw);
    assert_eq!(hdr.length, 5);
    assert_eq!(hdr.frame_type, FrameType::Data as u8);
    assert_eq!(hdr.flags, FrameFlags::END_STREAM);
    assert_eq!(hdr.stream_id, 3);
    let reencoded = hdr.encode();
    assert_eq!(reencoded[5] & 0x80, 0);
    assert_eq!(FrameHeader::decode(reencoded), hdr);
}

#[test]
fn config_validation_rejects_out_of_range_bounds() {
    assert_eq!(
        FrameParser::new(FrameParserConfig {
            local_max_frame_size: DEFAULT_MAX_FRAME_SIZE - 1,
            ..FrameParserConfig::default()
        })
        .unwrap_err(),
        FrameConfigError::InvalidMaxFrameSize(DEFAULT_MAX_FRAME_SIZE - 1)
    );
    assert_eq!(
        FrameParser::new(FrameParserConfig {
            local_max_frame_size: MAX_MAX_FRAME_SIZE + 1,
            ..FrameParserConfig::default()
        })
        .unwrap_err(),
        FrameConfigError::InvalidMaxFrameSize(MAX_MAX_FRAME_SIZE + 1)
    );
    assert_eq!(
        FrameParser::new(FrameParserConfig {
            max_header_block_bytes: 0,
            ..FrameParserConfig::default()
        })
        .unwrap_err(),
        FrameConfigError::ZeroMaxHeaderBlockBytes
    );
}

#[test]
fn encoder_and_parser_round_trip_all_frame_types_split_invariant() {
    let mut enc = FrameEncoder::new();
    let mut chain = PieceChain::empty();

    enc.encode_settings(
        &[
            Setting::known(SettingId::HeaderTableSize, 4096),
            Setting::known(SettingId::EnablePush, 0),
            Setting {
                id: 0x00ff,
                value: 42,
            },
        ],
        &mut chain,
    )
    .unwrap();
    enc.encode_settings_ack(&mut chain);
    enc.encode_headers(
        1,
        Piece::from_static(b"header-block-bytes"),
        false,
        DEFAULT_MAX_FRAME_SIZE,
        &mut chain,
    )
    .unwrap();
    let mut data_payload = PieceChain::empty();
    data_payload.push(Piece::from_static(b"hello "));
    data_payload.push(Piece::from_static(b"world"));
    enc.encode_data(1, data_payload, true, &mut chain).unwrap();
    enc.encode_priority(
        1,
        PrioritySpec {
            exclusive: true,
            stream_dependency: 0,
            weight: 15,
        },
        &mut chain,
    )
    .unwrap();
    enc.encode_ping(false, *b"12345678", &mut chain);
    enc.encode_ping(true, *b"abcdefgh", &mut chain);
    enc.encode_window_update(0, 65_535, &mut chain).unwrap();
    enc.encode_window_update(1, 32_768, &mut chain).unwrap();
    enc.encode_rst_stream(3, H2ErrorCode::Cancel as u32, &mut chain)
        .unwrap();
    enc.encode_goaway(
        7,
        H2ErrorCode::NoError as u32,
        Piece::from_static(b"bye"),
        &mut chain,
    )
    .unwrap();
    enc.encode_push_promise(1, 2, Piece::from_static(b"pp-frag"), true, &mut chain)
        .unwrap();

    let mut wire = collect_chain(&chain);
    // Append an unknown extension frame (type 0xfe, 5 bytes payload) that must be skipped.
    wire.extend_from_slice(
        &FrameHeader {
            length: 5,
            frame_type: 0xfe,
            flags: 0x0,
            stream_id: 0,
        }
        .encode(),
    );
    wire.extend_from_slice(b"ext!!");

    let cfg = FrameParserConfig::default();
    let (expected, err) = parse_with_chunk_size(&wire, cfg, 0);
    assert_eq!(err, None);
    assert_eq!(expected.len(), 13);
    assert!(matches!(expected[12], Frame::Unknown { .. }));

    for chunk_size in [1, 7, 31, 127] {
        let (actual, chunk_err) = parse_with_chunk_size(&wire, cfg, chunk_size);
        assert_eq!(chunk_err, None, "chunk_size={chunk_size}");
        assert_eq!(actual, expected, "chunk_size={chunk_size}");
    }
}

#[test]
fn padded_data_and_padded_priority_headers_parse_split_invariant() {
    let mut wire = Vec::new();
    // PADDED DATA: pad_len=3, payload="abc", 3 bytes padding.
    wire.extend_from_slice(
        &FrameHeader {
            length: 7,
            frame_type: FrameType::Data as u8,
            flags: FrameFlags::PADDED | FrameFlags::END_STREAM,
            stream_id: 5,
        }
        .encode(),
    );
    wire.push(3);
    wire.extend_from_slice(b"abc");
    wire.extend_from_slice(&[0, 0, 0]);

    // PADDED + PRIORITY HEADERS: pad_len=2, 5-byte priority, fragment="hdr", 2 bytes padding.
    let prio = PrioritySpec {
        exclusive: false,
        stream_dependency: 1,
        weight: 200,
    };
    wire.extend_from_slice(
        &FrameHeader {
            length: 1 + 5 + 3 + 2,
            frame_type: FrameType::Headers as u8,
            flags: FrameFlags::PADDED | FrameFlags::PRIORITY | FrameFlags::END_HEADERS,
            stream_id: 7,
        }
        .encode(),
    );
    wire.push(2);
    wire.extend_from_slice(&prio.encode());
    wire.extend_from_slice(b"hdr");
    wire.extend_from_slice(&[0, 0]);

    let cfg = FrameParserConfig::default();
    let (expected, err) = parse_with_chunk_size(&wire, cfg, 0);
    assert_eq!(err, None);
    assert_eq!(expected.len(), 2);
    assert_eq!(expected[0].data_padding_bytes(), 4);
    assert_eq!(expected[0].data_flow_controlled_len(), 7);
    assert_eq!(
        expected[0],
        Frame::Data {
            stream_id: 5,
            end_stream: true,
            pad_len: Some(3),
            payload: Piece::from_static(b"abc"),
        }
    );
    assert_eq!(
        expected[1],
        Frame::Headers {
            stream_id: 7,
            end_stream: false,
            end_headers: true,
            priority: Some(prio),
            header_block_fragment: Piece::from_static(b"hdr"),
        }
    );

    for chunk_size in [1, 7, 31, 127] {
        let (actual, chunk_err) = parse_with_chunk_size(&wire, cfg, chunk_size);
        assert_eq!(chunk_err, None);
        assert_eq!(actual, expected);
    }
}

#[test]
fn continuation_modal_lock_refuses_interleaving_mismatch_and_flood_split_invariant() {
    // 1. Interleaved PING inside CONTINUATION -> ProtocolError at exact byte offset.
    let mut wire = Vec::new();
    wire.extend_from_slice(
        &FrameHeader {
            length: 2,
            frame_type: FrameType::Headers as u8,
            flags: FrameFlags::EMPTY, // !END_HEADERS
            stream_id: 1,
        }
        .encode(),
    );
    wire.extend_from_slice(b"ab");
    wire.extend_from_slice(
        &FrameHeader {
            length: 8,
            frame_type: FrameType::Ping as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 0,
        }
        .encode(),
    );
    wire.extend_from_slice(&[0u8; 8]);

    let cfg = FrameParserConfig::default();
    let (base_frames, base_err) = parse_with_chunk_size(&wire, cfg, 0);
    assert_eq!(base_frames.len(), 1);
    let (err, offset) = base_err.expect("must reject interleaved PING");
    assert_eq!(err.code, H2ErrorCode::ProtocolError);
    assert_eq!(
        err.kind,
        FrameParseErrorKind::ContinuationExpected {
            expected_stream_id: 1,
            got_type: FrameType::Ping as u8,
        }
    );
    assert_eq!(offset, (FRAME_HEADER_LEN + 2 + FRAME_HEADER_LEN) as u64);

    for chunk_size in [1, 7, 31, 127] {
        let (f, e) = parse_with_chunk_size(&wire, cfg, chunk_size);
        assert_eq!(f, base_frames);
        assert_eq!(e, Some((err, offset)));
    }

    // 2. Interleaved unknown extension frame inside CONTINUATION -> ProtocolError.
    let mut ext_wire = Vec::new();
    ext_wire.extend_from_slice(
        &FrameHeader {
            length: 1,
            frame_type: FrameType::Headers as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 1,
        }
        .encode(),
    );
    ext_wire.push(b'a');
    ext_wire.extend_from_slice(
        &FrameHeader {
            length: 0,
            frame_type: 0xfe,
            flags: FrameFlags::EMPTY,
            stream_id: 0,
        }
        .encode(),
    );
    let (_, ext_err) = parse_with_chunk_size(&ext_wire, cfg, 1);
    assert_eq!(ext_err.unwrap().0.code, H2ErrorCode::ProtocolError);

    // 3. Mismatched stream_id on CONTINUATION -> ProtocolError.
    let mut mis_wire = Vec::new();
    mis_wire.extend_from_slice(
        &FrameHeader {
            length: 1,
            frame_type: FrameType::Headers as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 1,
        }
        .encode(),
    );
    mis_wire.push(b'a');
    mis_wire.extend_from_slice(
        &FrameHeader {
            length: 1,
            frame_type: FrameType::Continuation as u8,
            flags: FrameFlags::END_HEADERS,
            stream_id: 3,
        }
        .encode(),
    );
    mis_wire.push(b'b');
    let (_, mis_err) = parse_with_chunk_size(&mis_wire, cfg, 1);
    assert_eq!(
        mis_err.unwrap().0.kind,
        FrameParseErrorKind::ContinuationStreamMismatch {
            expected: 1,
            got: 3,
        }
    );

    // 4. Exceeding max_continuation_frames -> EnhanceYourCalm.
    let small_cfg = FrameParserConfig {
        max_continuation_frames: 2,
        ..FrameParserConfig::default()
    };
    let mut flood_wire = Vec::new();
    flood_wire.extend_from_slice(
        &FrameHeader {
            length: 1,
            frame_type: FrameType::Headers as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 1,
        }
        .encode(),
    );
    flood_wire.push(b'a');
    for _ in 0..3 {
        flood_wire.extend_from_slice(
            &FrameHeader {
                length: 1,
                frame_type: FrameType::Continuation as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 1,
            }
            .encode(),
        );
        flood_wire.push(b'b');
    }
    let (_, base_flood) = parse_with_chunk_size(&flood_wire, small_cfg, 0);
    let (flood_err, flood_off) = base_flood.expect("must reject 3rd continuation");
    assert_eq!(flood_err.code, H2ErrorCode::EnhanceYourCalm);
    assert_eq!(
        flood_err.kind,
        FrameParseErrorKind::TooManyContinuations { count: 3, max: 2 }
    );
    for chunk_size in [1, 7, 31, 127] {
        let (_, e) = parse_with_chunk_size(&flood_wire, small_cfg, chunk_size);
        assert_eq!(e, Some((flood_err, flood_off)));
    }
}

#[test]
fn oversize_frame_rejected_at_byte_nine_across_all_splits() {
    let mut wire = Vec::new();
    wire.extend_from_slice(
        &FrameHeader {
            length: DEFAULT_MAX_FRAME_SIZE + 1,
            frame_type: FrameType::Data as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 1,
        }
        .encode(),
    );
    wire.extend_from_slice(&[0u8; 32]);

    let cfg = FrameParserConfig::default();
    for chunk_size in [0, 1, 7, 31] {
        let (frames, err) = parse_with_chunk_size(&wire, cfg, chunk_size);
        assert!(frames.is_empty());
        let (e, offset) = err.expect("oversize frame must fail");
        assert_eq!(e.code, H2ErrorCode::FrameSizeError);
        assert_eq!(offset, FRAME_HEADER_LEN as u64);
    }
}

#[test]
fn encoder_splits_large_header_block_into_headers_plus_continuations() {
    let block = Piece::from(vec![0xab; DEFAULT_MAX_FRAME_SIZE as usize * 2 + 100]);
    let mut enc = FrameEncoder::new();
    let mut chain = PieceChain::empty();
    enc.encode_headers(5, block.clone(), true, DEFAULT_MAX_FRAME_SIZE, &mut chain)
        .unwrap();
    let wire = collect_chain(&chain);
    let (frames, err) = parse_with_chunk_size(&wire, FrameParserConfig::default(), 127);
    assert_eq!(err, None);
    assert_eq!(frames.len(), 3);
    let mut reassembled = Vec::new();
    match &frames[0] {
        Frame::Headers {
            stream_id,
            end_stream,
            end_headers,
            header_block_fragment,
            ..
        } => {
            assert_eq!(*stream_id, 5);
            assert!(*end_stream);
            assert!(!*end_headers);
            reassembled.extend_from_slice(header_block_fragment.as_slice());
        }
        other => panic!("expected Headers, got {other:?}"),
    }
    match &frames[1] {
        Frame::Continuation {
            stream_id,
            end_headers,
            header_block_fragment,
        } => {
            assert_eq!(*stream_id, 5);
            assert!(!*end_headers);
            reassembled.extend_from_slice(header_block_fragment.as_slice());
        }
        other => panic!("expected Continuation, got {other:?}"),
    }
    match &frames[2] {
        Frame::Continuation {
            stream_id,
            end_headers,
            header_block_fragment,
        } => {
            assert_eq!(*stream_id, 5);
            assert!(*end_headers);
            reassembled.extend_from_slice(header_block_fragment.as_slice());
        }
        other => panic!("expected final Continuation, got {other:?}"),
    }
    assert_eq!(reassembled, block.as_slice());
}

#[test]
fn encoder_validates_invalid_arguments_without_mutating_output() {
    let mut enc = FrameEncoder::new();
    let mut out = PieceChain::empty();
    assert_eq!(
        enc.encode_data(0, PieceChain::empty(), false, &mut out),
        Err(FrameEncodeError::InvalidStreamId(0))
    );
    assert_eq!(
        enc.encode_window_update(0, 0, &mut out),
        Err(FrameEncodeError::InvalidWindowIncrement(0))
    );
    assert_eq!(
        enc.encode_window_update(0, MAX_STREAM_ID + 1, &mut out),
        Err(FrameEncodeError::InvalidWindowIncrement(MAX_STREAM_ID + 1))
    );
    assert!(out.is_empty());
}

#[test]
fn encoder_appends_payload_pieces_zero_copy() {
    let payload = Piece::from(vec![0x5a; 256]);
    let orig_ptr = payload.as_slice().as_ptr();
    let mut enc = FrameEncoder::new();
    let mut out = PieceChain::empty();
    enc.encode_data_piece(1, payload, true, &mut out).unwrap();
    assert_eq!(out.segment_count(), 2);
    let segs: Vec<&Piece> = out.iter().collect();
    assert_eq!(segs[0].len(), FRAME_HEADER_LEN);
    assert_eq!(segs[1].as_slice().as_ptr(), orig_ptr);
}

#[test]
fn header_block_size_limit_and_frame_validation_errors_are_split_invariant() {
    // Accumulated CONTINUATION bytes exceeding max_header_block_bytes -> EnhanceYourCalm.
    let cfg = FrameParserConfig {
        max_header_block_bytes: 10,
        ..FrameParserConfig::default()
    };
    let mut wire = Vec::new();
    wire.extend_from_slice(
        &FrameHeader {
            length: 6,
            frame_type: FrameType::Headers as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 1,
        }
        .encode(),
    );
    wire.extend_from_slice(b"123456");
    wire.extend_from_slice(
        &FrameHeader {
            length: 5,
            frame_type: FrameType::Continuation as u8,
            flags: FrameFlags::END_HEADERS,
            stream_id: 1,
        }
        .encode(),
    );
    wire.extend_from_slice(b"78901");

    let (_, base) = parse_with_chunk_size(&wire, cfg, 0);
    let (err, offset) = base.expect("must reject header block > 10 bytes");
    assert_eq!(err.code, H2ErrorCode::EnhanceYourCalm);
    assert_eq!(
        err.kind,
        FrameParseErrorKind::HeaderBlockTooLarge { size: 11, max: 10 }
    );
    for chunk in [1, 7, 31] {
        let (_, e) = parse_with_chunk_size(&wire, cfg, chunk);
        assert_eq!(e, Some((err, offset)));
    }

    // Unexpected CONTINUATION when idle -> ProtocolError.
    let unexp = FrameHeader {
        length: 0,
        frame_type: FrameType::Continuation as u8,
        flags: FrameFlags::END_HEADERS,
        stream_id: 1,
    }
    .encode();
    let (_, e) = parse_with_chunk_size(&unexp, FrameParserConfig::default(), 1);
    assert_eq!(e.unwrap().0.code, H2ErrorCode::ProtocolError);

    // SETTINGS ACK with non-zero length -> FrameSizeError.
    let mut bad_ack = FrameHeader {
        length: 6,
        frame_type: FrameType::Settings as u8,
        flags: FrameFlags::ACK,
        stream_id: 0,
    }
    .encode()
    .to_vec();
    bad_ack.extend_from_slice(&[0u8; 6]);
    let (_, e) = parse_with_chunk_size(&bad_ack, FrameParserConfig::default(), 1);
    assert_eq!(e.unwrap().0.code, H2ErrorCode::FrameSizeError);

    // DATA padding exceeding available bytes -> ProtocolError.
    let mut bad_pad = FrameHeader {
        length: 3,
        frame_type: FrameType::Data as u8,
        flags: FrameFlags::PADDED,
        stream_id: 1,
    }
    .encode()
    .to_vec();
    bad_pad.extend_from_slice(&[5, b'a', b'b']);
    let (_, e) = parse_with_chunk_size(&bad_pad, FrameParserConfig::default(), 1);
    assert_eq!(e.unwrap().0.code, H2ErrorCode::ProtocolError);

    // PRIORITY with length != 5 produces stream-scoped FrameSizeError and stays synchronized.
    let mut prio_then_ping = Vec::new();
    prio_then_ping.extend_from_slice(
        &FrameHeader {
            length: 3,
            frame_type: FrameType::Priority as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 9,
        }
        .encode(),
    );
    prio_then_ping.extend_from_slice(&[1, 2, 3]);
    prio_then_ping.extend_from_slice(
        &FrameHeader {
            length: 8,
            frame_type: FrameType::Ping as u8,
            flags: FrameFlags::EMPTY,
            stream_id: 0,
        }
        .encode(),
    );
    prio_then_ping.extend_from_slice(b"12345678");

    let mut parser = FrameParser::new(FrameParserConfig::default()).unwrap();
    parser.push(Piece::from(prio_then_ping));
    let first_err = parser.next_frame().unwrap_err();
    assert_eq!(first_err.code, H2ErrorCode::FrameSizeError);
    assert_eq!(first_err.stream_id, Some(9));
    let second = parser
        .next_frame()
        .unwrap()
        .expect("ping after bad priority");
    assert_eq!(
        second,
        Frame::Ping {
            ack: false,
            opaque: *b"12345678",
        }
    );
}
