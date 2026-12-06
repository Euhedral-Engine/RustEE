use crate::piece::{Piece, PieceChain};

use super::{
    H3ErrorCode, H3Frame, H3FrameEncodeError, H3FrameEncoder, H3FrameParseError,
    H3FrameParseErrorKind, H3FrameParser, H3FrameParserConfig, H3FrameType, H3SettingId,
    H3Settings, H3UniStreamType, MAX_VARINT, decode_varint, encode_varint, is_grease_id,
    varint_len,
};

fn collect_chain(chain: &PieceChain) -> Vec<u8> {
    let mut out = Vec::with_capacity(chain.len_bytes());
    for seg in chain.iter() {
        out.extend_from_slice(seg.as_slice());
    }
    out
}

#[derive(Debug, PartialEq, Eq)]
enum NormalizedEvent {
    Data(Vec<u8>),
    Headers(Vec<u8>),
    Settings(H3Settings),
    GoAway(u64),
    CancelPush(u64),
    MaxPushId(u64),
    PushPromise(u64, Vec<u8>),
    Unknown(u64, u64),
}

fn parse_normalized(
    wire: &[u8],
    cfg: H3FrameParserConfig,
    chunk_size: usize,
) -> (Vec<NormalizedEvent>, Option<(H3FrameParseError, u64)>) {
    let mut parser = H3FrameParser::new(cfg).unwrap();
    let mut events = Vec::new();
    let mut data_acc: Option<Vec<u8>> = None;
    let step = if chunk_size == 0 {
        wire.len().max(1)
    } else {
        chunk_size
    };
    for chunk in wire.chunks(step) {
        parser.push(Piece::from(chunk.to_vec()));
        loop {
            match parser.next_frame() {
                Ok(Some(H3Frame::Data {
                    data,
                    frame_remaining,
                })) => {
                    data_acc
                        .get_or_insert_with(Vec::new)
                        .extend_from_slice(data.as_slice());
                    if frame_remaining == 0 {
                        events.push(NormalizedEvent::Data(data_acc.take().unwrap()));
                    }
                }
                Ok(Some(H3Frame::Headers(p))) => {
                    events.push(NormalizedEvent::Headers(p.as_slice().to_vec()));
                }
                Ok(Some(H3Frame::Settings(s))) => events.push(NormalizedEvent::Settings(s)),
                Ok(Some(H3Frame::GoAway(id))) => events.push(NormalizedEvent::GoAway(id)),
                Ok(Some(H3Frame::CancelPush(id))) => events.push(NormalizedEvent::CancelPush(id)),
                Ok(Some(H3Frame::MaxPushId(id))) => events.push(NormalizedEvent::MaxPushId(id)),
                Ok(Some(H3Frame::PushPromise {
                    push_id,
                    header_block,
                })) => events.push(NormalizedEvent::PushPromise(
                    push_id,
                    header_block.as_slice().to_vec(),
                )),
                Ok(Some(H3Frame::Unknown { frame_type, length })) => {
                    events.push(NormalizedEvent::Unknown(frame_type, length))
                }
                Ok(None) => break,
                Err(e) => return (events, Some((e, parser.bytes_consumed()))),
            }
        }
    }
    if let Err(e) = parser.finish_eof() {
        return (events, Some((e, parser.bytes_consumed())));
    }
    (events, None)
}

#[test]
fn rfc_9000_varint_vectors_and_boundaries_round_trip() {
    // RFC 9000 Appendix A.1 exact vectors.
    assert_eq!(decode_varint(&[0x25]), Some((37, 1)));
    assert_eq!(decode_varint(&[0x40, 0x25]), Some((37, 2))); // non-minimal 2-byte form
    assert_eq!(decode_varint(&[0x7b, 0xbd]), Some((15_293, 2)));
    assert_eq!(
        decode_varint(&[0x9d, 0x7f, 0x3e, 0x7d]),
        Some((494_878_333, 4))
    );
    assert_eq!(
        decode_varint(&[0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c]),
        Some((151_288_809_941_952_652, 8))
    );

    for (val, expected_len) in [
        (0u64, 1),
        (63, 1),
        (64, 2),
        (16_383, 2),
        (16_384, 4),
        (1_073_741_823, 4),
        (1_073_741_824, 8),
        (MAX_VARINT, 8),
    ] {
        assert_eq!(varint_len(val), Some(expected_len));
        let mut buf = Vec::new();
        assert_eq!(encode_varint(val, &mut buf), Ok(expected_len));
        assert_eq!(decode_varint(&buf), Some((val, expected_len)));
    }

    let mut buf = Vec::new();
    assert_eq!(
        encode_varint(MAX_VARINT + 1, &mut buf),
        Err(H3FrameEncodeError::VarIntOutOfRange(MAX_VARINT + 1))
    );
}

#[test]
fn h3_enum_discriminants_round_trip() {
    for ft in [
        H3FrameType::Data,
        H3FrameType::Headers,
        H3FrameType::CancelPush,
        H3FrameType::Settings,
        H3FrameType::PushPromise,
        H3FrameType::GoAway,
        H3FrameType::MaxPushId,
    ] {
        assert_eq!(H3FrameType::from_u64(ft as u64), Some(ft));
    }
    assert_eq!(H3FrameType::from_u64(0x02), None);

    for st in [
        H3UniStreamType::Control,
        H3UniStreamType::Push,
        H3UniStreamType::QpackEncoder,
        H3UniStreamType::QpackDecoder,
    ] {
        assert_eq!(H3UniStreamType::from_u64(st as u64), Some(st));
    }
    assert_eq!(H3UniStreamType::from_u64(0x21), None);

    for sid in [
        H3SettingId::QpackMaxTableCapacity,
        H3SettingId::MaxFieldSectionSize,
        H3SettingId::QpackBlockedStreams,
    ] {
        assert_eq!(H3SettingId::from_u64(sid as u64), Some(sid));
    }

    for ec in [
        H3ErrorCode::NoError,
        H3ErrorCode::GeneralProtocolError,
        H3ErrorCode::InternalError,
        H3ErrorCode::StreamCreationError,
        H3ErrorCode::ClosedCriticalStream,
        H3ErrorCode::FrameUnexpected,
        H3ErrorCode::FrameError,
        H3ErrorCode::ExcessiveLoad,
        H3ErrorCode::IdError,
        H3ErrorCode::SettingsError,
        H3ErrorCode::MissingSettings,
        H3ErrorCode::RequestRejected,
        H3ErrorCode::RequestCanceled,
        H3ErrorCode::RequestIncomplete,
        H3ErrorCode::MessageError,
        H3ErrorCode::ConnectError,
        H3ErrorCode::VersionFallback,
        H3ErrorCode::QpackDecompressionFailed,
        H3ErrorCode::QpackEncoderStreamError,
        H3ErrorCode::QpackDecoderStreamError,
    ] {
        assert_eq!(H3ErrorCode::from_u64(ec as u64), Some(ec));
        assert_eq!(ec.to_varint().into_inner(), ec as u64);
    }
    assert!(is_grease_id(0x21));
    assert!(is_grease_id(0x40));
    assert!(!is_grease_id(0x22));
}

#[test]
fn frame_codec_and_grease_skip_are_split_invariant() {
    let mut enc = H3FrameEncoder::new();
    let mut chain = PieceChain::empty();
    let settings = H3Settings {
        qpack_max_table_capacity: 4096,
        max_field_section_size: Some(32_768),
        qpack_blocked_streams: 16,
    };
    enc.encode_settings(&settings, &mut chain).unwrap();
    enc.encode_headers(Piece::from_static(b"\x00\x00\xd1"), &mut chain)
        .unwrap();
    let mut body = PieceChain::empty();
    body.push(Piece::from_static(b"hello "));
    body.push(Piece::from_static(b"http3"));
    enc.encode_data(body, &mut chain).unwrap();
    enc.encode_goaway(12, &mut chain).unwrap();
    enc.encode_cancel_push(4, &mut chain).unwrap();
    enc.encode_max_push_id(8, &mut chain).unwrap();
    enc.encode_push_promise(2, Piece::from_static(b"pp"), &mut chain)
        .unwrap();

    let mut wire = collect_chain(&chain);
    // Append a GREASE frame (0x1f * 3 + 0x21 = 0x7e) with 9 bytes payload.
    encode_varint(0x1f * 3 + 0x21, &mut wire).unwrap();
    encode_varint(9, &mut wire).unwrap();
    wire.extend_from_slice(b"grease123");

    let cfg = H3FrameParserConfig::default();
    let (expected, err) = parse_normalized(&wire, cfg, 0);
    assert_eq!(err, None);
    assert_eq!(expected.len(), 8);
    assert_eq!(expected[0], NormalizedEvent::Settings(settings));
    assert_eq!(expected[2], NormalizedEvent::Data(b"hello http3".to_vec()));
    assert_eq!(expected[7], NormalizedEvent::Unknown(0x7e, 9));

    for chunk in [1, 7, 31, 127] {
        let (actual, chunk_err) = parse_normalized(&wire, cfg, chunk);
        assert_eq!(chunk_err, None, "chunk={chunk}");
        assert_eq!(actual, expected, "chunk={chunk}");
    }
}

#[test]
fn reserved_h2_frame_types_and_forbidden_or_duplicate_settings_rejected_split_invariant() {
    let cfg = H3FrameParserConfig::default();
    // Reserved HTTP/2 frame types (0x02, 0x06, 0x08, 0x09) -> H3_FRAME_UNEXPECTED at byte 1.
    for bad_ty in [0x02u64, 0x06, 0x08, 0x09] {
        let mut wire = Vec::new();
        encode_varint(bad_ty, &mut wire).unwrap();
        encode_varint(0, &mut wire).unwrap();
        for chunk in [0, 1] {
            let (_, err) = parse_normalized(&wire, cfg, chunk);
            let (e, offset) = err.expect("reserved H2 frame type must fail");
            assert_eq!(e.code, H3ErrorCode::FrameUnexpected);
            assert_eq!(e.kind, H3FrameParseErrorKind::ReservedH2FrameType(bad_ty));
            assert_eq!(offset, 1);
        }
    }

    // Forbidden H2 setting IDs (0x00, 0x02, 0x03, 0x04, 0x05) -> H3_SETTINGS_ERROR.
    for bad_id in [0x00u64, 0x02, 0x03, 0x04, 0x05] {
        let mut payload = Vec::new();
        encode_varint(bad_id, &mut payload).unwrap();
        encode_varint(1, &mut payload).unwrap();
        let mut wire = Vec::new();
        encode_varint(H3FrameType::Settings as u64, &mut wire).unwrap();
        encode_varint(payload.len() as u64, &mut wire).unwrap();
        wire.extend_from_slice(&payload);
        for chunk in [0, 1, 7] {
            let (_, err) = parse_normalized(&wire, cfg, chunk);
            let (e, _) = err.expect("forbidden H2 setting must fail");
            assert_eq!(e.code, H3ErrorCode::SettingsError);
            assert_eq!(e.kind, H3FrameParseErrorKind::ForbiddenH2SettingId(bad_id));
        }
    }

    // Duplicate setting ID (even a GREASE setting ID!) -> H3_SETTINGS_ERROR.
    let mut dup_payload = Vec::new();
    encode_varint(0x21, &mut dup_payload).unwrap();
    encode_varint(1, &mut dup_payload).unwrap();
    encode_varint(0x21, &mut dup_payload).unwrap();
    encode_varint(2, &mut dup_payload).unwrap();
    let mut wire = Vec::new();
    encode_varint(H3FrameType::Settings as u64, &mut wire).unwrap();
    encode_varint(dup_payload.len() as u64, &mut wire).unwrap();
    wire.extend_from_slice(&dup_payload);
    let (_, err) = parse_normalized(&wire, cfg, 1);
    assert_eq!(err.unwrap().0.code, H3ErrorCode::SettingsError);

    // Single unknown/GREASE setting ID is ignored cleanly.
    let mut grease_payload = Vec::new();
    encode_varint(0x21, &mut grease_payload).unwrap();
    encode_varint(99, &mut grease_payload).unwrap();
    encode_varint(H3SettingId::MaxFieldSectionSize as u64, &mut grease_payload).unwrap();
    encode_varint(8192, &mut grease_payload).unwrap();
    let mut ok_wire = Vec::new();
    encode_varint(H3FrameType::Settings as u64, &mut ok_wire).unwrap();
    encode_varint(grease_payload.len() as u64, &mut ok_wire).unwrap();
    ok_wire.extend_from_slice(&grease_payload);
    let (ev, err) = parse_normalized(&ok_wire, cfg, 1);
    assert_eq!(err, None);
    assert_eq!(
        ev,
        vec![NormalizedEvent::Settings(H3Settings {
            qpack_max_table_capacity: 0,
            max_field_section_size: Some(8192),
            qpack_blocked_streams: 0,
        })]
    );
}
