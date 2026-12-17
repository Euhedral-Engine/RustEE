//! Live tests of the AAC and Opus decoders against the system libraries.
//!
//! The fixtures in `tests/fixtures/audio` carry a different tone in each channel (see the README there). When a
//! library is not installed a test prints a skip line and returns; with `EUHEDRAL_AUDIO_REQUIRED=1` it panics
//! instead, so a runner that must have the libraries cannot pass by skipping.

use euhedral_media::{
    AacConfig, AacDecoder, AacStream, AdtsHeader, AudioDecoder, AudioFormat, AudioLayout,
    AudioSpecificConfig, ChannelRole, EncodedPacket, MediaBuf, MediaError, OpusConfig, OpusDecoder,
    OpusHead, PcmBlock, Rational, SampleFormat, Timestamp,
};

const REQUIRED_VAR: &str = "EUHEDRAL_AUDIO_REQUIRED";

/// Tone frequency of each channel in the fixtures, in the decoder's output order.
const FL: f64 = 440.0;
const FR: f64 = 660.0;
const FC: f64 = 880.0;
const LFE: f64 = 110.0;
const BL: f64 = 1320.0;
const BR: f64 = 1760.0;

fn library_or_skip<T>(what: &str, made: Result<T, MediaError>) -> Option<T> {
    match made {
        Ok(decoder) => Some(decoder),
        Err(MediaError::Unsupported(reason)) => {
            assert!(
                std::env::var(REQUIRED_VAR).as_deref() != Ok("1"),
                "{REQUIRED_VAR}=1 but {what} is unavailable: {reason}"
            );
            eprintln!("skipping {what}: {reason}");
            None
        }
        Err(other) => panic!("{what}: {other}"),
    }
}

fn packet(pts: i64, data: &[u8]) -> EncodedPacket {
    EncodedPacket {
        pts: Timestamp::new(pts),
        dts: Timestamp::new(pts),
        key: true,
        data: MediaBuf::from_vec(data.to_vec()),
    }
}

/// The samples of `block` as `f32` in `-1.0..1.0`, interleaved.
fn samples(block: &PcmBlock) -> Vec<f32> {
    let bytes = block.data.as_slice();
    match block.format {
        SampleFormat::I16Interleaved => bytes
            .as_chunks::<2>()
            .0
            .iter()
            .map(|c| f32::from(i16::from_le_bytes(*c)) / 32768.0)
            .collect(),
        SampleFormat::F32Interleaved => bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| f32::from_le_bytes(*c))
            .collect(),
        other => panic!("unexpected format {other:?}"),
    }
}

/// Channel `index` of every block, concatenated.
fn channel(blocks: &[PcmBlock], index: usize) -> Vec<f32> {
    blocks
        .iter()
        .flat_map(|b| {
            samples(b)
                .into_iter()
                .skip(index)
                .step_by(usize::from(b.channels))
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Amplitude of `freq` in `data` sampled at `rate`.
fn tone(data: &[f32], rate: u32, freq: f64) -> f64 {
    let w = 2.0 * std::f64::consts::PI * freq / f64::from(rate);
    let (mut re, mut im) = (0.0, 0.0);
    for (n, s) in data.iter().enumerate() {
        re += f64::from(*s) * (w * n as f64).cos();
        im += f64::from(*s) * (w * n as f64).sin();
    }
    2.0 * (re * re + im * im).sqrt() / data.len() as f64
}

/// Checks channel `index` of `blocks` is dominated by `expected` among `all`.
fn assert_tone(blocks: &[PcmBlock], index: usize, expected: f64, all: &[f64], what: &str) {
    let rate = blocks[0].sample_rate;
    let data = channel(blocks, index);
    let window = &data[data.len() / 4..data.len() * 3 / 4];
    let wanted = tone(window, rate, expected);
    assert!(
        wanted > 0.02,
        "{what}: channel {index} has no {expected} Hz tone ({wanted})"
    );
    for other in all.iter().filter(|f| **f != expected) {
        let leak = tone(window, rate, *other);
        assert!(
            leak < wanted * 0.2,
            "{what}: channel {index} carries {other} Hz ({leak}) next to {expected} Hz ({wanted})"
        );
    }
}

fn frames(blocks: &[PcmBlock]) -> u64 {
    blocks.iter().map(|b| u64::from(b.frames)).sum()
}

// ---- AAC ----

const AAC_FIXTURES: [(&str, &[u8], u32, usize); 6] = [
    (
        "mono 44.1",
        include_bytes!("fixtures/audio/aac_mono_44100.aac"),
        44_100,
        1,
    ),
    (
        "mono 48",
        include_bytes!("fixtures/audio/aac_mono_48000.aac"),
        48_000,
        1,
    ),
    (
        "stereo 44.1",
        include_bytes!("fixtures/audio/aac_stereo_44100.aac"),
        44_100,
        2,
    ),
    (
        "stereo 48",
        include_bytes!("fixtures/audio/aac_stereo_48000.aac"),
        48_000,
        2,
    ),
    (
        "5.1 44.1",
        include_bytes!("fixtures/audio/aac_51_44100.aac"),
        44_100,
        6,
    ),
    (
        "5.1 48",
        include_bytes!("fixtures/audio/aac_51_48000.aac"),
        48_000,
        6,
    ),
];

fn aac_tones(channels: usize) -> Vec<f64> {
    match channels {
        1 => vec![FL],
        2 => vec![FL, FR],
        _ => vec![FL, FR, FC, LFE, BL, BR],
    }
}

/// The ADTS frames of `bytes`, with their headers.
fn adts_frames(bytes: &[u8]) -> Vec<(AdtsHeader, &[u8])> {
    let mut frames = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let header = AdtsHeader::parse(&bytes[at..]).expect("fixture ADTS header");
        frames.push((header, &bytes[at..at + header.frame_len]));
        at += header.frame_len;
    }
    frames
}

fn aac_adts(rate: u32) -> Option<AacDecoder> {
    library_or_skip(
        "AacDecoder",
        AacDecoder::new(AacConfig::new(AacStream::Adts, Rational::new(1, rate))),
    )
}

fn decode_all(decoder: &mut dyn AudioDecoder, packets: Vec<EncodedPacket>) -> Vec<PcmBlock> {
    let mut out = Vec::new();
    for p in packets {
        decoder
            .decode(p, &mut out)
            .unwrap_or_else(|(_, e)| panic!("decode: {e}"));
    }
    out
}

#[test]
fn aac_adts_decodes_every_fixture_with_layout_timestamps_and_tones() {
    for (name, bytes, rate, channels) in AAC_FIXTURES {
        let Some(mut decoder) = aac_adts(rate) else {
            return;
        };
        let parsed = adts_frames(bytes);
        let packets = parsed
            .iter()
            .enumerate()
            .map(|(n, (_, data))| packet(n as i64 * 1024, data))
            .collect();
        let mut blocks = decode_all(&mut decoder, packets);
        let before_flush = frames(&blocks);
        assert_eq!(decoder.layout(), &parsed[0].0.layout(), "{name}");
        assert_eq!(decoder.layout().channels(), channels, "{name}");
        let before_blocks = blocks.len();
        decoder.flush(&mut blocks).unwrap();
        // The library holds the overlap of the last frame: flush emits it as one more block continuing the stream.
        assert_eq!(
            blocks.len(),
            before_blocks + 1,
            "{name}: flush drains one block"
        );
        assert_eq!(
            before_flush,
            parsed.len() as u64 * 1024,
            "{name}: frames before flush"
        );
        let mut again = Vec::new();
        decoder.flush(&mut again).unwrap();
        assert!(again.is_empty(), "{name}: a second flush drains nothing");

        let mut next = 0u64;
        for block in &blocks {
            assert_eq!(
                (block.sample_rate, usize::from(block.channels)),
                (rate, channels),
                "{name}"
            );
            assert_eq!(block.format, SampleFormat::I16Interleaved, "{name}");
            assert_eq!(
                block.pts,
                Timestamp::new(next as i64),
                "{name}: pts follows the frame count"
            );
            next += u64::from(block.frames);
        }
        let all = aac_tones(channels);
        for (index, freq) in all.iter().enumerate() {
            assert_tone(&blocks, index, *freq, &all, name);
        }
    }
}

#[test]
fn aac_raw_access_units_decode_to_the_same_samples_as_adts() {
    let (_, bytes, rate, _) = AAC_FIXTURES[3];
    let parsed = adts_frames(bytes);
    let header = parsed[0].0;
    // AudioSpecificConfig: object type 2, rate index 3 (48 kHz), channel config 2.
    let asc = [0x11, 0x90];
    assert_eq!(
        AudioSpecificConfig::parse(&asc).unwrap().sample_rate,
        header.sample_rate
    );
    let Some(mut adts) = aac_adts(rate) else {
        return;
    };
    let Some(mut raw) = library_or_skip(
        "AacDecoder",
        AacDecoder::new(AacConfig::new(
            AacStream::Raw(asc.to_vec()),
            Rational::new(1, rate),
        )),
    ) else {
        return;
    };
    assert_eq!(raw.layout(), &AudioLayout::stereo());
    let from_adts = decode_all(
        &mut adts,
        parsed
            .iter()
            .enumerate()
            .map(|(n, (_, d))| packet(n as i64 * 1024, d))
            .collect(),
    );
    let from_raw = decode_all(
        &mut raw,
        parsed
            .iter()
            .enumerate()
            .map(|(n, (h, d))| packet(n as i64 * 1024, &d[h.header_len..]))
            .collect(),
    );
    assert_eq!(from_adts.len(), from_raw.len());
    for (a, b) in from_adts.iter().zip(&from_raw) {
        assert_eq!(
            (a.pts, a.frames, a.data.as_slice()),
            (b.pts, b.frames, b.data.as_slice())
        );
    }
}

#[test]
fn aac_timestamps_are_converted_once_to_the_output_time_base() {
    let (_, bytes, rate, _) = AAC_FIXTURES[3];
    let mut config = AacConfig::new(AacStream::Adts, Rational::new(1, rate));
    config.output_time_base = Rational::new(1, 90_000);
    let Some(mut decoder) = library_or_skip("AacDecoder", AacDecoder::new(config)) else {
        return;
    };
    let parsed = adts_frames(bytes);
    let blocks = decode_all(
        &mut decoder,
        parsed
            .iter()
            .enumerate()
            .map(|(n, (_, d))| packet(n as i64 * 1024, d))
            .collect(),
    );
    for (n, block) in blocks.iter().enumerate() {
        // 1024 frames at 48 kHz are exactly 1920 ticks of 1/90000.
        assert_eq!(block.pts, Timestamp::new(n as i64 * 1920));
    }
}

#[test]
fn aac_refused_packets_come_back_untouched_and_the_stream_goes_on() {
    let (_, bytes, rate, _) = AAC_FIXTURES[3];
    let parsed = adts_frames(bytes);
    let Some(mut decoder) = aac_adts(rate) else {
        return;
    };
    let mut out = Vec::new();
    decoder.decode(packet(0, parsed[0].1), &mut out).unwrap();
    let produced = out.len();

    let mut garbage = parsed[1].1.to_vec();
    garbage[0] = 0;
    let mut other_rate = parsed[1].1.to_vec();
    other_rate[2] = (other_rate[2] & !0x3C) | (4 << 2);
    for (what, data) in [
        ("empty", Vec::new()),
        ("no sync", garbage),
        ("oversized", vec![0xFF; 6145]),
        ("changed stream parameters", other_rate),
    ] {
        let (back, err) = decoder.decode(packet(7, &data), &mut out).unwrap_err();
        assert!(
            matches!(err, MediaError::Corrupt(_) | MediaError::Unsupported(_)),
            "{what}: {err:?}"
        );
        assert_eq!(
            (back.pts, back.data.as_slice()),
            (Timestamp::new(7), &data[..]),
            "{what}"
        );
        assert_eq!(out.len(), produced, "{what}: nothing appended");
    }
    decoder.decode(packet(1024, parsed[1].1), &mut out).unwrap();
    assert_eq!(out.last().map(|b| b.pts), Some(Timestamp::new(1024)));
}

/// The frames of `blocks` at their positions: every block is one whole frame starting where the stream puts it.
fn assert_whole_frames(blocks: &[PcmBlock], from_pts: i64, what: &str) {
    for (n, block) in blocks.iter().enumerate() {
        assert_eq!(block.frames, 1024, "{what}: block {n}");
        assert_eq!(
            block.pts,
            Timestamp::new(from_pts + n as i64 * 1024),
            "{what}: block {n}"
        );
    }
}

/// `frame` with its payload scrambled behind an intact ADTS header: only the library can tell.
fn scramble(frame: &[u8]) -> Vec<u8> {
    let mut data = frame.to_vec();
    for (i, byte) in data.iter_mut().enumerate().skip(7) {
        *byte ^= 0xA5 ^ (i as u8).wrapping_mul(31);
    }
    data
}

/// Decodes `frames` (ADTS frames numbered from `first`) one packet each.
fn decode_frames(
    decoder: &mut AacDecoder,
    frames: &[(AdtsHeader, &[u8])],
    first: usize,
) -> Vec<PcmBlock> {
    let packets = frames
        .iter()
        .enumerate()
        .map(|(n, (_, data))| packet((first + n) as i64 * 1024, data))
        .collect();
    decode_all(decoder, packets)
}

fn assert_same_blocks(got: &[PcmBlock], want: &[PcmBlock], what: &str) {
    assert_eq!(got.len(), want.len(), "{what}: block count");
    for (n, (a, b)) in got.iter().zip(want).enumerate() {
        assert_eq!(
            (a.pts, a.frames, a.sample_rate, a.channels),
            (b.pts, b.frames, b.sample_rate, b.channels),
            "{what}: block {n}"
        );
        assert_eq!(
            a.data.as_slice(),
            b.data.as_slice(),
            "{what}: block {n} samples"
        );
    }
}

#[test]
fn aac_a_packet_the_library_rejects_is_consumed_counted_and_restarts_the_stream() {
    let (_, bytes, rate, _) = AAC_FIXTURES[3];
    let parsed = adts_frames(bytes);
    for bad_first in [true, false] {
        let what = if bad_first {
            "first packet"
        } else {
            "mid-stream"
        };
        let Some(mut decoder) = aac_adts(rate) else {
            return;
        };
        let mut out = Vec::new();
        let bad = usize::from(!bad_first);
        if !bad_first {
            decoder.decode(packet(0, parsed[0].1), &mut out).unwrap();
        }
        let produced = out.len();
        decoder
            .decode(packet(77, &scramble(parsed[bad].1)), &mut out)
            .unwrap();
        assert_eq!(
            out.len(),
            produced,
            "{what}: a damaged packet emits nothing"
        );
        assert_eq!(decoder.damaged_packets().count, 1, "{what}");
        // What follows equals a new decoder's output for the same packets, sample for sample.
        let rest = &parsed[bad + 1..];
        let after = decode_frames(&mut decoder, rest, bad + 1);
        let Some(mut fresh) = aac_adts(rate) else {
            return;
        };
        assert_same_blocks(&after, &decode_frames(&mut fresh, rest, bad + 1), what);
        assert_eq!(
            decoder.damaged_packets().count,
            1,
            "{what}: good packets are not counted"
        );
    }
}

#[test]
fn aac_a_damaged_first_packet_does_not_fix_the_stream_parameters() {
    let (_, bytes, rate, _) = AAC_FIXTURES[3];
    let parsed = adts_frames(bytes);
    let Some(mut decoder) = aac_adts(rate) else {
        return;
    };
    // The header of a 5.1 stream at 44.1 kHz in front of a scrambled payload.
    let damaged = scramble(adts_frames(AAC_FIXTURES[4].1)[0].1);
    let mut out = Vec::new();
    decoder.decode(packet(0, &damaged), &mut out).unwrap();
    assert_eq!(decoder.damaged_packets().count, 1);
    assert!(
        decoder.layout().roles.is_empty(),
        "the damaged packet fixed no layout"
    );
    let after = decode_frames(&mut decoder, &parsed, 0);
    let Some(mut fresh) = aac_adts(rate) else {
        return;
    };
    assert_same_blocks(
        &after,
        &decode_frames(&mut fresh, &parsed, 0),
        "stereo after a damaged 5.1 packet",
    );
    assert_eq!(decoder.layout(), &AudioLayout::stereo());
}

#[test]
fn aac_flush_leaves_the_decoder_as_a_new_one() {
    let (_, bytes, rate, _) = AAC_FIXTURES[3];
    let parsed = adts_frames(bytes);
    let Some(mut decoder) = aac_adts(rate) else {
        return;
    };
    let mut out = decode_frames(&mut decoder, &parsed[..5], 0);
    decoder.flush(&mut out).unwrap();
    let after = decode_frames(&mut decoder, &parsed[5..], 5);
    let Some(mut fresh) = aac_adts(rate) else {
        return;
    };
    assert_same_blocks(
        &after,
        &decode_frames(&mut fresh, &parsed[5..], 5),
        "after flush",
    );
}

/// `count` ADTS frames of the mono fixture back to back.
fn mono_frames(count: usize) -> Vec<u8> {
    let parsed = adts_frames(AAC_FIXTURES[1].1);
    (0..count)
        .flat_map(|n| parsed[n % parsed.len()].1.to_vec())
        .collect()
}

#[test]
fn aac_packets_with_too_many_or_partial_frames_are_refused_untouched() {
    let Some(mut decoder) = aac_adts(48_000) else {
        return;
    };
    let mut out = Vec::new();
    let mut half = mono_frames(3);
    half.truncate(half.len() - 20);
    let mut trailing = mono_frames(2);
    trailing.extend_from_slice(&adts_frames(AAC_FIXTURES[1].1)[0].1[..30]);
    for (what, data) in [
        ("33 frames", mono_frames(33)),
        ("truncated last frame", half),
        ("trailing partial frame", trailing),
    ] {
        let (back, err) = decoder.decode(packet(9, &data), &mut out).unwrap_err();
        assert!(matches!(err, MediaError::Corrupt(_)), "{what}: {err:?}");
        assert_eq!(
            (back.pts, back.data.as_slice()),
            (Timestamp::new(9), &data[..]),
            "{what}"
        );
        assert!(out.is_empty(), "{what}");
    }
    assert!(
        decoder.layout().roles.is_empty(),
        "a refused first packet fixed no layout"
    );
    assert_eq!(decoder.damaged_packets().count, 0);
}

#[test]
fn aac_raw_data_blocks_count_toward_the_frame_cap() {
    let Some(mut decoder) = aac_adts(48_000) else {
        return;
    };
    // Nine ADTS frames that each declare two raw data blocks decode to eighteen frames: over the cap of sixteen.
    let mut data = mono_frames(9);
    let mut at = 0;
    while at < data.len() {
        let len = (usize::from(data[at + 3] & 3) << 11)
            | (usize::from(data[at + 4]) << 3)
            | usize::from(data[at + 5] >> 5);
        data[at + 6] = (data[at + 6] & !3) | 1;
        at += len;
    }
    let mut out = Vec::new();
    let (back, err) = decoder.decode(packet(5, &data), &mut out).unwrap_err();
    assert!(matches!(err, MediaError::Corrupt(_)), "{err:?}");
    assert_eq!(back.data.as_slice(), &data[..]);
    assert!(out.is_empty());
}

#[test]
fn aac_a_multi_frame_packet_decodes_every_frame_at_its_pts() {
    let parsed = adts_frames(AAC_FIXTURES[1].1);
    let Some(mut together) = aac_adts(48_000) else {
        return;
    };
    let Some(mut apart) = aac_adts(48_000) else {
        return;
    };
    let mut got = Vec::new();
    together
        .decode(packet(0, &mono_frames(4)), &mut got)
        .unwrap();
    assert_whole_frames(&got, 0, "four frames in one packet");
    assert_eq!(got.len(), 4);
    let want = decode_frames(&mut apart, &parsed[..4], 0);
    assert_same_blocks(&got, &want, "one packet against four");
    // The next packet continues where the four ended.
    together
        .decode(packet(4096, parsed[4].1), &mut got)
        .unwrap();
    assert_eq!(got.last().map(|b| b.pts), Some(Timestamp::new(4096)));
}

#[test]
fn aac_output_is_not_delayed_by_the_library_limiter() {
    let Some(mut decoder) = aac_adts(48_000) else {
        return;
    };
    let blocks = decode_frames(&mut decoder, &adts_frames(AAC_FIXTURES[1].1), 0);
    let onset = channel(&blocks, 0)
        .iter()
        .position(|s| s.abs() > 50.0 / 32768.0)
        .unwrap();
    // A reference decode of this file starts the tone at sample 282; the library's limiter, left on, delays it by
    // 720 samples.
    assert!(onset < 400, "the tone starts at sample {onset}");
}

#[test]
fn aac_downmix_to_stereo_mixes_the_surround_channels_in() {
    let (_, bytes, rate, _) = AAC_FIXTURES[5];
    let Some(mut decoder) = aac_adts(rate) else {
        return;
    };
    decoder.set_output_layout(AudioLayout::stereo()).unwrap();
    let blocks = decode_all(
        &mut decoder,
        adts_frames(bytes)
            .iter()
            .enumerate()
            .map(|(n, (_, d))| packet(n as i64 * 1024, d))
            .collect(),
    );
    assert_eq!(decoder.layout(), &AudioLayout::stereo());
    assert!(blocks.iter().all(|b| b.channels == 2));
    let left = channel(&blocks, 0);
    let window = &left[left.len() / 4..left.len() * 3 / 4];
    // Front left, centre and back left reach the left channel; front right does not.
    for freq in [FL, FC, BL] {
        assert!(
            tone(window, rate, freq) > 0.02,
            "{freq} Hz missing from the left mix"
        );
    }
    assert!(tone(window, rate, FR) < 0.02);
}

#[test]
fn aac_configure_checks_the_format_against_the_stream() {
    let (_, bytes, rate, _) = AAC_FIXTURES[3];
    let Some(mut decoder) = aac_adts(rate) else {
        return;
    };
    let mut out = Vec::new();
    decoder
        .decode(packet(0, adts_frames(bytes)[0].1), &mut out)
        .unwrap();
    let mut format = AudioFormat {
        sample_rate: rate,
        channels: 2,
        format: SampleFormat::I16Interleaved,
        layout: AudioLayout::stereo(),
    };
    decoder.configure(&format).unwrap();
    format.channels = 6;
    assert!(decoder.configure(&format).is_err());
    format.channels = 2;
    format.format = SampleFormat::F32Interleaved;
    assert!(matches!(
        decoder.configure(&format),
        Err(MediaError::Unsupported(_))
    ));
}

#[test]
fn aac_missing_library_is_unsupported_and_named() {
    let mut config = AacConfig::new(AacStream::Adts, Rational::new(1, 48_000));
    config.library_path = Some("/nonexistent/libfdk-aac.so.2".into());
    match AacDecoder::new(config) {
        Err(MediaError::Unsupported(text)) => assert!(text.contains("fdk-aac"), "{text}"),
        other => panic!("expected Unsupported, got {other:?}"),
    }
}

// ---- Opus ----

const OPUS_STEREO: &[u8] = include_bytes!("fixtures/audio/opus_stereo.opus");
const OPUS_51: &[u8] = include_bytes!("fixtures/audio/opus_51.opus");
const OPUS_AMBISONIC: &[u8] = include_bytes!("fixtures/audio/opus_ambisonic_order1.opus");

/// The packets of the first logical Ogg stream in `bytes` and the granule position of its last page.
fn ogg_packets(bytes: &[u8]) -> (Vec<Vec<u8>>, u64) {
    let (mut packets, mut current, mut granule) = (Vec::new(), Vec::new(), 0);
    let mut at = 0;
    while at < bytes.len() {
        assert_eq!(&bytes[at..at + 4], b"OggS");
        granule = u64::from_le_bytes(bytes[at + 6..at + 14].try_into().unwrap());
        let segments = usize::from(bytes[at + 26]);
        let table = &bytes[at + 27..at + 27 + segments];
        let mut body = at + 27 + segments;
        for lace in table {
            current.extend_from_slice(&bytes[body..body + usize::from(*lace)]);
            body += usize::from(*lace);
            if *lace < 255 {
                packets.push(std::mem::take(&mut current));
            }
        }
        at = body;
    }
    (packets, granule)
}

struct OpusStream {
    head: OpusHead,
    audio: Vec<Vec<u8>>,
    granule: u64,
}

fn opus_stream(bytes: &[u8]) -> OpusStream {
    let (packets, granule) = ogg_packets(bytes);
    OpusStream {
        head: OpusHead::parse(&packets[0]).unwrap(),
        audio: packets[2..].to_vec(),
        granule,
    }
}

fn opus_decoder(stream: &OpusStream, format: SampleFormat) -> Option<OpusDecoder> {
    let mut config = OpusConfig::new(stream.head.clone(), Rational::new(1, 48_000));
    config.sample_format = format;
    library_or_skip("OpusDecoder", OpusDecoder::new(config))
}

fn opus_packets(stream: &OpusStream) -> Vec<EncodedPacket> {
    let mut at = 0i64;
    let mut out = Vec::new();
    for data in &stream.audio {
        out.push(packet(at, data));
        // 20 ms packets.
        at += 960;
    }
    out
}

fn check_opus(bytes: &[u8], expected: &[f64], format: SampleFormat, name: &str) {
    let stream = opus_stream(bytes);
    let Some(mut decoder) = opus_decoder(&stream, format) else {
        return;
    };
    let blocks = decode_all(&mut decoder, opus_packets(&stream));
    let mut flushed = Vec::new();
    decoder.flush(&mut flushed).unwrap();
    assert!(flushed.is_empty(), "{name}: libopus holds nothing to flush");

    let pre_skip = u64::from(stream.head.pre_skip);
    assert_eq!(decoder.layout(), &stream.head.layout().unwrap(), "{name}");
    assert_eq!(decoder.layout().channels(), expected.len(), "{name}");
    // The pre-skip is trimmed from the start; the last packet is not trimmed at its end.
    let total = frames(&blocks);
    let kept = stream.granule - pre_skip;
    assert!(
        total >= kept && total - kept < 960,
        "{name}: {total} frames for a stream of {kept}"
    );
    // The block that lost samples to the pre-skip starts that many ticks into its packet.
    assert_eq!(blocks[0].pts, Timestamp::new(pre_skip as i64), "{name}");
    assert_eq!(
        u64::from(blocks[0].frames),
        960 - pre_skip.min(960),
        "{name}"
    );
    let mut next = blocks[0].pts.ticks();
    for block in &blocks {
        assert_eq!(
            block.pts,
            Timestamp::new(next),
            "{name}: pts follows the frame count"
        );
        assert_eq!(
            (block.sample_rate, block.format),
            (48_000, format),
            "{name}"
        );
        next += i64::from(block.frames);
    }
    for (index, freq) in expected.iter().enumerate() {
        assert_tone(&blocks, index, *freq, expected, name);
    }
}

#[test]
fn opus_decodes_stereo_surround_and_ambisonic_streams() {
    for format in [SampleFormat::F32Interleaved, SampleFormat::I16Interleaved] {
        check_opus(OPUS_STEREO, &[FL, FR], format, "stereo");
        // Vorbis channel order: front left, centre, front right, back left, back right, LFE.
        check_opus(OPUS_51, &[FL, FC, FR, BL, BR, LFE], format, "5.1");
        check_opus(OPUS_AMBISONIC, &[FL, FR, FC, BL], format, "ambisonic");
    }
}

#[test]
fn opus_layouts_come_from_the_stream() {
    let surround = opus_stream(OPUS_51).head.layout().unwrap();
    assert_eq!(surround.roles[1], ChannelRole::FrontCenter);
    assert_eq!(surround.roles[5], ChannelRole::Lfe);
    let ambisonic = opus_stream(OPUS_AMBISONIC).head.layout().unwrap();
    assert_eq!(ambisonic, AudioLayout::ambisonic(1).unwrap());
}

#[test]
fn opus_timestamps_are_converted_once_to_the_output_time_base() {
    let stream = opus_stream(OPUS_STEREO);
    let mut config = OpusConfig::new(stream.head.clone(), Rational::new(1, 1000));
    config.output_time_base = Rational::new(1, 48_000);
    let Some(mut decoder) = library_or_skip("OpusDecoder", OpusDecoder::new(config)) else {
        return;
    };
    let mut out = Vec::new();
    // Packet 1 starts 20 ms in, which is 960 frames at 48 kHz; the packet before it covers the pre-skip.
    decoder
        .decode(packet(0, &stream.audio[0]), &mut out)
        .unwrap();
    decoder
        .decode(packet(20, &stream.audio[1]), &mut out)
        .unwrap();
    assert_eq!(out[1].pts, Timestamp::new(960));
}

#[test]
fn opus_refused_packets_come_back_untouched() {
    let stream = opus_stream(OPUS_STEREO);
    let Some(mut decoder) = opus_decoder(&stream, SampleFormat::F32Interleaved) else {
        return;
    };
    let mut out = Vec::new();
    decoder
        .decode(packet(0, &stream.audio[0]), &mut out)
        .unwrap();
    let produced = out.len();
    // Three 60 ms frames: longer than the 120 ms libopus accepts.
    for (what, data) in [
        ("empty", vec![]),
        ("over 120 ms", vec![0x1B, 0x03, 0, 0, 0, 0]),
    ] {
        let (back, err) = decoder.decode(packet(5, &data), &mut out).unwrap_err();
        assert!(matches!(err, MediaError::Corrupt(_)), "{what}: {err:?}");
        assert_eq!(
            (back.pts, back.data.as_slice()),
            (Timestamp::new(5), &data[..]),
            "{what}"
        );
        assert_eq!(out.len(), produced, "{what}");
    }
    decoder
        .decode(packet(960, &stream.audio[1]), &mut out)
        .unwrap();
    assert_eq!(out.len(), produced + 1);
}

#[test]
fn opus_downmix_to_stereo_and_ambisonic_needs_a_matrix() {
    let surround = opus_stream(OPUS_51);
    let Some(mut decoder) = opus_decoder(&surround, SampleFormat::F32Interleaved) else {
        return;
    };
    decoder.set_output_layout(AudioLayout::stereo()).unwrap();
    let blocks = decode_all(&mut decoder, opus_packets(&surround));
    assert!(blocks.iter().all(|b| b.channels == 2));
    let left = channel(&blocks, 0);
    let window = &left[left.len() / 4..left.len() * 3 / 4];
    for freq in [FL, FC, BL] {
        assert!(
            tone(window, 48_000, freq) > 0.02,
            "{freq} Hz missing from the left mix"
        );
    }

    let ambisonic = opus_stream(OPUS_AMBISONIC);
    let Some(mut decoder) = opus_decoder(&ambisonic, SampleFormat::F32Interleaved) else {
        return;
    };
    assert!(matches!(
        decoder.set_output_layout(AudioLayout::stereo()),
        Err(MediaError::Unsupported(_))
    ));
    assert_eq!(
        decoder.layout(),
        &AudioLayout::ambisonic(1).unwrap(),
        "a refused layout changes nothing"
    );
    let matrix = euhedral_media::Downmix::with_matrix(
        &AudioLayout::ambisonic(1).unwrap(),
        &AudioLayout::stereo(),
        vec![1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0],
    )
    .unwrap();
    decoder.set_downmix(matrix).unwrap();
    let blocks = decode_all(&mut decoder, opus_packets(&ambisonic));
    assert_tone(&blocks, 0, FL, &[FL, FR], "ambisonic W");
    assert_tone(&blocks, 1, FR, &[FL, FR], "ambisonic Y");
}

#[test]
fn opus_missing_library_is_unsupported_and_named() {
    let mut config = OpusConfig::new(opus_stream(OPUS_STEREO).head, Rational::new(1, 48_000));
    config.library_path = Some("/nonexistent/libopus.so.0".into());
    match OpusDecoder::new(config) {
        Err(MediaError::Unsupported(text)) => assert!(text.contains("libopus"), "{text}"),
        other => panic!("expected Unsupported, got {other:?}"),
    }
}

#[test]
fn opus_a_hand_built_head_with_a_short_mapping_is_refused_before_the_library() {
    let mut head = opus_stream(OPUS_51).head;
    head.mapping.truncate(2);
    let mut config = OpusConfig::new(head, Rational::new(1, 48_000));
    // Refused by the head check, so even an absent library is not reached.
    config.library_path = Some("/nonexistent/libopus.so.0".into());
    match OpusDecoder::new(config) {
        Err(MediaError::InvalidConfig(text)) => assert!(text.contains("mapping"), "{text}"),
        other => panic!("expected InvalidConfig, got {other:?}"),
    }
}
