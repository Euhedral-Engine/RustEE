use std::time::Duration;

use euhedral_media::fake::{FakeAudioDecoder, FakeAudioEncoder};
use euhedral_media::{
    AudioDecoder, AudioEncoder, AudioFormat, AudioLayout, ChannelRole, ColorInfo, EncodePreset,
    EncodeTuning, EncodedPacket, MediaBuf, MediaBufPool, MediaError, MultiPassMode, PcmBlock,
    PixelFormat, Rational, SampleFormat, SplitFrameMode, Timestamp, VideoCodec,
};

#[test]
fn enum_discriminants_round_trip() {
    for codec in [
        VideoCodec::H264,
        VideoCodec::Hevc,
        VideoCodec::Av1,
        VideoCodec::Vp9,
        VideoCodec::Mpeg1,
        VideoCodec::Mpeg2,
        VideoCodec::Mpeg4,
        VideoCodec::Vc1,
        VideoCodec::Vp8,
        VideoCodec::Jpeg,
    ] {
        assert_eq!(VideoCodec::from_u8(codec.as_u8()), Some(codec));
    }
    assert_eq!(VideoCodec::H264.as_u8(), 1);
    assert_eq!(VideoCodec::Hevc.as_u8(), 2);
    assert_eq!(VideoCodec::Av1.as_u8(), 3);
    assert_eq!(VideoCodec::Vp9.as_u8(), 4);
    assert_eq!(VideoCodec::Mpeg1.as_u8(), 5);
    assert_eq!(VideoCodec::Mpeg2.as_u8(), 6);
    assert_eq!(VideoCodec::Mpeg4.as_u8(), 7);
    assert_eq!(VideoCodec::Vc1.as_u8(), 8);
    assert_eq!(VideoCodec::Vp8.as_u8(), 9);
    assert_eq!(VideoCodec::Jpeg.as_u8(), 10);
    assert_eq!(VideoCodec::from_u8(0), None);
    assert_eq!(VideoCodec::from_u8(11), None);
    assert_eq!(VideoCodec::from_u8(99), None);

    for fmt in [
        PixelFormat::Nv12,
        PixelFormat::P010,
        PixelFormat::Rgba8,
        PixelFormat::Bgra8,
        PixelFormat::Yuv444P8,
        PixelFormat::Yuv444P10,
        PixelFormat::Rgba10,
        PixelFormat::Bgra10,
        PixelFormat::Iyuv,
        PixelFormat::P012,
        PixelFormat::Yuv444P12,
        PixelFormat::Nv16,
        PixelFormat::P210,
    ] {
        assert_eq!(PixelFormat::from_u8(fmt.as_u8()), Some(fmt));
    }
    assert_eq!(PixelFormat::Rgba10.as_u8(), 7);
    assert_eq!(PixelFormat::Bgra10.as_u8(), 8);
    assert_eq!(PixelFormat::Iyuv.as_u8(), 9);
    assert_eq!(PixelFormat::P012.as_u8(), 10);
    assert_eq!(PixelFormat::Yuv444P12.as_u8(), 11);
    assert_eq!(PixelFormat::Nv16.as_u8(), 12);
    assert_eq!(PixelFormat::P210.as_u8(), 13);
    assert_eq!(PixelFormat::from_u8(0), None);
    assert_eq!(PixelFormat::from_u8(14), None);

    assert_eq!(PixelFormat::Nv12.plane_count(), 2);
    assert_eq!(PixelFormat::Nv12.bytes_per_sample(), 1);
    assert_eq!(PixelFormat::P010.plane_count(), 2);
    assert_eq!(PixelFormat::P010.bytes_per_sample(), 2);
    assert_eq!(PixelFormat::Rgba8.plane_count(), 1);
    assert_eq!(PixelFormat::Rgba8.bytes_per_sample(), 1);
    assert_eq!(PixelFormat::Bgra8.plane_count(), 1);
    assert_eq!(PixelFormat::Bgra8.bytes_per_sample(), 1);
    assert_eq!(PixelFormat::Yuv444P8.plane_count(), 3);
    assert_eq!(PixelFormat::Yuv444P8.bytes_per_sample(), 1);
    assert_eq!(PixelFormat::Yuv444P10.plane_count(), 3);
    assert_eq!(PixelFormat::Yuv444P10.bytes_per_sample(), 2);
    assert_eq!(PixelFormat::P012.plane_count(), 2);
    assert_eq!(PixelFormat::P012.bytes_per_sample(), 2);
    assert_eq!(PixelFormat::Yuv444P12.plane_count(), 3);
    assert_eq!(PixelFormat::Yuv444P12.bytes_per_sample(), 2);
    assert_eq!(PixelFormat::Nv16.plane_count(), 2);
    assert_eq!(PixelFormat::Nv16.bytes_per_sample(), 1);
    assert_eq!(PixelFormat::P210.plane_count(), 2);
    assert_eq!(PixelFormat::P210.bytes_per_sample(), 2);
    assert_eq!(PixelFormat::Rgba10.plane_count(), 1);
    assert_eq!(PixelFormat::Rgba10.bytes_per_sample(), 2);
    assert_eq!(PixelFormat::Bgra10.plane_count(), 1);
    assert_eq!(PixelFormat::Bgra10.bytes_per_sample(), 2);
    assert_eq!(PixelFormat::Iyuv.plane_count(), 3);
    assert_eq!(PixelFormat::Iyuv.bytes_per_sample(), 1);

    for sf in [
        SampleFormat::I16Interleaved,
        SampleFormat::F32Interleaved,
        SampleFormat::F32Planar,
    ] {
        assert_eq!(SampleFormat::from_u8(sf.as_u8()), Some(sf));
    }
    assert_eq!(SampleFormat::from_u8(0), None);
    assert_eq!(SampleFormat::I16Interleaved.bytes_per_sample(), 2);
    assert_eq!(SampleFormat::F32Interleaved.bytes_per_sample(), 4);
    assert_eq!(SampleFormat::F32Planar.bytes_per_sample(), 4);

    for preset in [
        EncodePreset::P1,
        EncodePreset::P2,
        EncodePreset::P3,
        EncodePreset::P4,
        EncodePreset::P5,
        EncodePreset::P6,
        EncodePreset::P7,
    ] {
        assert_eq!(EncodePreset::from_u8(preset.as_u8()), Some(preset));
    }
    assert_eq!(EncodePreset::from_u8(0), None);

    for tuning in [
        EncodeTuning::HighQuality,
        EncodeTuning::LowLatency,
        EncodeTuning::UltraLowLatency,
        EncodeTuning::Lossless,
    ] {
        assert_eq!(EncodeTuning::from_u8(tuning.as_u8()), Some(tuning));
    }
    assert_eq!(EncodeTuning::from_u8(9), None);

    for mode in [
        SplitFrameMode::Auto,
        SplitFrameMode::Disabled,
        SplitFrameMode::ForcedTwo,
    ] {
        assert_eq!(SplitFrameMode::from_u8(mode.as_u8()), Some(mode));
    }
    assert_eq!(SplitFrameMode::from_u8(9), None);

    for mp in [
        MultiPassMode::Disabled,
        MultiPassMode::QuarterResolution,
        MultiPassMode::FullResolution,
    ] {
        assert_eq!(MultiPassMode::from_u8(mp.as_u8()), Some(mp));
    }
    assert_eq!(MultiPassMode::from_u8(9), None);
}

#[test]
fn color_info_and_rational_behavior() {
    assert_eq!(ColorInfo::default(), ColorInfo::BT709);
    assert!(!ColorInfo::BT709.is_hdr());

    let pq = ColorInfo {
        primaries: 9,
        transfer: 16,
        matrix: 9,
        full_range: false,
        bit_depth: 10,
    };
    assert!(pq.is_hdr());

    let hlg = ColorInfo { transfer: 18, ..pq };
    assert!(hlg.is_hdr());

    let r60 = Rational::new(60, 1);
    assert!((r60.as_f64() - 60.0).abs() < 1e-9);
    assert_eq!(r60.frame_interval(), Some(Duration::from_nanos(16_666_666)));

    let ntsc = Rational::new(30_000, 1001);
    assert_eq!(
        ntsc.frame_interval(),
        Some(Duration::from_nanos(33_366_666))
    );

    assert_eq!(Rational::new(60, 0).as_f64(), 0.0);
    assert_eq!(Rational::new(60, 0).frame_interval(), None);
    assert_eq!(Rational::new(0, 1).frame_interval(), None);
    // Rates exceeding 1 GHz clamp to a 1 ns non-zero interval instead of truncating to zero.
    assert_eq!(
        Rational::new(2_000_000_000, 1).frame_interval(),
        Some(Duration::from_nanos(1))
    );
}

#[test]
fn audio_layout_surround_and_ambisonic_detection() {
    assert!(ChannelRole::FrontLeft.is_speaker());
    assert!(ChannelRole::Lfe.is_speaker());
    assert!(!ChannelRole::Ambisonic(0).is_speaker());
    assert!(!ChannelRole::Other.is_speaker());

    let mono = AudioLayout::mono();
    assert!(!mono.is_surround());
    assert_eq!(mono.ambisonic_order(), None);

    let stereo = AudioLayout::stereo();
    assert!(!stereo.is_surround());
    assert_eq!(stereo.ambisonic_order(), None);

    let surround_51 = AudioLayout::new(vec![
        ChannelRole::FrontLeft,
        ChannelRole::FrontRight,
        ChannelRole::FrontCenter,
        ChannelRole::Lfe,
        ChannelRole::BackLeft,
        ChannelRole::BackRight,
    ]);
    assert!(surround_51.is_surround());
    assert_eq!(surround_51.ambisonic_order(), None);

    for order in 0..=3u8 {
        let amb = AudioLayout::ambisonic(order).expect("valid ambisonic order");
        assert_eq!(amb.channels(), usize::from(order + 1).pow(2));
        assert!(!amb.is_surround());
        assert_eq!(amb.ambisonic_order(), Some(order));
    }

    // Non-square ambisonic channel count is not a valid full-sphere order.
    let partial_amb = AudioLayout::new(vec![
        ChannelRole::Ambisonic(0),
        ChannelRole::Ambisonic(1),
        ChannelRole::Ambisonic(2),
    ]);
    assert_eq!(partial_amb.ambisonic_order(), None);

    // Order > 15 overflows 256 ACN u8 slots.
    assert!(matches!(
        AudioLayout::ambisonic(16),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn media_buf_pool_reuses_capacity_and_drops_oversized_buffers() {
    assert!(matches!(
        MediaBufPool::new(0, 64),
        Err(MediaError::InvalidConfig(_))
    ));

    let pool = MediaBufPool::with_max_retained(4, 256, 1024).expect("valid pool");
    let mut b1 = pool.acquire();
    assert!(b1.is_empty());
    assert!(b1.capacity() >= 256);
    b1.as_mut_vec().extend_from_slice(&[1, 2, 3, 4]);
    let ptr1 = b1.as_slice().as_ptr();
    drop(b1);

    // Next acquire with no contention reuses the exact returned allocation, cleared.
    let b2 = pool.acquire();
    assert!(b2.is_empty());
    assert_eq!(b2.as_slice().as_ptr(), ptr1);
    drop(b2);

    // Oversized buffer beyond max_retained_capacity is dropped on return rather than pooled.
    let mut big = pool.acquire();
    big.as_mut_vec().resize(2048, 0xAB);
    let big_cap = big.capacity();
    drop(big);

    let fresh = pool.acquire();
    assert!(fresh.capacity() < big_cap);

    // Unpooled buffer round-trip.
    let unpooled = MediaBuf::from_vec(vec![9, 8, 7]);
    assert_eq!(unpooled.as_slice(), &[9, 8, 7]);
    assert_eq!(unpooled.into_vec(), vec![9, 8, 7]);
}

#[test]
fn fake_audio_codecs_decode_encode_and_refuse_untouched() {
    let format = AudioFormat {
        sample_rate: 48_000,
        channels: 2,
        format: SampleFormat::F32Interleaved,
        layout: AudioLayout::stereo(),
    };

    let mut dec = FakeAudioDecoder::new();
    let pkt = EncodedPacket {
        pts: Timestamp(10),
        dts: Timestamp(10),
        key: true,
        data: MediaBuf::from_slice(&[0u8; 32]),
    };
    let mut pcm_out = Vec::new();
    // Unconfigured refusal returns packet untouched.
    let (returned, err) = dec.decode(pkt, &mut pcm_out).unwrap_err();
    assert!(matches!(err, MediaError::InvalidConfig(_)));
    assert_eq!(returned.pts, Timestamp(10));
    assert_eq!(returned.data.len(), 32);

    dec.configure(&format).expect("configure ok");
    assert_eq!(dec.layout(), &AudioLayout::stereo());

    dec.set_busy(true);
    let (returned, err) = dec.decode(returned, &mut pcm_out).unwrap_err();
    assert_eq!(err, MediaError::Busy);
    assert_eq!(returned.data.len(), 32);

    dec.set_busy(false);
    dec.decode(returned, &mut pcm_out).expect("decode ok");
    assert_eq!(pcm_out.len(), 1);
    assert_eq!(pcm_out[0].frames, 4); // 32 bytes / (2 ch * 4 bytes)

    dec.set_output_layout(AudioLayout::mono())
        .expect("set mono output");
    assert_eq!(dec.layout(), &AudioLayout::mono());

    let mut enc = FakeAudioEncoder::new();
    enc.configure(&format).expect("enc configure ok");
    let block = PcmBlock {
        pts: Timestamp(20),
        sample_rate: 48_000,
        channels: 2,
        frames: 4,
        format: SampleFormat::F32Interleaved,
        data: MediaBuf::from_slice(&[5u8; 32]),
    };
    let mut pkt_out = Vec::new();
    enc.encode(block, &mut pkt_out).expect("encode ok");
    assert_eq!(pkt_out.len(), 1);
    assert_eq!(pkt_out[0].pts, Timestamp(20));
    assert_eq!(pkt_out[0].data.as_slice(), &[5u8; 32]);
}
