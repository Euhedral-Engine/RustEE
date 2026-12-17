//! Host-only unit and public API tests for `euhedral_media::nvdec` (no GPU required).

#![cfg(feature = "nvdec")]

use std::time::Duration;

use euhedral_media::nvdec::{
    CudaSurfaceMemoryMode, CudaSurfacePool, CudaSurfacePoolConfig, DEFAULT_EXTRA_DECODE_SURFACES,
    DEFAULT_MAX_QUEUED_DECODES, DEFAULT_OUTPUT_SURFACES, DEFAULT_PARSE_SLICE_BYTES,
    DEFAULT_PITCHED_ELEMENT_BYTES, DEFAULT_VMM_PITCH_ALIGNMENT, MAX_DECODE_SURFACES, NvdecConfig,
    NvdecDecoder, choose_decode_surface_count, codec_to_cuda, pixel_format_to_cuda,
    resolve_max_coded_size,
};
use euhedral_media::{
    CompletionClockConfig, DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS, MediaError, PixelFormat,
    SurfaceLayout, VideoCodec,
};

#[test]
fn nvdec_config_defaults_validate_and_match_constants() {
    let cfg = NvdecConfig::default();
    assert_eq!(cfg.parse_slice_bytes, DEFAULT_PARSE_SLICE_BYTES);
    assert_eq!(cfg.max_queued_decodes, DEFAULT_MAX_QUEUED_DECODES);
    assert_eq!(cfg.output_surfaces, DEFAULT_OUTPUT_SURFACES);
    assert_eq!(cfg.extra_decode_surfaces, DEFAULT_EXTRA_DECODE_SURFACES);
    assert_eq!(cfg.max_coded_width, None);
    assert_eq!(cfg.max_coded_height, None);
    assert_eq!(cfg.coded_size_round_up, 0);
    assert_eq!(cfg.surface_memory_budget_bytes, None);
    assert_eq!(
        cfg.slow_driver_call_threshold_ns,
        DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS
    );
    assert_eq!(cfg.validate(), Ok(()));

    let built = NvdecConfig::default()
        .with_max_coded_size(512, 320)
        .with_coded_size_round_up(64)
        .with_surface_memory_budget_bytes(64 * 1024 * 1024)
        .with_slow_driver_call_threshold_ns(500_000);
    assert_eq!(built.max_coded_width, Some(512));
    assert_eq!(built.max_coded_height, Some(320));
    assert_eq!(built.coded_size_round_up, 64);
    assert_eq!(built.surface_memory_budget_bytes, Some(64 * 1024 * 1024));
    assert_eq!(built.slow_driver_call_threshold_ns, 500_000);
    assert_eq!(built.validate(), Ok(()));

    let zero_slow = NvdecConfig::default().with_slow_driver_call_threshold_ns(0);
    assert_eq!(zero_slow.validate(), Ok(()));
}

#[test]
fn nvdec_config_rejects_zero_limits_and_invalid_clock() {
    let zero_slice = NvdecConfig {
        parse_slice_bytes: 0,
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_slice.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let zero_queued = NvdecConfig {
        max_queued_decodes: 0,
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_queued.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let zero_outputs = NvdecConfig {
        output_surfaces: 0,
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_outputs.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let bad_clock_alpha = NvdecConfig {
        clock_config: CompletionClockConfig {
            fall_alpha: f64::NAN,
            ..CompletionClockConfig::default()
        },
        ..NvdecConfig::default()
    };
    assert!(matches!(
        bad_clock_alpha.validate(),
        Err(MediaError::InvalidConfig(_))
    ));

    let zero_interval = NvdecConfig {
        clock_config: CompletionClockConfig {
            interval: Some(Duration::ZERO),
            ..CompletionClockConfig::default()
        },
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_interval.validate(),
        Err(MediaError::InvalidConfig(_))
    ));

    let zero_max_w = NvdecConfig {
        max_coded_width: Some(0),
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_max_w.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let zero_max_h = NvdecConfig {
        max_coded_height: Some(0),
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_max_h.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let zero_budget = NvdecConfig {
        surface_memory_budget_bytes: Some(0),
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_budget.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));
}

#[test]
fn resolve_max_coded_size_handles_rounding_config_clamping_and_caps() {
    // Plain passthrough when no max and no rounding are set.
    assert_eq!(
        resolve_max_coded_size(256, 160, None, None, 0, 4096, 4096),
        Ok((256, 160))
    );

    // Explicit configured maximums above stream size are preserved within GPU caps.
    assert_eq!(
        resolve_max_coded_size(256, 160, Some(512), Some(320), 0, 4096, 4096),
        Ok((512, 320))
    );

    // Configured maximums smaller than stream coded size clamp up to coded size.
    assert_eq!(
        resolve_max_coded_size(1920, 1080, Some(640), Some(480), 0, 4096, 4096),
        Ok((1920, 1080))
    );

    // Configured maximums exceeding GPU caps clamp down to GPU caps.
    assert_eq!(
        resolve_max_coded_size(1920, 1080, Some(8192), Some(8192), 0, 4096, 2304),
        Ok((4096, 2304))
    );

    // Rounding up to a multiple of granularity, combined with optional configured max.
    assert_eq!(
        resolve_max_coded_size(257, 161, None, None, 64, 4096, 4096),
        Ok((320, 192))
    );
    assert_eq!(
        resolve_max_coded_size(256, 160, Some(512), Some(200), 128, 4096, 4096),
        Ok((512, 256))
    );
    assert_eq!(
        resolve_max_coded_size(256, 160, None, None, 1, 4096, 4096),
        Ok((256, 160))
    );

    // Rounding overflow falls back to GPU cap cleanly without panicking.
    assert_eq!(
        resolve_max_coded_size(u32::MAX - 5, 160, None, None, 64, u32::MAX, 4096),
        Ok((u32::MAX, 192))
    );

    // Stream exceeding GPU caps is refused with Unsupported.
    assert!(matches!(
        resolve_max_coded_size(4097, 1080, None, None, 0, 4096, 4096),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        resolve_max_coded_size(1920, 4097, None, None, 0, 4096, 4096),
        Err(MediaError::Unsupported(_))
    ));

    // Zero coded dimensions are refused as Corrupt.
    assert!(matches!(
        resolve_max_coded_size(0, 160, None, None, 0, 4096, 4096),
        Err(MediaError::Corrupt(_))
    ));
    assert!(matches!(
        resolve_max_coded_size(256, 0, None, None, 0, 4096, 4096),
        Err(MediaError::Corrupt(_))
    ));
}

#[test]
fn choose_decode_surface_count_respects_budget_formats_bounds_and_overflow() {
    // Unbounded: returns min + extra clamped to MAX_DECODE_SURFACES.
    assert_eq!(
        choose_decode_surface_count(5, 4, 4, 1920, 1080, PixelFormat::Nv12, None),
        9
    );
    assert_eq!(
        choose_decode_surface_count(16, 30, 4, 1920, 1080, PixelFormat::Nv12, None),
        MAX_DECODE_SURFACES
    );

    // 1920x1080 NV12 = 1920 * 1080 * 3 / 2 = 3_110_400 bytes per surface.
    let nv12_1080p = 1920u64 * 1080 * 3 / 2;
    assert_eq!(nv12_1080p, 3_110_400);

    // Mid-range cut: budget fits 12 total surfaces minus 4 output surfaces = 8 decode surfaces.
    assert_eq!(
        choose_decode_surface_count(
            5,
            10,
            4,
            1920,
            1080,
            PixelFormat::Nv12,
            Some(nv12_1080p * 12)
        ),
        8
    );

    // Tiny budget never drops below min_surfaces.
    assert_eq!(
        choose_decode_surface_count(5, 10, 4, 1920, 1080, PixelFormat::Nv12, Some(1024)),
        5
    );
    assert_eq!(
        choose_decode_surface_count(
            5,
            10,
            4,
            1920,
            1080,
            PixelFormat::Nv12,
            Some(nv12_1080p * 4)
        ),
        5
    );

    // Huge budget caps at requested (min + extra), never exceeding MAX_DECODE_SURFACES.
    assert_eq!(
        choose_decode_surface_count(5, 10, 4, 1920, 1080, PixelFormat::Nv12, Some(u64::MAX)),
        15
    );
    assert_eq!(
        choose_decode_surface_count(20, 20, 4, 1920, 1080, PixelFormat::Nv12, Some(u64::MAX)),
        MAX_DECODE_SURFACES
    );

    // 8-bit 4:2:0 vs 10-bit 4:2:0 (2x) vs 8-bit 4:4:4 (2x) vs 10-bit 4:4:4 (4x) on same budget.
    let budget_24_nv12 = nv12_1080p * 24;
    // NV12: 24 - 4 = 20, capped at requested 18.
    assert_eq!(
        choose_decode_surface_count(
            4,
            14,
            4,
            1920,
            1080,
            PixelFormat::Nv12,
            Some(budget_24_nv12)
        ),
        18
    );
    // P010: 12 - 4 = 8.
    assert_eq!(
        choose_decode_surface_count(
            4,
            14,
            4,
            1920,
            1080,
            PixelFormat::P010,
            Some(budget_24_nv12)
        ),
        8
    );
    // Yuv444P8: 12 - 4 = 8.
    assert_eq!(
        choose_decode_surface_count(
            4,
            14,
            4,
            1920,
            1080,
            PixelFormat::Yuv444P8,
            Some(budget_24_nv12)
        ),
        8
    );
    // Yuv444P10: 6 - 4 = 2 -> floored at min_surfaces = 4.
    assert_eq!(
        choose_decode_surface_count(
            4,
            14,
            4,
            1920,
            1080,
            PixelFormat::Yuv444P10,
            Some(budget_24_nv12)
        ),
        4
    );

    // P012 sizes as P010 and Yuv444P12 as Yuv444P10.
    for (twelve, ten) in [
        (PixelFormat::P012, PixelFormat::P010),
        (PixelFormat::Yuv444P12, PixelFormat::Yuv444P10),
    ] {
        assert_eq!(
            choose_decode_surface_count(4, 14, 4, 1920, 1080, twelve, Some(budget_24_nv12)),
            choose_decode_surface_count(4, 14, 4, 1920, 1080, ten, Some(budget_24_nv12)),
        );
    }

    // Odd height rounds up to even before computing surface bytes (1081 -> 1082).
    let nv12_1081 = 1920u64 * 1082 * 3 / 2;
    assert_eq!(
        choose_decode_surface_count(4, 10, 2, 1920, 1081, PixelFormat::Nv12, Some(nv12_1081 * 8)),
        6
    );

    // Overflow safety and defensive bounds never panic.
    assert_eq!(
        choose_decode_surface_count(
            6,
            10,
            4,
            u32::MAX,
            u32::MAX,
            PixelFormat::Yuv444P10,
            Some(u64::MAX)
        ),
        6
    );
    assert_eq!(
        choose_decode_surface_count(
            6,
            10,
            4,
            u32::MAX,
            u32::MAX,
            PixelFormat::Nv12,
            Some(u64::MAX)
        ),
        6
    );
    assert_eq!(
        choose_decode_surface_count(0, 0, 4, 1920, 1080, PixelFormat::Nv12, Some(1)),
        1
    );
    assert_eq!(
        choose_decode_surface_count(40, 10, 4, 1920, 1080, PixelFormat::Nv12, Some(1)),
        MAX_DECODE_SURFACES
    );
}

#[test]
fn cuda_surface_pool_config_validates_alignment_and_element_size() {
    let cfg = CudaSurfacePoolConfig::default();
    assert_eq!(cfg.memory_mode, CudaSurfaceMemoryMode::Pitched);
    assert_eq!(cfg.vmm_pitch_alignment, DEFAULT_VMM_PITCH_ALIGNMENT);
    assert_eq!(cfg.pitched_element_bytes, DEFAULT_PITCHED_ELEMENT_BYTES);
    assert_eq!(cfg.validate(), Ok(()));

    for bad_align in [0, 3, 255, 300] {
        let bad = CudaSurfacePoolConfig {
            vmm_pitch_alignment: bad_align,
            ..CudaSurfacePoolConfig::default()
        };
        assert!(
            matches!(bad.validate(), Err(MediaError::InvalidConfig(_))),
            "expected InvalidConfig for vmm_pitch_alignment={bad_align}"
        );
    }

    for bad_elem in [0, 1, 2, 12, 32] {
        let bad = CudaSurfacePoolConfig {
            pitched_element_bytes: bad_elem,
            ..CudaSurfacePoolConfig::default()
        };
        assert!(
            matches!(bad.validate(), Err(MediaError::InvalidConfig(_))),
            "expected InvalidConfig for pitched_element_bytes={bad_elem}"
        );
    }

    for good_elem in [4, 8, 16] {
        let good = CudaSurfacePoolConfig {
            memory_mode: CudaSurfaceMemoryMode::VmmExportable,
            vmm_pitch_alignment: 256,
            pitched_element_bytes: good_elem,
        };
        assert_eq!(good.validate(), Ok(()));
    }
}

#[test]
fn public_codec_and_pixel_format_helpers_match_expected_discriminants() {
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg1), Ok(0));
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg2), Ok(1));
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg4), Ok(2));
    assert_eq!(codec_to_cuda(VideoCodec::Vc1), Ok(3));
    assert_eq!(codec_to_cuda(VideoCodec::H264), Ok(4));
    assert_eq!(codec_to_cuda(VideoCodec::Jpeg), Ok(5));
    assert_eq!(codec_to_cuda(VideoCodec::Hevc), Ok(8));
    assert_eq!(codec_to_cuda(VideoCodec::Vp8), Ok(9));
    assert_eq!(codec_to_cuda(VideoCodec::Vp9), Ok(10));
    assert_eq!(codec_to_cuda(VideoCodec::Av1), Ok(11));

    assert_eq!(pixel_format_to_cuda(PixelFormat::Nv12), Ok(0));
    assert_eq!(pixel_format_to_cuda(PixelFormat::P010), Ok(1));
    assert_eq!(pixel_format_to_cuda(PixelFormat::Yuv444P8), Ok(2));
    assert_eq!(pixel_format_to_cuda(PixelFormat::Yuv444P10), Ok(3));
    assert_eq!(pixel_format_to_cuda(PixelFormat::P012), Ok(1));
    assert_eq!(pixel_format_to_cuda(PixelFormat::Yuv444P12), Ok(3));
    assert_eq!(pixel_format_to_cuda(PixelFormat::Nv16), Ok(4));
    assert_eq!(pixel_format_to_cuda(PixelFormat::P210), Ok(5));
    for unsupported in [
        PixelFormat::Rgba8,
        PixelFormat::Bgra8,
        PixelFormat::Rgba10,
        PixelFormat::Bgra10,
        PixelFormat::Iyuv,
    ] {
        assert!(
            matches!(
                pixel_format_to_cuda(unsupported),
                Err(MediaError::Unsupported(_))
            ),
            "expected Unsupported for {unsupported:?}"
        );
    }
}

#[test]
fn nvdec_public_types_satisfy_thread_safety_bounds() {
    fn assert_send<T: Send>() {}
    fn assert_send_sync<T: Send + Sync>() {}

    assert_send_sync::<CudaSurfaceMemoryMode>();
    assert_send_sync::<CudaSurfacePoolConfig>();
    assert_send_sync::<CudaSurfacePool>();
    assert_send_sync::<NvdecConfig>();
    assert_send::<NvdecDecoder>();
}

#[test]
fn surface_layout_with_pitch_handles_aligned_and_odd_dimensions() {
    let layout = SurfaceLayout::with_pitch(63, 47, PixelFormat::Nv12, 512).expect("valid layout");
    let y = layout.pitched.plane(0).expect("Y plane");
    let uv = layout.pitched.plane(1).expect("UV plane");
    assert_eq!(y.pitch(), 512);
    assert_eq!(y.row_bytes(), 63);
    assert_eq!(y.rows(), 47);
    assert_eq!(uv.offset(), 512 * 47);
    assert_eq!(uv.pitch(), 512);
    assert_eq!(uv.row_bytes(), 64);
    assert_eq!(uv.rows(), 24);

    // 4:2:2 chroma keeps the full luma height; P210 carries 16-bit words.
    let nv16 = SurfaceLayout::with_pitch(63, 47, PixelFormat::Nv16, 512).expect("NV16 layout");
    let uv = nv16.pitched.plane(1).expect("NV16 UV plane");
    assert_eq!(nv16.pitched.plane(0).expect("Y plane").row_bytes(), 63);
    assert_eq!((uv.offset(), uv.row_bytes(), uv.rows()), (512 * 47, 64, 47));
    let p210 = SurfaceLayout::with_pitch(63, 47, PixelFormat::P210, 512).expect("P210 layout");
    let uv = p210.pitched.plane(1).expect("P210 UV plane");
    assert_eq!(p210.pitched.plane(0).expect("Y plane").row_bytes(), 126);
    assert_eq!(
        (uv.offset(), uv.row_bytes(), uv.rows()),
        (512 * 47, 128, 47)
    );
    assert_eq!(p210.pitched.total_bytes(), 512 * 47 * 2);

    assert!(matches!(
        SurfaceLayout::with_pitch(63, 47, PixelFormat::Nv12, 63),
        Err(MediaError::Layout(_))
    ));
    assert!(matches!(
        SurfaceLayout::with_pitch(0, 47, PixelFormat::Nv12, 512),
        Err(MediaError::InvalidConfig(_))
    ));

    // Rgba10 and Bgra10 share the 1-plane 4 bytes/pixel packed layout.
    for fmt in [PixelFormat::Rgba10, PixelFormat::Bgra10] {
        let tight = SurfaceLayout::tight(64, 32, fmt).expect("tight 10-bit RGB");
        assert_eq!(tight.pitched.planes().len(), 1);
        let p0 = tight.pitched.plane(0).expect("plane 0");
        assert_eq!(p0.row_bytes(), 256);
        assert_eq!(p0.pitch(), 256);
        assert_eq!(p0.rows(), 32);

        let pitched = SurfaceLayout::with_pitch(64, 32, fmt, 512).expect("pitched 10-bit RGB");
        let p0 = pitched.pitched.plane(0).expect("plane 0");
        assert_eq!(p0.pitch(), 512);
        assert_eq!(p0.row_bytes(), 256);
        assert_eq!(pitched.pitched.total_bytes(), 512 * 32);
    }

    for (twelve, ten) in [
        (PixelFormat::P012, PixelFormat::P010),
        (PixelFormat::Yuv444P12, PixelFormat::Yuv444P10),
    ] {
        let twelve_layout = SurfaceLayout::tight(63, 47, twelve).expect("tight 12-bit");
        let ten_layout = SurfaceLayout::tight(63, 47, ten).expect("tight 10-bit");
        assert_eq!(twelve_layout.pixel_format, twelve);
        assert_eq!(twelve_layout.pitched, ten_layout.pitched);
    }

    // Iyuv uses 3 planes with U/V pitch equal to half the luma pitch.
    let iyuv_tight = SurfaceLayout::tight(64, 48, PixelFormat::Iyuv).expect("tight Iyuv");
    assert_eq!(iyuv_tight.pitched.planes().len(), 3);
    assert_eq!(iyuv_tight.pitched.plane(0).unwrap().row_bytes(), 64);
    assert_eq!(iyuv_tight.pitched.plane(0).unwrap().rows(), 48);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().offset(), 64 * 48);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().pitch(), 32);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().row_bytes(), 32);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().rows(), 24);
    assert_eq!(
        iyuv_tight.pitched.plane(2).unwrap().offset(),
        64 * 48 + 32 * 24
    );
    assert_eq!(iyuv_tight.pitched.total_bytes(), 64 * 48 + 2 * 32 * 24);

    let iyuv_pitched =
        SurfaceLayout::with_pitch(63, 47, PixelFormat::Iyuv, 512).expect("pitched Iyuv");
    let y = iyuv_pitched.pitched.plane(0).unwrap();
    let u = iyuv_pitched.pitched.plane(1).unwrap();
    let v = iyuv_pitched.pitched.plane(2).unwrap();
    assert_eq!(
        (y.offset(), y.pitch(), y.row_bytes(), y.rows()),
        (0, 512, 63, 47)
    );
    assert_eq!(
        (u.offset(), u.pitch(), u.row_bytes(), u.rows()),
        (512 * 47, 256, 32, 24)
    );
    assert_eq!(
        (v.offset(), v.pitch(), v.row_bytes(), v.rows()),
        (512 * 47 + 256 * 24, 256, 32, 24)
    );
    assert_eq!(iyuv_pitched.pitched.total_bytes(), 512 * (47 + 24));

    // Odd luma pitch for Iyuv is refused cleanly.
    assert!(matches!(
        SurfaceLayout::with_pitch(64, 48, PixelFormat::Iyuv, 65),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains("65")
    ));
}
