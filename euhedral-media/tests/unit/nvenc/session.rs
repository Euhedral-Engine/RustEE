//! Codec-specific configuration and 4:2:2 refusal rules, run without a device.

use std::sync::atomic::Ordering;

use super::{
    BitstreamBuffer, check_reorder_caps, configure_codec_specific, validate_422_config,
    validate_host_staging_depth, validate_reorder_depth,
};
use crate::encode::{
    EncodeConfig, EncodePreset, EncodeTuning, MultiPassMode, RateControl, SplitFrameMode,
};
use crate::error::MediaError;
use crate::lock_runner::FailedLockDisposition;
use crate::nvenc::ffi::{
    NV_ENC_AV1_PROFILE_MAIN_GUID, NV_ENC_ERR_LOCK_BUSY, NV_ENC_H264_PROFILE_HIGH_422_GUID,
    NV_ENC_H264_PROFILE_HIGH_GUID, NV_ENC_HEVC_PROFILE_FREXT_GUID, NV_ENC_HEVC_PROFILE_MAIN_GUID,
    NV_ENC_HEVC_PROFILE_MAIN10_GUID, NvencConfigRaw, NvencGuid,
};
use crate::types::{ColorInfo, PixelFormat, Rational, VideoCodec};

fn profile_config(codec: VideoCodec, pixel_format: PixelFormat) -> EncodeConfig {
    EncodeConfig {
        codec,
        width: 64,
        height: 64,
        pixel_format,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::LowLatency,
        rate_control: RateControl::Cbr {
            bitrate_kbps: 1_000,
        },
        vbv_seconds: 0.25,
        gop_length: 30,
        b_frames: 0,
        repeat_headers_on_idr: true,
        split_frame: SplitFrameMode::Disabled,
        multipass: MultiPassMode::Disabled,
        bitstream_buffers: 2,
        lookahead_depth: 0,
        extra_output_delay: 0,
        intra_refresh: None,
    }
}

/// Runs the codec-specific configuration and returns the profile GUID, the chroma format idc and
/// the (input, output) bit depths it wrote.
fn configured_profile(
    codec: VideoCodec,
    pixel_format: PixelFormat,
) -> (NvencGuid, u32, (u32, u32)) {
    #[allow(unsafe_code)]
    // SAFETY: `NvencConfigRaw` is a C ABI struct of plain numerics and a zeroable union.
    let mut raw: NvencConfigRaw = unsafe { std::mem::zeroed() };
    configure_codec_specific(&mut raw, &profile_config(codec, pixel_format), 30)
        .expect("codec-specific configuration");
    #[allow(unsafe_code)]
    // SAFETY: the union member read is the one `configure_codec_specific` wrote for `codec`.
    let (chroma, depths) = unsafe {
        match codec {
            VideoCodec::H264 => {
                let h = &raw.encode_codec_config.h264;
                (h.chroma_format_idc, (h.input_bit_depth, h.output_bit_depth))
            }
            VideoCodec::Av1 => {
                let a = &raw.encode_codec_config.av1;
                (
                    (a.flags >> 7) & 0b11,
                    (a.input_bit_depth, a.output_bit_depth),
                )
            }
            _ => {
                let h = &raw.encode_codec_config.hevc;
                (
                    (h.flags >> 9) & 0b11,
                    (h.input_bit_depth, h.output_bit_depth),
                )
            }
        }
    };
    (raw.profile_guid, chroma, depths)
}

#[test]
fn nvenc_profile_guid_bytes_match_the_sdk_for_422() {
    let guid = NV_ENC_H264_PROFILE_HIGH_422_GUID;
    assert_eq!(guid.data1, 0xff32_42e9);
    assert_eq!(guid.data2, 0x613c);
    assert_eq!(guid.data3, 0x4295);
    assert_eq!(guid.data4, [0xa1, 0xe8, 0x2a, 0x7f, 0xe9, 0x4d, 0x81, 0x33]);
}

#[test]
fn nvenc_codec_configuration_picks_profile_chroma_and_depth_per_format() {
    let cases = [
        (
            VideoCodec::H264,
            PixelFormat::Nv12,
            NV_ENC_H264_PROFILE_HIGH_GUID,
            1,
            8,
        ),
        (
            VideoCodec::H264,
            PixelFormat::Nv16,
            NV_ENC_H264_PROFILE_HIGH_422_GUID,
            2,
            8,
        ),
        (
            VideoCodec::H264,
            PixelFormat::P210,
            NV_ENC_H264_PROFILE_HIGH_422_GUID,
            2,
            10,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::Nv12,
            NV_ENC_HEVC_PROFILE_MAIN_GUID,
            1,
            8,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::P010,
            NV_ENC_HEVC_PROFILE_MAIN10_GUID,
            1,
            10,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::Nv16,
            NV_ENC_HEVC_PROFILE_FREXT_GUID,
            2,
            8,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::P210,
            NV_ENC_HEVC_PROFILE_FREXT_GUID,
            2,
            10,
        ),
        (
            VideoCodec::Av1,
            PixelFormat::Nv12,
            NV_ENC_AV1_PROFILE_MAIN_GUID,
            1,
            8,
        ),
        (
            VideoCodec::Av1,
            PixelFormat::P010,
            NV_ENC_AV1_PROFILE_MAIN_GUID,
            1,
            10,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::Yuv444P8,
            NV_ENC_HEVC_PROFILE_FREXT_GUID,
            3,
            8,
        ),
    ];
    for (codec, format, guid, chroma, depth) in cases {
        let (got_guid, got_chroma, depths) = configured_profile(codec, format);
        assert!(got_guid == guid, "{codec:?} {format:?} profile GUID");
        assert_eq!(got_chroma, chroma, "{codec:?} {format:?} chroma format idc");
        assert_eq!(depths, (depth, depth), "{codec:?} {format:?} bit depths");
    }
}

#[test]
fn nvenc_422_refuses_odd_width_and_h264_lossless() {
    let mut config = profile_config(VideoCodec::H264, PixelFormat::Nv16);
    assert!(validate_422_config(&config).is_ok());
    config.width = 63;
    assert!(matches!(
        validate_422_config(&config),
        Err(MediaError::InvalidConfig(_))
    ));
    config.width = 64;
    for format in [PixelFormat::Nv16, PixelFormat::P210] {
        config.pixel_format = format;
        config.tuning = EncodeTuning::Lossless;
        assert!(
            matches!(
                validate_422_config(&config),
                Err(MediaError::Unsupported(_))
            ),
            "H.264 lossless {format:?} must be refused"
        );
    }
    config.codec = VideoCodec::Hevc;
    assert!(validate_422_config(&config).is_ok());
    let nv12 = EncodeConfig {
        tuning: EncodeTuning::Lossless,
        ..profile_config(VideoCodec::H264, PixelFormat::Nv12)
    };
    assert!(validate_422_config(&nv12).is_ok());
}

fn reorder_config(b_frames: u8, lookahead_depth: u8) -> EncodeConfig {
    EncodeConfig {
        b_frames,
        lookahead_depth,
        bitstream_buffers: 40,
        ..profile_config(VideoCodec::H264, PixelFormat::Nv12)
    }
}

#[test]
fn reorder_depth_beyond_the_sdk_range_is_refused() {
    assert!(validate_reorder_depth(&reorder_config(4, 27)).is_ok());
    assert!(matches!(
        validate_reorder_depth(&reorder_config(4, 28)),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        validate_reorder_depth(&reorder_config(0, 32)),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn reorder_caps_refuse_what_the_device_cannot_do() {
    // B-frames over the device maximum, or on a codec with none.
    assert!(check_reorder_caps(&reorder_config(2, 0), 4, true).is_ok());
    assert!(matches!(
        check_reorder_caps(&reorder_config(5, 0), 4, true),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        check_reorder_caps(&reorder_config(1, 0), 0, true),
        Err(MediaError::Unsupported(_))
    ));
    // Lookahead on a device without it.
    assert!(matches!(
        check_reorder_caps(&reorder_config(0, 8), 0, false),
        Err(MediaError::Unsupported(_))
    ));
    // Host staging too small for the inputs the encoder keeps; 0 means no host input.
    assert!(matches!(
        validate_host_staging_depth(&reorder_config(2, 3), 5),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(validate_host_staging_depth(&reorder_config(2, 3), 6).is_ok());
    assert!(validate_host_staging_depth(&reorder_config(2, 3), 0).is_ok());
}

#[test]
fn first_initialized_session_is_released_after_the_last_encoder() {
    use std::cell::Cell;

    struct Session<'a>(&'a Cell<bool>);

    impl Drop for Session<'_> {
        fn drop(&mut self) {
            self.0.set(false);
        }
    }

    let live = Cell::new(false);
    let mut keepalive = super::KeepaliveState::new();
    let open = || {
        assert!(!live.replace(true));
        Ok::<_, ()>(Session(&live))
    };

    assert!(keepalive.acquire(|| Err(())).is_err());
    keepalive.acquire(open).unwrap();
    keepalive
        .acquire::<()>(|| panic!("a second sentinel would replace the first"))
        .unwrap();
    keepalive.release();
    assert!(live.get());
    keepalive.release();
    assert!(!live.get());

    keepalive.acquire(open).unwrap();
    assert!(live.get());
    keepalive.release();
    assert!(!live.get());
}

#[test]
fn immediate_output_delay_requires_room_for_the_frame_that_releases_the_first_lock() {
    let config = EncodeConfig {
        extra_output_delay: 2,
        bitstream_buffers: 3,
        ..reorder_config(0, 0)
    };
    assert!(matches!(
        validate_host_staging_depth(&config, 2),
        Err(MediaError::InvalidConfig(_))
    ));
    assert_eq!(validate_host_staging_depth(&config, 3), Ok(()));
    assert_eq!(validate_host_staging_depth(&config, 0), Ok(()));
}

#[test]
fn a_driver_unlock_failure_disables_only_its_index() {
    let failed = BitstreamBuffer::new(std::ptr::null_mut());
    let other = BitstreamBuffer::new(std::ptr::null_mut());
    let claim = failed.try_use(0).unwrap();
    assert!(matches!(failed.try_use(0), Err(MediaError::Busy)));
    failed.record_unlock_failure(NV_ENC_ERR_LOCK_BUSY);
    let assert_terminal = || {
        assert!(matches!(
            failed.try_use(0),
            Err(MediaError::Driver {
                call: "nvEncUnlockBitstream",
                code: NV_ENC_ERR_LOCK_BUSY,
                ..
            }),
        ));
    };
    assert_terminal();
    drop(claim);
    assert_terminal();
    assert!(other.try_use(1).is_ok());
}

#[test]
fn discarding_output_clears_retry_without_reviving_a_failed_unlock() {
    let reusable = BitstreamBuffer::new(std::ptr::null_mut());
    let unavailable = BitstreamBuffer::new(std::ptr::null_mut());
    for buffer in [&reusable, &unavailable] {
        buffer.output_pending.store(true, Ordering::Release);
        assert_eq!(
            buffer.failed_lock_disposition(),
            FailedLockDisposition::Retry
        );
    }
    unavailable.record_unlock_failure(NV_ENC_ERR_LOCK_BUSY);

    reusable.discard_pending_output();
    unavailable.discard_pending_output();

    assert_eq!(
        reusable.failed_lock_disposition(),
        FailedLockDisposition::Released
    );
    assert_eq!(
        unavailable.failed_lock_disposition(),
        FailedLockDisposition::Unavailable
    );
    assert!(reusable.try_use(0).is_ok());
    assert!(matches!(
        unavailable.try_use(1),
        Err(MediaError::Driver { .. })
    ));
}

#[test]
fn a_pending_output_refuses_submission_until_discard_or_unlock() {
    let pending = BitstreamBuffer::new(std::ptr::null_mut());
    let other = BitstreamBuffer::new(std::ptr::null_mut());
    for locked in [false, true] {
        pending.output_pending.store(true, Ordering::Release);
        assert!(matches!(pending.try_submit(0), Err(MediaError::Busy)));
        assert!(other.try_submit(1).is_ok());

        let claim = locked.then(|| pending.try_use(0).unwrap());
        pending.discard_pending_output();
        if claim.is_some() {
            assert!(matches!(pending.try_submit(0), Err(MediaError::Busy)));
        }
        drop(claim);
        assert!(pending.try_submit(0).is_ok());
    }
}
