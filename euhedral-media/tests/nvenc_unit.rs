//! Host-only unit and public API tests for `euhedral_media::nvenc` (no GPU required).

#![cfg(feature = "nvenc")]

use euhedral_media::nvenc::{
    DEFAULT_HOST_STAGING_SLOTS, DEFAULT_PITCHED_ELEMENT_BYTES, NVENCODE_LIBRARY,
    NvencBitstreamLocker, NvencConfig, NvencEncoder, NvencGuid, NvencSurfaceRegistration,
    codec_to_nvenc_guid, pixel_format_to_nvenc, validate_codec_pixel_format,
};
use euhedral_media::{MediaError, PixelFormat, SurfaceLayout, VideoCodec};
use euhedral_memory::{PitchedLayout, PlaneLayout};

#[test]
fn nvenc_config_defaults_validate_and_reject_invalid_element_bytes() {
    let cfg = NvencConfig::default();
    assert_eq!(cfg.host_staging_slots, DEFAULT_HOST_STAGING_SLOTS);
    assert_eq!(cfg.pitched_element_bytes, DEFAULT_PITCHED_ELEMENT_BYTES);
    assert_eq!(cfg.validate(), Ok(()));

    let zero_staging = NvencConfig {
        host_staging_slots: 0,
        pitched_element_bytes: 8,
    };
    assert_eq!(zero_staging.validate(), Ok(()));

    for bad in [0, 1, 2, 12, 32] {
        let cfg = NvencConfig {
            pitched_element_bytes: bad,
            ..NvencConfig::default()
        };
        assert!(
            matches!(cfg.validate(), Err(MediaError::InvalidConfig(ref msg)) if msg.contains(&bad.to_string())),
            "expected InvalidConfig naming rejected value {bad}"
        );
    }
}

#[test]
fn nvenc_surface_registration_validates_pointer_pitch_and_layout() {
    let layout = SurfaceLayout::with_pitch(64, 64, PixelFormat::Nv12, 512).expect("valid layout");
    let valid = NvencSurfaceRegistration {
        slot: 0,
        device_ptr: 0x1000,
        layout,
    };
    assert_eq!(valid.validate(), Ok(512));

    let null_ptr = NvencSurfaceRegistration {
        device_ptr: 0,
        ..valid
    };
    assert!(matches!(
        null_ptr.validate(),
        Err(MediaError::InvalidConfig(_))
    ));

    let unaligned_pitch = SurfaceLayout::with_pitch(62, 64, PixelFormat::Nv12, 62).expect("layout");
    let bad_pitch = NvencSurfaceRegistration {
        slot: 1,
        device_ptr: 0x2000,
        layout: unaligned_pitch,
    };
    assert!(matches!(
        bad_pitch.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains("62")
    ));

    // Reject a SurfaceLayout whose `pitched` plane geometry disagrees with `(width, height, pixel_format)`.
    let single_plane = PitchedLayout::single(PlaneLayout::new(0, 512, 64, 64).expect("plane"));
    let mismatched_planes = NvencSurfaceRegistration {
        slot: 2,
        device_ptr: 0x3000,
        layout: SurfaceLayout {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            pitched: single_plane,
        },
    };
    assert!(matches!(
        mismatched_planes.validate(),
        Err(MediaError::InvalidConfig(_))
    ));

    let wrong_height_layout =
        SurfaceLayout::with_pitch(64, 32, PixelFormat::Nv12, 512).expect("layout");
    let mismatched_height = NvencSurfaceRegistration {
        slot: 3,
        device_ptr: 0x4000,
        layout: SurfaceLayout {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            pitched: wrong_height_layout.pitched,
        },
    };
    assert!(matches!(
        mismatched_height.validate(),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn nvenc_public_codec_and_pixel_format_mappings_refuse_unsupported_combinations() {
    assert!(codec_to_nvenc_guid(VideoCodec::H264).is_ok());
    assert!(codec_to_nvenc_guid(VideoCodec::Hevc).is_ok());
    assert!(codec_to_nvenc_guid(VideoCodec::Av1).is_ok());
    assert!(matches!(
        codec_to_nvenc_guid(VideoCodec::Vp9),
        Err(MediaError::Unsupported(_))
    ));

    assert!(pixel_format_to_nvenc(PixelFormat::Nv12).is_ok());
    assert!(pixel_format_to_nvenc(PixelFormat::P010).is_ok());
    assert!(pixel_format_to_nvenc(PixelFormat::Rgba8).is_ok());
    assert!(pixel_format_to_nvenc(PixelFormat::Bgra8).is_ok());
    assert!(pixel_format_to_nvenc(PixelFormat::Yuv444P8).is_ok());
    assert!(pixel_format_to_nvenc(PixelFormat::Yuv444P10).is_ok());

    assert!(validate_codec_pixel_format(VideoCodec::H264, PixelFormat::Nv12).is_ok());
    assert!(matches!(
        validate_codec_pixel_format(VideoCodec::H264, PixelFormat::P010),
        Err(MediaError::Unsupported(_))
    ));
    assert!(validate_codec_pixel_format(VideoCodec::Hevc, PixelFormat::P010).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Nv12).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::P010).is_ok());
    assert!(matches!(
        validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Yuv444P8),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Yuv444P10),
        Err(MediaError::Unsupported(_))
    ));
    assert!(!NVENCODE_LIBRARY.is_empty());
}

#[test]
fn nvenc_public_types_satisfy_thread_safety_bounds() {
    fn assert_send<T: Send>() {}
    fn assert_send_sync<T: Send + Sync>() {}

    assert_send_sync::<NvencGuid>();
    assert_send_sync::<NvencConfig>();
    assert_send_sync::<NvencSurfaceRegistration>();
    assert_send_sync::<NvencBitstreamLocker>();
    assert_send::<NvencEncoder>();
}
