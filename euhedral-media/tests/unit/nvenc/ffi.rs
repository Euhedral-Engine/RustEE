//! ABI layout, field offset, GUID, version macro, and status unit tests for NVENC FFI bindings.
//!
//! Runs without opening a GPU or loading `libnvidia-encode` / `nvEncodeAPI64.dll`.

use std::mem::{align_of, offset_of, size_of};

use super::{
    NV_ENC_BUFFER_FORMAT_ABGR, NV_ENC_BUFFER_FORMAT_ABGR10, NV_ENC_BUFFER_FORMAT_ARGB,
    NV_ENC_BUFFER_FORMAT_ARGB10, NV_ENC_BUFFER_FORMAT_IYUV, NV_ENC_BUFFER_FORMAT_NV12,
    NV_ENC_BUFFER_FORMAT_NV16, NV_ENC_BUFFER_FORMAT_P210, NV_ENC_BUFFER_FORMAT_YUV420_10BIT,
    NV_ENC_BUFFER_FORMAT_YUV444, NV_ENC_BUFFER_FORMAT_YUV444_10BIT, NV_ENC_CODEC_AV1_GUID,
    NV_ENC_CODEC_H264_GUID, NV_ENC_CODEC_HEVC_GUID, NV_ENC_CONFIG_VER,
    NV_ENC_CREATE_BITSTREAM_BUFFER_VER, NV_ENC_ERR_DEVICE_NOT_EXIST, NV_ENC_ERR_ENCODER_BUSY,
    NV_ENC_ERR_INVALID_DEVICE, NV_ENC_ERR_INVALID_ENCODERDEVICE, NV_ENC_ERR_INVALID_PARAM,
    NV_ENC_ERR_NEED_MORE_INPUT, NV_ENC_ERR_NO_ENCODE_DEVICE, NV_ENC_H264_PROFILE_HIGH_422_GUID,
    NV_ENC_H264_PROFILE_HIGH_GUID, NV_ENC_HEVC_PROFILE_FREXT_GUID, NV_ENC_HEVC_PROFILE_MAIN_GUID,
    NV_ENC_HEVC_PROFILE_MAIN10_GUID, NV_ENC_INITIALIZE_PARAMS_VER, NV_ENC_LOCK_BITSTREAM_VER,
    NV_ENC_MAP_INPUT_RESOURCE_VER, NV_ENC_OPEN_ENCODE_SESSION_EX_PARAMS_VER, NV_ENC_PIC_PARAMS_VER,
    NV_ENC_PRESET_CONFIG_VER, NV_ENC_PRESET_GUIDS, NV_ENC_RC_PARAMS_VER,
    NV_ENC_RECONFIGURE_PARAMS_VER, NV_ENC_REGISTER_RESOURCE_VER, NV_ENC_SEQUENCE_PARAM_PAYLOAD_VER,
    NV_ENC_SPLIT_AUTO_MODE, NV_ENC_SPLIT_DISABLE_MODE, NV_ENC_SPLIT_TWO_FORCED_MODE,
    NV_ENC_SUCCESS, NV_ENCODE_API_FUNCTION_LIST_VER, NVENC_INFINITE_GOPLENGTH,
    NVENCAPI_MIN_DRIVER_VERSION, NVENCAPI_VERSION, NVENCODE_LIBRARY, NvEncodeApiFunctionList,
    NvencCodecConfig, NvencCodecPicParams, NvencConfigAv1, NvencConfigH264, NvencConfigHevc,
    NvencConfigRaw, NvencCreateBitstreamBuffer, NvencGuid, NvencInitializeParams, NvencLib,
    NvencLockBitstream, NvencMapInputResource, NvencOpenEncodeSessionExParams, NvencPicParams,
    NvencPresetConfig, NvencQp, NvencRcParams, NvencReconfigureParams, NvencRegisterResource,
    NvencSequenceParamPayload, NvencVuiParameters, check_driver_api_version, codec_to_nvenc_guid,
    is_nvenc_device_fault, multipass_to_nvenc, pixel_format_to_nvenc, preset_to_guid,
    split_frame_to_nvenc, status_name, tuning_to_nvenc, validate_codec_pixel_format,
};
use crate::encode::{
    EncodeConfig, EncodePreset, EncodeTuning, MultiPassMode, RateControl, SplitFrameMode,
};
use crate::error::MediaError;
use crate::nvenc::session::configure_codec_specific;
use crate::types::{ColorInfo, Rational};
use crate::types::{PixelFormat, VideoCodec};

#[test]
fn nvenc_version_macros_and_constants_match_sdk_13_0() {
    assert_eq!(NVENCAPI_VERSION, 0x0000_000d);
    assert_eq!(NVENCAPI_MIN_DRIVER_VERSION, 0xd0);
    assert_eq!(NV_ENCODE_API_FUNCTION_LIST_VER, 0x7002_000d);
    assert_eq!(NV_ENC_OPEN_ENCODE_SESSION_EX_PARAMS_VER, 0x7001_000d);
    assert_eq!(NV_ENC_PRESET_CONFIG_VER, 0xf005_000d);
    assert_eq!(NV_ENC_CONFIG_VER, 0xf009_000d);
    assert_eq!(NV_ENC_INITIALIZE_PARAMS_VER, 0xf007_000d);
    assert_eq!(NV_ENC_RECONFIGURE_PARAMS_VER, 0xf002_000d);
    assert_eq!(NV_ENC_RC_PARAMS_VER, 0x7001_000d);
    assert_eq!(NV_ENC_PIC_PARAMS_VER, 0xf007_000d);
    assert_eq!(NV_ENC_LOCK_BITSTREAM_VER, 0xf002_000d);
    assert_eq!(NV_ENC_CREATE_BITSTREAM_BUFFER_VER, 0x7001_000d);
    assert_eq!(NV_ENC_REGISTER_RESOURCE_VER, 0x7005_000d);
    assert_eq!(NV_ENC_MAP_INPUT_RESOURCE_VER, 0x7004_000d);
    assert_eq!(NV_ENC_SEQUENCE_PARAM_PAYLOAD_VER, 0x7001_000d);
    assert_eq!(NVENC_INFINITE_GOPLENGTH, u32::MAX);

    #[cfg(windows)]
    assert_eq!(NVENCODE_LIBRARY, "nvEncodeAPI64.dll");
    #[cfg(not(windows))]
    assert_eq!(NVENCODE_LIBRARY, "libnvidia-encode.so.1");
}

#[test]
fn nvenc_status_codes_and_fault_classification_match_sdk() {
    assert_eq!(NV_ENC_SUCCESS, 0);
    assert_eq!(NV_ENC_ERR_NO_ENCODE_DEVICE, 1);
    assert_eq!(NV_ENC_ERR_INVALID_ENCODERDEVICE, 3);
    assert_eq!(NV_ENC_ERR_INVALID_DEVICE, 4);
    assert_eq!(NV_ENC_ERR_DEVICE_NOT_EXIST, 5);
    assert_eq!(NV_ENC_ERR_INVALID_PARAM, 8);
    assert_eq!(NV_ENC_ERR_NEED_MORE_INPUT, 17);
    assert_eq!(NV_ENC_ERR_ENCODER_BUSY, 18);

    assert!(is_nvenc_device_fault(NV_ENC_ERR_NO_ENCODE_DEVICE));
    assert!(is_nvenc_device_fault(NV_ENC_ERR_INVALID_ENCODERDEVICE));
    assert!(is_nvenc_device_fault(NV_ENC_ERR_INVALID_DEVICE));
    assert!(is_nvenc_device_fault(NV_ENC_ERR_DEVICE_NOT_EXIST));

    assert!(!is_nvenc_device_fault(NV_ENC_SUCCESS));
    assert!(!is_nvenc_device_fault(NV_ENC_ERR_INVALID_PARAM));
    assert!(!is_nvenc_device_fault(NV_ENC_ERR_NEED_MORE_INPUT));
    assert!(!is_nvenc_device_fault(NV_ENC_ERR_ENCODER_BUSY));

    assert_eq!(status_name(NV_ENC_SUCCESS), "NV_ENC_SUCCESS");
    assert_eq!(
        status_name(NV_ENC_ERR_NEED_MORE_INPUT),
        "NV_ENC_ERR_NEED_MORE_INPUT"
    );
    assert_eq!(status_name(999), "NV_ENC_ERR_UNKNOWN");
}

#[test]
fn nvenc_structs_match_64bit_abi() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(size_of::<NvencGuid>(), 16);
        assert_eq!(align_of::<NvencGuid>(), 4);

        assert_eq!(size_of::<NvencQp>(), 12);
        assert_eq!(align_of::<NvencQp>(), 4);

        assert_eq!(size_of::<NvencRcParams>(), 128);
        assert_eq!(align_of::<NvencRcParams>(), 4);
        assert_eq!(offset_of!(NvencRcParams, rate_control_mode), 4);
        assert_eq!(offset_of!(NvencRcParams, const_qp), 8);
        assert_eq!(offset_of!(NvencRcParams, average_bit_rate), 20);
        assert_eq!(offset_of!(NvencRcParams, max_bit_rate), 24);
        assert_eq!(offset_of!(NvencRcParams, vbv_buffer_size), 28);
        assert_eq!(offset_of!(NvencRcParams, vbv_initial_delay), 32);
        assert_eq!(offset_of!(NvencRcParams, min_qp), 40);
        assert_eq!(offset_of!(NvencRcParams, max_qp), 52);
        assert_eq!(offset_of!(NvencRcParams, initial_rc_qp), 64);
        assert_eq!(offset_of!(NvencRcParams, target_quality), 88);
        assert_eq!(offset_of!(NvencRcParams, lookahead_depth), 90);
        assert_eq!(offset_of!(NvencRcParams, qp_map_mode), 96);
        assert_eq!(offset_of!(NvencRcParams, multi_pass), 100);
        assert_eq!(offset_of!(NvencRcParams, lookahead_level), 112);
        assert_eq!(offset_of!(NvencRcParams, view_bitrate_ratios), 116);
        assert_eq!(offset_of!(NvencRcParams, reserved3), 123);
        assert_eq!(offset_of!(NvencRcParams, reserved1), 124);

        assert_eq!(size_of::<NvencVuiParameters>(), 112);
        assert_eq!(align_of::<NvencVuiParameters>(), 4);
        assert_eq!(
            offset_of!(NvencVuiParameters, video_signal_type_present_flag),
            8
        );
        assert_eq!(offset_of!(NvencVuiParameters, colour_matrix), 32);
        assert_eq!(offset_of!(NvencVuiParameters, reserved), 64);

        assert_eq!(size_of::<NvencConfigH264>(), 1792);
        assert_eq!(align_of::<NvencConfigH264>(), 8);
        assert_eq!(offset_of!(NvencConfigH264, level), 4);
        assert_eq!(offset_of!(NvencConfigH264, idr_period), 8);
        assert_eq!(offset_of!(NvencConfigH264, intra_refresh_period), 52);
        assert_eq!(offset_of!(NvencConfigH264, intra_refresh_cnt), 56);
        assert_eq!(offset_of!(NvencConfigH264, vui_parameters), 72);
        assert_eq!(offset_of!(NvencConfigH264, chroma_format_idc), 192);
        assert_eq!(offset_of!(NvencConfigH264, output_bit_depth), 212);
        assert_eq!(offset_of!(NvencConfigH264, input_bit_depth), 216);
        assert_eq!(offset_of!(NvencConfigH264, tf_level), 220);
        assert_eq!(offset_of!(NvencConfigH264, reserved1), 224);
        assert_eq!(offset_of!(NvencConfigH264, reserved2), 1280);

        assert_eq!(size_of::<NvencConfigHevc>(), 1560);
        assert_eq!(align_of::<NvencConfigHevc>(), 8);
        assert_eq!(offset_of!(NvencConfigHevc, min_cu_size), 8);
        assert_eq!(offset_of!(NvencConfigHevc, idr_period), 20);
        assert_eq!(offset_of!(NvencConfigHevc, intra_refresh_period), 24);
        assert_eq!(offset_of!(NvencConfigHevc, intra_refresh_cnt), 28);
        assert_eq!(offset_of!(NvencConfigHevc, vui_parameters), 64);
        assert_eq!(offset_of!(NvencConfigHevc, tf_level), 192);
        assert_eq!(
            offset_of!(NvencConfigHevc, disable_deblocking_filter_idc),
            196
        );
        assert_eq!(offset_of!(NvencConfigHevc, output_bit_depth), 200);
        assert_eq!(offset_of!(NvencConfigHevc, input_bit_depth), 204);
        assert_eq!(offset_of!(NvencConfigHevc, num_temporal_layers), 208);
        assert_eq!(offset_of!(NvencConfigHevc, num_views), 212);
        assert_eq!(offset_of!(NvencConfigHevc, reserved1), 216);
        assert_eq!(offset_of!(NvencConfigHevc, reserved2), 1048);

        assert_eq!(size_of::<NvencConfigAv1>(), 1552);
        assert_eq!(align_of::<NvencConfigAv1>(), 8);
        assert_eq!(offset_of!(NvencConfigAv1, idr_period), 20);
        assert_eq!(offset_of!(NvencConfigAv1, intra_refresh_period), 24);
        assert_eq!(offset_of!(NvencConfigAv1, intra_refresh_cnt), 28);
        assert_eq!(offset_of!(NvencConfigAv1, tile_widths), 48);
        assert_eq!(offset_of!(NvencConfigAv1, color_primaries), 68);
        assert_eq!(offset_of!(NvencConfigAv1, transfer_characteristics), 72);
        assert_eq!(offset_of!(NvencConfigAv1, matrix_coefficients), 76);
        assert_eq!(offset_of!(NvencConfigAv1, color_range), 80);
        assert_eq!(offset_of!(NvencConfigAv1, film_grain_params), 96);
        assert_eq!(offset_of!(NvencConfigAv1, reserved2), 44);
        assert_eq!(offset_of!(NvencConfigAv1, output_bit_depth), 112);
        assert_eq!(offset_of!(NvencConfigAv1, input_bit_depth), 116);
        assert_eq!(offset_of!(NvencConfigAv1, ltr_num_frames), 120);
        assert_eq!(offset_of!(NvencConfigAv1, num_temporal_layers), 124);
        assert_eq!(offset_of!(NvencConfigAv1, tf_level), 128);
        assert_eq!(offset_of!(NvencConfigAv1, reserved1), 132);
        assert_eq!(offset_of!(NvencConfigAv1, reserved3), 1056);

        assert_eq!(size_of::<NvencCodecConfig>(), 1792);
        assert_eq!(align_of::<NvencCodecConfig>(), 8);

        assert_eq!(size_of::<NvencConfigRaw>(), 3584);
        assert_eq!(align_of::<NvencConfigRaw>(), 8);
        assert_eq!(offset_of!(NvencConfigRaw, profile_guid), 4);
        assert_eq!(offset_of!(NvencConfigRaw, gop_length), 20);
        assert_eq!(offset_of!(NvencConfigRaw, frame_interval_p), 24);
        assert_eq!(offset_of!(NvencConfigRaw, rc_params), 40);
        assert_eq!(offset_of!(NvencConfigRaw, encode_codec_config), 168);
        assert_eq!(offset_of!(NvencConfigRaw, reserved), 1960);
        assert_eq!(offset_of!(NvencConfigRaw, reserved2), 3072);

        assert_eq!(size_of::<NvencPresetConfig>(), 5128);
        assert_eq!(align_of::<NvencPresetConfig>(), 8);
        assert_eq!(offset_of!(NvencPresetConfig, preset_cfg), 8);
        assert_eq!(offset_of!(NvencPresetConfig, reserved), 4);
        assert_eq!(offset_of!(NvencPresetConfig, reserved1), 3592);
        assert_eq!(offset_of!(NvencPresetConfig, reserved2), 4616);

        assert_eq!(size_of::<NvencInitializeParams>(), 1800);
        assert_eq!(align_of::<NvencInitializeParams>(), 8);
        assert_eq!(offset_of!(NvencInitializeParams, encode_guid), 4);
        assert_eq!(offset_of!(NvencInitializeParams, preset_guid), 20);
        assert_eq!(offset_of!(NvencInitializeParams, encode_width), 36);
        assert_eq!(offset_of!(NvencInitializeParams, enable_ptd), 64);
        assert_eq!(offset_of!(NvencInitializeParams, priv_data_size), 72);
        assert_eq!(offset_of!(NvencInitializeParams, encode_config), 88);
        assert_eq!(offset_of!(NvencInitializeParams, max_encode_width), 96);
        assert_eq!(offset_of!(NvencInitializeParams, tuning_info), 136);
        assert_eq!(offset_of!(NvencInitializeParams, buffer_format), 140);
        assert_eq!(offset_of!(NvencInitializeParams, reserved), 76);
        assert_eq!(offset_of!(NvencInitializeParams, reserved1), 152);
        assert_eq!(offset_of!(NvencInitializeParams, reserved2), 1288);

        assert_eq!(size_of::<NvencReconfigureParams>(), 1816);
        assert_eq!(align_of::<NvencReconfigureParams>(), 8);
        assert_eq!(offset_of!(NvencReconfigureParams, reserved), 4);
        assert_eq!(offset_of!(NvencReconfigureParams, re_init_encode_params), 8);
        assert_eq!(offset_of!(NvencReconfigureParams, reserved2), 1812);

        assert_eq!(size_of::<NvencCreateBitstreamBuffer>(), 776);
        assert_eq!(align_of::<NvencCreateBitstreamBuffer>(), 8);
        assert_eq!(offset_of!(NvencCreateBitstreamBuffer, bitstream_buffer), 16);
        assert_eq!(offset_of!(NvencCreateBitstreamBuffer, reserved1), 32);
        assert_eq!(offset_of!(NvencCreateBitstreamBuffer, reserved2), 264);

        assert_eq!(size_of::<NvencRegisterResource>(), 1536);
        assert_eq!(align_of::<NvencRegisterResource>(), 8);
        assert_eq!(offset_of!(NvencRegisterResource, width), 8);
        assert_eq!(offset_of!(NvencRegisterResource, resource_to_register), 24);
        assert_eq!(offset_of!(NvencRegisterResource, registered_resource), 32);
        assert_eq!(offset_of!(NvencRegisterResource, buffer_format), 40);
        assert_eq!(offset_of!(NvencRegisterResource, buffer_usage), 44);
        assert_eq!(offset_of!(NvencRegisterResource, input_fence_point), 48);
        assert_eq!(offset_of!(NvencRegisterResource, chroma_offset_in), 64);
        assert_eq!(offset_of!(NvencRegisterResource, reserved1), 72);
        assert_eq!(offset_of!(NvencRegisterResource, reserved2), 1048);

        assert_eq!(size_of::<NvencMapInputResource>(), 1544);
        assert_eq!(align_of::<NvencMapInputResource>(), 8);
        assert_eq!(offset_of!(NvencMapInputResource, registered_resource), 16);
        assert_eq!(offset_of!(NvencMapInputResource, mapped_resource), 24);
        assert_eq!(offset_of!(NvencMapInputResource, mapped_buffer_fmt), 32);
        assert_eq!(offset_of!(NvencMapInputResource, reserved1), 36);
        assert_eq!(offset_of!(NvencMapInputResource, reserved2), 1040);

        assert_eq!(size_of::<NvencCodecPicParams>(), 1544);
        assert_eq!(align_of::<NvencCodecPicParams>(), 8);

        assert_eq!(size_of::<NvencPicParams>(), 3360);
        assert_eq!(align_of::<NvencPicParams>(), 8);
        assert_eq!(offset_of!(NvencPicParams, input_width), 4);
        assert_eq!(offset_of!(NvencPicParams, encode_pic_flags), 16);
        assert_eq!(offset_of!(NvencPicParams, input_time_stamp), 24);
        assert_eq!(offset_of!(NvencPicParams, input_buffer), 40);
        assert_eq!(offset_of!(NvencPicParams, output_bitstream), 48);
        assert_eq!(offset_of!(NvencPicParams, buffer_fmt), 64);
        assert_eq!(offset_of!(NvencPicParams, codec_pic_params), 80);
        assert_eq!(offset_of!(NvencPicParams, me_hint_counts_per_block), 1624);
        assert_eq!(offset_of!(NvencPicParams, me_external_hints), 1656);
        assert_eq!(offset_of!(NvencPicParams, reserved2), 1664);
        assert_eq!(offset_of!(NvencPicParams, reserved5), 1696);
        assert_eq!(offset_of!(NvencPicParams, qp_delta_map), 1712);
        assert_eq!(offset_of!(NvencPicParams, reserved3), 1768);
        assert_eq!(offset_of!(NvencPicParams, reserved4), 1732);
        assert_eq!(offset_of!(NvencPicParams, reserved6), 2904);

        assert_eq!(size_of::<NvencLockBitstream>(), 1544);
        assert_eq!(align_of::<NvencLockBitstream>(), 8);
        assert_eq!(offset_of!(NvencLockBitstream, output_bitstream), 8);
        assert_eq!(offset_of!(NvencLockBitstream, bitstream_size_in_bytes), 36);
        assert_eq!(offset_of!(NvencLockBitstream, bitstream_buffer_ptr), 56);
        assert_eq!(offset_of!(NvencLockBitstream, picture_type), 64);
        assert_eq!(offset_of!(NvencLockBitstream, frame_idx_display), 128);
        assert_eq!(offset_of!(NvencLockBitstream, reserved), 116);
        assert_eq!(offset_of!(NvencLockBitstream, reserved1), 132);
        assert_eq!(offset_of!(NvencLockBitstream, reserved2), 1008);
        assert_eq!(offset_of!(NvencLockBitstream, reserved_internal), 1512);

        assert_eq!(size_of::<NvencSequenceParamPayload>(), 1544);
        assert_eq!(align_of::<NvencSequenceParamPayload>(), 8);
        assert_eq!(offset_of!(NvencSequenceParamPayload, in_buffer_size), 4);
        assert_eq!(offset_of!(NvencSequenceParamPayload, spspps_buffer), 16);
        assert_eq!(
            offset_of!(NvencSequenceParamPayload, out_spspps_payload_size),
            24
        );
        assert_eq!(offset_of!(NvencSequenceParamPayload, reserved), 32);
        assert_eq!(offset_of!(NvencSequenceParamPayload, reserved2), 1032);

        assert_eq!(size_of::<NvencOpenEncodeSessionExParams>(), 1552);
        assert_eq!(align_of::<NvencOpenEncodeSessionExParams>(), 8);
        assert_eq!(offset_of!(NvencOpenEncodeSessionExParams, device_type), 4);
        assert_eq!(offset_of!(NvencOpenEncodeSessionExParams, device), 8);
        assert_eq!(offset_of!(NvencOpenEncodeSessionExParams, api_version), 24);
        assert_eq!(offset_of!(NvencOpenEncodeSessionExParams, reserved1), 28);
        assert_eq!(offset_of!(NvencOpenEncodeSessionExParams, reserved2), 1040);

        assert_eq!(size_of::<NvEncodeApiFunctionList>(), 2552);
        assert_eq!(align_of::<NvEncodeApiFunctionList>(), 8);
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_open_encode_session),
            8
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_initialize_encoder),
            96
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_create_bitstream_buffer),
            120
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_destroy_bitstream_buffer),
            128
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_encode_picture),
            136
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_lock_bitstream),
            144
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_unlock_bitstream),
            152
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_get_sequence_params),
            184
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_map_input_resource),
            208
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_unmap_input_resource),
            216
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_destroy_encoder),
            224
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_open_encode_session_ex),
            240
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_register_resource),
            248
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_unregister_resource),
            256
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_reconfigure_encoder),
            264
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_get_last_error_string),
            304
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_set_io_cuda_streams),
            312
        );
        assert_eq!(
            offset_of!(NvEncodeApiFunctionList, nv_enc_get_encode_preset_config_ex),
            320
        );
        assert_eq!(offset_of!(NvEncodeApiFunctionList, reserved2), 352);
    }
}

#[test]
fn nvenc_guid_and_enum_mappings_match_sdk() {
    assert_eq!(
        codec_to_nvenc_guid(VideoCodec::H264),
        Ok(NV_ENC_CODEC_H264_GUID)
    );
    assert_eq!(
        codec_to_nvenc_guid(VideoCodec::Hevc),
        Ok(NV_ENC_CODEC_HEVC_GUID)
    );
    assert_eq!(
        codec_to_nvenc_guid(VideoCodec::Av1),
        Ok(NV_ENC_CODEC_AV1_GUID)
    );
    for unsupported in [
        VideoCodec::Vp9,
        VideoCodec::Mpeg1,
        VideoCodec::Mpeg2,
        VideoCodec::Mpeg4,
        VideoCodec::Vc1,
        VideoCodec::Vp8,
        VideoCodec::Jpeg,
    ] {
        assert!(
            matches!(
                codec_to_nvenc_guid(unsupported),
                Err(MediaError::Unsupported(_))
            ),
            "expected Unsupported for {unsupported:?}"
        );
    }

    assert_eq!(NV_ENC_BUFFER_FORMAT_IYUV, 0x0000_0100);
    assert_eq!(NV_ENC_BUFFER_FORMAT_ARGB10, 0x0200_0000);
    assert_eq!(NV_ENC_BUFFER_FORMAT_ABGR10, 0x2000_0000);

    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Nv12),
        Ok(NV_ENC_BUFFER_FORMAT_NV12)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::P010),
        Ok(NV_ENC_BUFFER_FORMAT_YUV420_10BIT)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Rgba8),
        Ok(NV_ENC_BUFFER_FORMAT_ABGR)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Bgra8),
        Ok(NV_ENC_BUFFER_FORMAT_ARGB)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Yuv444P8),
        Ok(NV_ENC_BUFFER_FORMAT_YUV444)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Yuv444P10),
        Ok(NV_ENC_BUFFER_FORMAT_YUV444_10BIT)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Rgba10),
        Ok(NV_ENC_BUFFER_FORMAT_ABGR10)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Bgra10),
        Ok(NV_ENC_BUFFER_FORMAT_ARGB10)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Iyuv),
        Ok(NV_ENC_BUFFER_FORMAT_IYUV)
    );

    assert!(validate_codec_pixel_format(VideoCodec::H264, PixelFormat::Nv12).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::H264, PixelFormat::Iyuv).is_ok());
    for unsupported_h264 in [
        PixelFormat::P010,
        PixelFormat::Yuv444P10,
        PixelFormat::Rgba10,
        PixelFormat::Bgra10,
    ] {
        assert!(
            matches!(
                validate_codec_pixel_format(VideoCodec::H264, unsupported_h264),
                Err(MediaError::Unsupported(_))
            ),
            "expected H.264 to refuse 10-bit {unsupported_h264:?}"
        );
    }
    assert_eq!(NV_ENC_BUFFER_FORMAT_NV16, 0x4000_0001);
    assert_eq!(NV_ENC_BUFFER_FORMAT_P210, 0x4000_0002);
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::Nv16),
        Ok(NV_ENC_BUFFER_FORMAT_NV16)
    );
    assert_eq!(
        pixel_format_to_nvenc(PixelFormat::P210),
        Ok(NV_ENC_BUFFER_FORMAT_P210)
    );
    assert!(validate_codec_pixel_format(VideoCodec::H264, PixelFormat::Nv16).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::H264, PixelFormat::P210).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Hevc, PixelFormat::Nv16).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Hevc, PixelFormat::P210).is_ok());
    for av1_422 in [PixelFormat::Nv16, PixelFormat::P210] {
        assert!(
            matches!(
                validate_codec_pixel_format(VideoCodec::Av1, av1_422),
                Err(MediaError::Unsupported(_))
            ),
            "expected AV1 to refuse 4:2:2 {av1_422:?}"
        );
    }
    assert!(validate_codec_pixel_format(VideoCodec::Hevc, PixelFormat::P010).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Hevc, PixelFormat::Rgba10).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Hevc, PixelFormat::Bgra10).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Hevc, PixelFormat::Iyuv).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::P010).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Rgba10).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Bgra10).is_ok());
    assert!(validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Iyuv).is_ok());
    assert!(matches!(
        validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Yuv444P8),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        validate_codec_pixel_format(VideoCodec::Av1, PixelFormat::Yuv444P10),
        Err(MediaError::Unsupported(_))
    ));

    let presets = [
        EncodePreset::P1,
        EncodePreset::P2,
        EncodePreset::P3,
        EncodePreset::P4,
        EncodePreset::P5,
        EncodePreset::P6,
        EncodePreset::P7,
    ];
    for (idx, preset) in presets.iter().enumerate() {
        assert_eq!(preset_to_guid(*preset), NV_ENC_PRESET_GUIDS[idx]);
    }

    assert_eq!(tuning_to_nvenc(EncodeTuning::HighQuality), 1);
    assert_eq!(tuning_to_nvenc(EncodeTuning::LowLatency), 2);
    assert_eq!(tuning_to_nvenc(EncodeTuning::UltraLowLatency), 3);
    assert_eq!(tuning_to_nvenc(EncodeTuning::Lossless), 4);

    assert_eq!(multipass_to_nvenc(MultiPassMode::Disabled), 0);
    assert_eq!(multipass_to_nvenc(MultiPassMode::QuarterResolution), 1);
    assert_eq!(multipass_to_nvenc(MultiPassMode::FullResolution), 2);

    assert_eq!(
        split_frame_to_nvenc(VideoCodec::H264, SplitFrameMode::ForcedTwo),
        NV_ENC_SPLIT_AUTO_MODE
    );
    assert_eq!(
        split_frame_to_nvenc(VideoCodec::Hevc, SplitFrameMode::Auto),
        NV_ENC_SPLIT_AUTO_MODE
    );
    assert_eq!(
        split_frame_to_nvenc(VideoCodec::Hevc, SplitFrameMode::Disabled),
        NV_ENC_SPLIT_DISABLE_MODE
    );
    assert_eq!(
        split_frame_to_nvenc(VideoCodec::Hevc, SplitFrameMode::ForcedTwo),
        NV_ENC_SPLIT_TWO_FORCED_MODE
    );
    assert_eq!(
        split_frame_to_nvenc(VideoCodec::Av1, SplitFrameMode::ForcedTwo),
        NV_ENC_SPLIT_TWO_FORCED_MODE
    );
}

#[test]
fn nvenc_bitfield_helpers_set_exact_bits() {
    let mut rc = NvencRcParams::default();
    rc.set_enable_max_qp(true);
    assert_eq!(rc.flags, 1 << 1);
    rc.set_enable_lookahead(true);
    assert_eq!(rc.flags, (1 << 1) | (1 << 5));
    rc.set_zero_reorder_delay(true);
    assert_eq!(rc.flags, (1 << 1) | (1 << 5) | (1 << 9));
    rc.set_enable_lookahead(false);
    assert_eq!(rc.flags, (1 << 1) | (1 << 9));
    rc.set_enable_max_qp(false);
    assert_eq!(rc.flags, 1 << 9);

    let mut init = NvencInitializeParams::default();
    init.set_split_encode_mode(NV_ENC_SPLIT_TWO_FORCED_MODE);
    assert_eq!(init.flags, 2 << 5);
    init.set_split_encode_mode(NV_ENC_SPLIT_DISABLE_MODE);
    assert_eq!(init.flags, 15 << 5);

    let mut h264 = NvencConfigRaw::default();
    #[allow(unsafe_code)]
    // SAFETY: `h264.encode_codec_config` is zero-initialized plain C ABI storage; accessing the
    // `h264` union member to test its bitfield helpers is valid.
    unsafe {
        h264.encode_codec_config
            .h264
            .set_output_recovery_point_sei(true);
        assert_eq!(h264.encode_codec_config.h264.flags, 1 << 9);
        h264.encode_codec_config.h264.set_enable_intra_refresh(true);
        assert_eq!(h264.encode_codec_config.h264.flags, (1 << 9) | (1 << 10));
        h264.encode_codec_config.h264.set_repeat_spspps(true);
        assert_eq!(
            h264.encode_codec_config.h264.flags,
            (1 << 9) | (1 << 10) | (1 << 12)
        );
        h264.encode_codec_config
            .h264
            .set_qp_prime_y_zero_transform_bypass(true);
        assert_eq!(
            h264.encode_codec_config.h264.flags,
            (1 << 9) | (1 << 10) | (1 << 12) | (1 << 15)
        );
        h264.encode_codec_config
            .h264
            .set_output_recovery_point_sei(false);
        h264.encode_codec_config
            .h264
            .set_enable_intra_refresh(false);
        assert_eq!(h264.encode_codec_config.h264.flags, (1 << 12) | (1 << 15));
    }

    let mut hevc = NvencConfigRaw::default();
    #[allow(unsafe_code)]
    // SAFETY: `hevc.encode_codec_config` is zero-initialized plain C ABI storage; accessing the
    // `hevc` union member to test its bitfield helpers is valid.
    unsafe {
        hevc.encode_codec_config.hevc.set_repeat_spspps(true);
        hevc.encode_codec_config.hevc.set_enable_intra_refresh(true);
        hevc.encode_codec_config.hevc.set_chroma_format_idc(1);
        hevc.encode_codec_config
            .hevc
            .set_output_recovery_point_sei(true);
        assert_eq!(
            hevc.encode_codec_config.hevc.flags,
            (1 << 7) | (1 << 8) | (1 << 9) | (1 << 18)
        );
        hevc.encode_codec_config
            .hevc
            .set_enable_intra_refresh(false);
        hevc.encode_codec_config
            .hevc
            .set_output_recovery_point_sei(false);
        assert_eq!(hevc.encode_codec_config.hevc.flags, (1 << 7) | (1 << 9));
    }

    let mut av1 = NvencConfigRaw::default();
    #[allow(unsafe_code)]
    // SAFETY: `av1.encode_codec_config` is zero-initialized plain C ABI storage; accessing the
    // `av1` union member to test its bitfield helpers is valid.
    unsafe {
        av1.encode_codec_config.av1.set_repeat_seq_hdr(true);
        av1.encode_codec_config.av1.set_enable_intra_refresh(true);
        av1.encode_codec_config.av1.set_chroma_format_idc(1);
        assert_eq!(
            av1.encode_codec_config.av1.flags,
            (1 << 5) | (1 << 6) | (1 << 7)
        );
        av1.encode_codec_config.av1.set_enable_intra_refresh(false);
        assert_eq!(av1.encode_codec_config.av1.flags, (1 << 5) | (1 << 7));
    }
}

#[test]
fn nvenc_driver_below_api_13_0_is_refused_as_unsupported() {
    assert!(check_driver_api_version(0xd0).is_ok());
    assert!(check_driver_api_version(0xd1).is_ok());
    for old in [0xc1, 0xcf, 0x00] {
        let Err(MediaError::Unsupported(message)) = check_driver_api_version(old) else {
            panic!("driver API {old:#x} must be refused as Unsupported");
        };
        assert!(
            message.contains("13.0"),
            "refusal must name the needed API version: {message}"
        );
    }
}

#[test]
fn nvenc_lib_is_send_and_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<NvencLib>();
}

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
