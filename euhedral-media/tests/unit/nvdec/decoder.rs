//! Unit tests for pure `NvdecDecoder` geometry, display-rect validation, and spare-surface logic.
//!
//! Runs without opening a GPU or loading `libnvcuvid`.

use super::{align_even_u32, checked_display_rect, copy_row_bytes_420, has_spare_surface_for};
use crate::error::MediaError;
use crate::nvdec::ffi::{CuvidIntRect, CuvidShortRect};

#[test]
fn has_spare_surface_for_never_deadlocks_when_spare_is_zero_or_one() {
    assert!(has_spare_surface_for(8, 8, 0));
    assert!(has_spare_surface_for(9, 8, 0));
    assert!(has_spare_surface_for(9, 8, 1));
    assert!(has_spare_surface_for(10, 8, 0));
    assert!(!has_spare_surface_for(10, 8, 1));
    assert!(has_spare_surface_for(12, 8, 2));
    assert!(!has_spare_surface_for(12, 8, 3));
}

#[test]
fn copy_row_bytes_420_computes_distinct_y_and_uv_widths_for_odd_dimensions() {
    // Even width 64: 8-bit NV12 -> Y=64, UV=64; 10-bit P010 -> Y=128, UV=128.
    assert_eq!(copy_row_bytes_420(64, 1), Ok((64, 64)));
    assert_eq!(copy_row_bytes_420(64, 2), Ok((128, 128)));

    // Odd width 63: 8-bit NV12 -> Y=63, UV=64 (32 chroma pairs * 2 bytes);
    // 10-bit P010 -> Y=126, UV=128 (32 chroma pairs * 4 bytes).
    assert_eq!(copy_row_bytes_420(63, 1), Ok((63, 64)));
    assert_eq!(copy_row_bytes_420(63, 2), Ok((126, 128)));

    assert_eq!(align_even_u32(63), Ok(64));
    assert_eq!(align_even_u32(64), Ok(64));
    assert!(matches!(
        align_even_u32(u32::MAX),
        Err(MediaError::Corrupt(_))
    ));
}

#[test]
fn checked_display_rect_validates_and_rejects_corrupt_bounds() {
    let valid = CuvidIntRect {
        left: 0,
        top: 0,
        right: 63,
        bottom: 47,
    };
    assert_eq!(
        checked_display_rect(valid, 64, 48),
        Ok((
            63,
            47,
            CuvidShortRect {
                left: 0,
                top: 0,
                right: 63,
                bottom: 47,
            },
            (0, 0, 63, 47)
        ))
    );

    // Empty display_area falls back to coded dimensions.
    assert_eq!(
        checked_display_rect(CuvidIntRect::default(), 64, 64),
        Ok((
            64,
            64,
            CuvidShortRect {
                left: 0,
                top: 0,
                right: 64,
                bottom: 64,
            },
            (0, 0, 64, 64)
        ))
    );

    // Negative coordinates, inverted bounds, and i16 overflow are refused as Corrupt.
    for bad in [
        CuvidIntRect {
            left: -1,
            top: 0,
            right: 64,
            bottom: 64,
        },
        CuvidIntRect {
            left: 10,
            top: 0,
            right: 5,
            bottom: 64,
        },
        CuvidIntRect {
            left: 0,
            top: 0,
            right: i32::from(i16::MAX) + 1,
            bottom: 64,
        },
    ] {
        assert!(
            matches!(
                checked_display_rect(bad, 64, 64),
                Err(MediaError::Corrupt(_))
            ),
            "expected Corrupt for {bad:?}"
        );
    }

    assert!(matches!(
        checked_display_rect(CuvidIntRect::default(), 0, 0),
        Err(MediaError::Corrupt(_))
    ));
}
