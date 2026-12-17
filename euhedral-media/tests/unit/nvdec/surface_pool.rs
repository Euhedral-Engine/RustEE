//! 4:2:2 surface-pool allocation geometry.

use super::allocation_dimensions;
use crate::surface::{SurfaceLayout, SurfacePoolSpec};
use crate::types::PixelFormat;

#[test]
fn surface_pool_allocation_covers_the_422_layout_for_odd_widths() {
    for (format, width, height, width_bytes) in [
        (PixelFormat::Nv16, 63, 47, 64),
        (PixelFormat::Nv16, 64, 48, 64),
        (PixelFormat::P210, 63, 47, 128),
        (PixelFormat::P210, 64, 48, 128),
    ] {
        let spec = SurfacePoolSpec {
            width,
            height,
            pixel_format: format,
            slots: 1,
        };
        // One luma plane plus one full-height chroma plane.
        assert_eq!(
            allocation_dimensions(spec),
            Ok((width_bytes, 2 * height as usize)),
            "{format:?} {width}x{height}"
        );
        let layout = SurfaceLayout::tight(width, height, format).expect("tight 4:2:2 layout");
        let uv = layout.pitched.plane(1).expect("UV plane");
        assert_eq!(uv.rows(), u64::from(height));
        assert_eq!(uv.row_bytes(), width_bytes as u64);
    }
}
