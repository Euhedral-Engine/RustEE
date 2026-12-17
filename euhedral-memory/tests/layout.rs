//! Host-only contract tests for backend-neutral pitched 2D plane and multi-plane buffer layouts.

use std::error::Error;
use std::fmt::Debug;

use euhedral_memory::{LayoutError, MAX_PLANES, PitchedLayout, PlaneLayout};

const _: fn() = || {
    fn assert_value_traits<T: Copy + Clone + Send + Sync + Debug + PartialEq + Eq>() {}
    assert_value_traits::<PlaneLayout>();
    assert_value_traits::<PitchedLayout>();
};

#[test]
fn plane_layout_accepts_tight_padded_and_offset_geometries() {
    let tight = PlaneLayout::new(0, 1920, 1920, 1080).unwrap();
    assert_eq!(tight.offset(), 0);
    assert_eq!(tight.pitch(), 1920);
    assert_eq!(tight.row_bytes(), 1920);
    assert_eq!(tight.rows(), 1080);
    assert_eq!(tight.byte_size(), 1920 * 1080);
    assert_eq!(tight.end_offset(), 1920 * 1080);

    let padded = PlaneLayout::new(4096, 2048, 1920, 1080).unwrap();
    assert_eq!(padded.offset(), 4096);
    assert_eq!(padded.pitch(), 2048);
    assert_eq!(padded.row_bytes(), 1920);
    assert_eq!(padded.rows(), 1080);
    assert_eq!(padded.byte_size(), 2048 * 1080);
    assert_eq!(padded.end_offset(), 4096 + 2048 * 1080);

    // Exact u64::MAX end_offset succeeds.
    let at_max = PlaneLayout::new(u64::MAX - 4, 2, 2, 2).unwrap();
    assert_eq!(at_max.byte_size(), 4);
    assert_eq!(at_max.end_offset(), u64::MAX);
}

#[test]
fn plane_layout_rejects_zero_under_pitch_and_overflow() {
    let err = PlaneLayout::new(0, 256, 0, 10).unwrap_err();
    assert_eq!(err, LayoutError::ZeroDimension { field: "row_bytes" });
    assert!(err.to_string().contains("row_bytes") && err.to_string().contains('0'));

    let err = PlaneLayout::new(0, 256, 128, 0).unwrap_err();
    assert_eq!(err, LayoutError::ZeroDimension { field: "rows" });
    assert!(err.to_string().contains("rows") && err.to_string().contains('0'));

    let err = PlaneLayout::new(0, 64, 128, 4).unwrap_err();
    assert_eq!(
        err,
        LayoutError::PitchTooSmall {
            pitch: 64,
            row_bytes: 128,
        }
    );
    assert!(err.to_string().contains("64") && err.to_string().contains("128"));

    let err = PlaneLayout::new(0, u64::MAX, 1, 2).unwrap_err();
    assert_eq!(
        err,
        LayoutError::Overflow {
            what: "plane byte_size",
        }
    );
    assert!(err.to_string().contains("byte_size"));

    let err = PlaneLayout::new(u64::MAX - 3, 2, 2, 2).unwrap_err();
    assert_eq!(
        err,
        LayoutError::Overflow {
            what: "plane end_offset",
        }
    );
    assert!(err.to_string().contains("end_offset"));
}

#[test]
fn pitched_layout_builds_one_two_and_three_plane_geometries() {
    // One-plane layout with row padding.
    let single_plane = PlaneLayout::new(0, 8192, 7680, 1080).unwrap();
    let one = PitchedLayout::single(single_plane);
    assert_eq!(one.plane_count(), 1);
    assert_eq!(one.planes(), &[single_plane]);
    assert_eq!(one.plane(0), Some(single_plane));
    assert_eq!(one.plane(1), None);
    assert_eq!(one.total_bytes(), 8192 * 1080);
    assert_eq!(one, PitchedLayout::from_planes(&[single_plane]).unwrap());
    assert!(format!("{one:?}").contains("PitchedLayout"));

    // Two contiguous planes packed back-to-back.
    let p0 = PlaneLayout::new(0, 2048, 1920, 1080).unwrap();
    let p1 = PlaneLayout::new(p0.end_offset(), 2048, 1920, 540).unwrap();
    let two = PitchedLayout::from_planes(&[p0, p1]).unwrap();
    assert_eq!(two.plane_count(), 2);
    assert_eq!(two.planes(), &[p0, p1]);
    assert_eq!(two.plane(0), Some(p0));
    assert_eq!(two.plane(1), Some(p1));
    assert_eq!(two.plane(2), None);
    assert_eq!(two.total_bytes(), 2048 * 1620);

    // Two planes with an alignment gap between them.
    let gapped_p0 = PlaneLayout::new(0, 8192, 7680, 2160).unwrap();
    let aligned_offset = gapped_p0.end_offset().next_multiple_of(65_536);
    let gapped_p1 = PlaneLayout::new(aligned_offset, 8192, 7680, 1080).unwrap();
    let gapped = PitchedLayout::from_planes(&[gapped_p0, gapped_p1]).unwrap();
    assert_eq!(gapped.plane_count(), 2);
    assert_eq!(gapped.total_bytes(), gapped_p1.end_offset());

    // Three planes with distinct pitches and row counts.
    let tri0 = PlaneLayout::new(0, 2048, 1920, 1080).unwrap();
    let tri1 = PlaneLayout::new(tri0.end_offset(), 1024, 960, 540).unwrap();
    let tri2 = PlaneLayout::new(tri1.end_offset(), 1024, 960, 540).unwrap();
    let three = PitchedLayout::from_planes(&[tri0, tri1, tri2]).unwrap();
    assert_eq!(three.plane_count(), 3);
    assert_eq!(three.planes(), &[tri0, tri1, tri2]);
    assert_eq!(three.plane(2), Some(tri2));
    assert_eq!(three.plane(3), None);
    assert_eq!(three.total_bytes(), tri2.end_offset());
}

#[test]
fn pitched_layout_rejects_bad_plane_counts_and_overlapping_or_unordered_planes() {
    let p0 = PlaneLayout::new(0, 512, 512, 16).unwrap();
    let p1 = PlaneLayout::new(p0.end_offset(), 512, 512, 8).unwrap();
    let p2 = PlaneLayout::new(p1.end_offset(), 512, 512, 8).unwrap();
    let p3 = PlaneLayout::new(p2.end_offset(), 512, 512, 8).unwrap();

    assert_eq!(
        PitchedLayout::from_planes(&[]).unwrap_err(),
        LayoutError::EmptyPlanes
    );
    let err = PitchedLayout::from_planes(&[p0, p1, p2, p3]).unwrap_err();
    assert_eq!(
        err,
        LayoutError::TooManyPlanes {
            count: 4,
            max: MAX_PLANES,
        }
    );
    assert!(err.to_string().contains('4') && err.to_string().contains('3'));

    // Overlapping second plane (starts 1 byte before plane 0 ends).
    let overlapping = PlaneLayout::new(p0.end_offset() - 1, 512, 512, 8).unwrap();
    let err = PitchedLayout::from_planes(&[p0, overlapping]).unwrap_err();
    assert_eq!(
        err,
        LayoutError::OverlappingPlanes {
            prev_index: 0,
            prev_end: p0.end_offset(),
            next_index: 1,
            next_offset: p0.end_offset() - 1,
        }
    );
    assert!(err.to_string().contains(&p0.end_offset().to_string()));

    // Non-monotonic planes (disjoint ranges passed out of offset order).
    let err = PitchedLayout::from_planes(&[p1, p0]).unwrap_err();
    assert_eq!(
        err,
        LayoutError::OverlappingPlanes {
            prev_index: 0,
            prev_end: p1.end_offset(),
            next_index: 1,
            next_offset: p0.offset(),
        }
    );

    // Overlap between plane 1 and plane 2.
    let bad_p2 = PlaneLayout::new(p1.offset(), 512, 512, 8).unwrap();
    let err = PitchedLayout::from_planes(&[p0, p1, bad_p2]).unwrap_err();
    assert_eq!(
        err,
        LayoutError::OverlappingPlanes {
            prev_index: 1,
            prev_end: p1.end_offset(),
            next_index: 2,
            next_offset: p1.offset(),
        }
    );

    // LayoutError implements Error cleanly.
    let dyn_err: &dyn Error = &err;
    assert!(!dyn_err.to_string().is_empty());
}
