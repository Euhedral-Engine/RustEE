use super::*;
use crate::{Dim3, Launch};

fn launch(x: u32) -> Launch {
    Launch {
        grid: Dim3::x(x),
        block: Dim3::x(128),
        shared_bytes: 0,
        programmatic: false,
    }
}

fn base() -> ShapeHasher {
    let mut h = ShapeHasher::default();
    h.launch(0, 11, &launch(4), 5);
    h.order(0, 1);
    h.copy(1, CopyKind::ToHost, 0x10, 0x20, 64);
    h.memset(0, 0x30, 7, 8);
    h
}

#[test]
fn fingerprints_differ_by_any_shape_field_and_not_by_nothing() {
    assert_eq!(base().finish(), base().finish());
    let variants: Vec<ShapeHasher> = vec![
        {
            let mut h = ShapeHasher::default();
            let programmatic = Launch {
                programmatic: true,
                ..launch(4)
            };
            h.launch(0, 11, &programmatic, 5);
            h.order(0, 1);
            h.copy(1, CopyKind::ToHost, 0x10, 0x20, 64);
            h.memset(0, 0x30, 7, 8);
            h
        },
        {
            let mut h = ShapeHasher::default();
            h.launch(0, 11, &launch(5), 5);
            h.order(0, 1);
            h.copy(1, CopyKind::ToHost, 0x10, 0x20, 64);
            h.memset(0, 0x30, 7, 8);
            h
        },
        {
            let mut h = ShapeHasher::default();
            h.launch(0, 11, &launch(4), 6);
            h.order(0, 1);
            h.copy(1, CopyKind::ToHost, 0x10, 0x20, 64);
            h.memset(0, 0x30, 7, 8);
            h
        },
        {
            let mut h = ShapeHasher::default();
            h.launch(0, 12, &launch(4), 5);
            h.order(0, 1);
            h.copy(1, CopyKind::ToHost, 0x10, 0x20, 64);
            h.memset(0, 0x30, 7, 8);
            h
        },
        {
            let mut h = ShapeHasher::default();
            h.launch(1, 11, &launch(4), 5);
            h.order(0, 1);
            h.copy(1, CopyKind::ToHost, 0x10, 0x20, 64);
            h.memset(0, 0x30, 7, 8);
            h
        },
        {
            let mut h = ShapeHasher::default();
            h.launch(0, 11, &launch(4), 5);
            h.order(0, 1);
            h.copy(1, CopyKind::ToHost, 0x18, 0x20, 64);
            h.memset(0, 0x30, 7, 8);
            h
        },
        {
            let mut h = base();
            h.order(1, 0);
            h
        },
    ];
    let reference = base().finish();
    for (i, v) in variants.iter().enumerate() {
        assert_ne!(v.finish(), reference, "variant {i}");
    }
}
