use super::*;
use crate::Args;

fn tiled() -> TiledMap {
    TiledMap {
        address: 0x7000_0000,
        data_type: MapDataType::F32,
        rank: 2,
        dims: [64, 32, 1, 1, 1],
        strides: [256, 0, 0, 0],
        box_dims: [16, 8, 1, 1, 1],
        element_strides: [1; MAX_RANK],
        interleave: Interleave::None,
        swizzle: Swizzle::None,
        l2_promotion: L2Promotion::None,
        oob_fill: OobFill::Zero,
    }
}

fn refused(map: &TiledMap, field: &str) {
    match map.check() {
        Err(GpuError::Invalid(text)) => assert!(text.contains(field), "{text}"),
        other => panic!("expected a refusal naming {field}, got {other:?}"),
    }
}

#[test]
fn a_tensor_map_is_128_bytes_on_64_and_a_kernel_argument() {
    fn is_arg<T: KernelArg>() {}
    is_arg::<TensorMap>();
    assert_eq!((size_of::<TensorMap>(), align_of::<TensorMap>()), (128, 64));
}

#[test]
fn a_description_is_checked_before_the_driver_is_asked() {
    assert!(tiled().check().is_ok());
    refused(&TiledMap { rank: 0, ..tiled() }, "rank 0");
    refused(&TiledMap { rank: 6, ..tiled() }, "rank 6");
    refused(
        &TiledMap {
            address: 0x7000_0008,
            ..tiled()
        },
        "address",
    );
    refused(
        &TiledMap {
            dims: [64, 0, 1, 1, 1],
            ..tiled()
        },
        "dims[1]",
    );
    refused(
        &TiledMap {
            dims: [(1 << 32) + 1, 4, 1, 1, 1],
            ..tiled()
        },
        "dims[0]",
    );
    refused(
        &TiledMap {
            box_dims: [16, 257, 1, 1, 1],
            ..tiled()
        },
        "box_dims[1]",
    );
    refused(
        &TiledMap {
            element_strides: [1, 9, 1, 1, 1],
            ..tiled()
        },
        "element_strides[1]",
    );
    refused(
        &TiledMap {
            strides: [250, 0, 0, 0],
            ..tiled()
        },
        "strides[0]",
    );
    refused(
        &TiledMap {
            interleave: Interleave::B16,
            ..tiled()
        },
        "interleave",
    );
    refused(
        &TiledMap {
            data_type: MapDataType::U8,
            oob_fill: OobFill::NanRequestZeroFma,
            ..tiled()
        },
        "NaN",
    );
    // Entries past the rank are not read.
    assert!(
        TiledMap {
            dims: [64, 32, 0, 0, 0],
            box_dims: [16, 8, 0, 0, 0],
            ..tiled()
        }
        .check()
        .is_ok()
    );
}

#[test]
fn the_documented_limits_are_accepted_at_the_edge_and_refused_past_it() {
    // Accepted: 2^32 elements, a 256 box, a traversal stride of 8, rank 5, the largest byte stride under 2^40.
    let edge = TiledMap {
        rank: 5,
        dims: [1 << 32; 5],
        strides: [(1 << 40) - 16; 4],
        box_dims: [256; 5],
        element_strides: [8; 5],
        ..tiled()
    };
    assert!(edge.check().is_ok());
    refused(&TiledMap { rank: 6, ..edge }, "rank 6");
    refused(
        &TiledMap {
            dims: [(1 << 32) + 1; 5],
            ..edge
        },
        "dims[0]",
    );
    refused(
        &TiledMap {
            box_dims: [257; 5],
            ..edge
        },
        "box_dims[0]",
    );
    refused(
        &TiledMap {
            element_strides: [9; 5],
            ..edge
        },
        "element_strides[0]",
    );
    refused(
        &TiledMap {
            strides: [1 << 40; 4],
            ..edge
        },
        "strides[0]",
    );
    refused(
        &TiledMap {
            strides: [(1 << 40) - 16, (1 << 40) - 16, (1 << 40) - 8, 16],
            ..edge
        },
        "strides[2]",
    );
    refused(
        &TiledMap {
            strides: [0; 4],
            ..edge
        },
        "strides[0]",
    );
    // Rank 3 with interleave is the smallest that is accepted.
    assert!(
        TiledMap {
            rank: 3,
            interleave: Interleave::B32,
            ..edge
        }
        .check()
        .is_ok()
    );
}

#[test]
fn args_hold_a_tensor_map_on_its_own_alignment_and_give_its_bytes_back() {
    let mut words = [0u64; WORDS];
    for (i, w) in words.iter_mut().enumerate() {
        *w = 0x0102_0304_0506_0708 ^ (i as u64) << 56;
    }
    let map = TensorMap { opaque: words };
    let args = Args::new().arg(7u8).arg(map).arg(9u32);
    assert_eq!(args.len(), 3);
    assert_eq!(args.sizes().collect::<Vec<_>>(), [1, 128, 4]);
    assert_eq!(args.read::<TensorMap>(1), Some(map));
    assert_eq!(args.read::<u8>(0), Some(7));
    assert_eq!(args.read::<u32>(2), Some(9));
    // Set and assign move the bytes whole.
    let other = TensorMap {
        opaque: [0xAB; WORDS],
    };
    let mut b = args.clone();
    b.set(1, other).unwrap();
    assert_eq!(b.read::<TensorMap>(1), Some(other));
    assert_ne!(b, args);
    let mut c = Args::new();
    c.assign(&b);
    assert_eq!(c, b);
    // The layout sees the 128 bytes at 64, not a smaller or less aligned value.
    assert_ne!(
        Args::new().arg(map).layout(),
        Args::new().arg([0u64; 16]).layout()
    );
}

#[test]
#[should_panic(expected = "at most 64 bytes")]
fn an_argument_aligned_beyond_64_bytes_is_still_refused() {
    #[derive(Clone, Copy)]
    #[repr(C, align(128))]
    struct Wide([u8; 128]);
    // SAFETY: plain bytes, no padding, for the refusal under test.
    unsafe impl KernelArg for Wide {}
    let _ = Args::new().arg(Wide([0; 128]));
}

#[cfg(feature = "fake")]
#[test]
fn a_fake_map_is_a_function_of_its_description() {
    let a = TensorMap::fake(&tiled()).unwrap();
    assert_eq!(a, TensorMap::fake(&tiled()).unwrap());
    for changed in [
        TiledMap {
            address: 0x7000_0010,
            ..tiled()
        },
        TiledMap {
            data_type: MapDataType::Bf16,
            ..tiled()
        },
        TiledMap {
            dims: [64, 33, 1, 1, 1],
            ..tiled()
        },
        TiledMap {
            swizzle: Swizzle::B64,
            ..tiled()
        },
    ] {
        assert_ne!(a, TensorMap::fake(&changed).unwrap());
    }
    assert!(TensorMap::fake(&TiledMap { rank: 0, ..tiled() }).is_err());
    // Entries past the rank are not part of it.
    assert_eq!(
        a,
        TensorMap::fake(&TiledMap {
            dims: [64, 32, 7, 8, 9],
            strides: [256, 99, 98, 97],
            box_dims: [16, 8, 5, 5, 5],
            element_strides: [1, 1, 4, 4, 4],
            ..tiled()
        })
        .unwrap()
    );
}
