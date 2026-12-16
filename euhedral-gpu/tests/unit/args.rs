use super::*;

#[test]
fn arguments_read_back_by_index_and_type() {
    let a = Args::new()
        .arg(3u32)
        .arg(2.5f32)
        .device(0x1000)
        .arg([1u16; 3]);
    assert_eq!(a.read::<u32>(0), Some(3));
    assert_eq!(a.read::<f32>(1), Some(2.5));
    assert_eq!(a.read::<u64>(2), Some(0x1000));
    assert_eq!(a.read::<u64>(0), None);
    assert_eq!(a.read::<[u16; 3]>(3), Some([1; 3]));
    assert_eq!(a.len(), 4);
    assert_eq!(a.sizes().collect::<Vec<_>>(), [4, 4, 8, 6]);
}

#[cfg(feature = "cuda")]
#[test]
fn pointers_are_aligned_to_each_argument() {
    let a = Args::new().arg(1u8).arg(2u64).arg(3u16).arg(u128_like());
    let mut p = [std::ptr::null_mut(); MAX_ARGS];
    assert_eq!(a.pointers_into(&mut p), Some(4));
    assert_eq!(p[1] as usize % 8, 0);
    assert_eq!(p[2] as usize % 2, 0);
}

#[cfg(feature = "cuda")]
fn u128_like() -> [u64; 2] {
    [7, 9]
}

#[test]
fn a_reused_value_is_refilled_in_place_without_growing() {
    let mut a = Args::new();
    a.push(1u32)
        .push(2.5f32)
        .push_device(0x1000)
        .push([1u16; 3]);
    let capacity = a.storage.capacity();
    for round in 0..100u32 {
        a.clear();
        a.push(round)
            .push(2.5f32)
            .push_device(0x2000 + u64::from(round))
            .push([1u16; 3]);
        assert_eq!(a.read::<u32>(0), Some(round));
        assert_eq!(a.read::<u64>(2), Some(0x2000 + u64::from(round)));
        assert_eq!(
            a.storage.capacity(),
            capacity,
            "round {round}: the storage was kept"
        );
    }
    assert_eq!(a.len(), 4);
}

#[test]
fn set_changes_one_argument_of_its_own_size_only() {
    let mut a = Args::new().arg(1u32).device(0x10);
    assert!(a.set(0, 7u32).is_ok());
    assert!(a.set_device(1, 0x99).is_ok());
    assert_eq!((a.read::<u32>(0), a.read::<u64>(1)), (Some(7), Some(0x99)));
    assert_eq!(a.set(0, 7u64), Err(ArgMismatch), "another size");
    assert_eq!(a.set(2, 7u32), Err(ArgMismatch), "absent");
    assert_eq!(a.read::<u32>(0), Some(7), "nothing changed by the refusals");
}

#[test]
fn assign_copies_the_arguments_into_this_storage_and_equality_ignores_stale_bytes() {
    let source = Args::new().arg(5u32).device(0x30);
    let mut target = Args::new().arg(1u64).arg(2u64).arg(3u64).arg(4u64);
    target.assign(&source);
    assert_eq!(target, source);
    let mut stale = Args::new().arg(5u32).device(0x30).arg(9u64);
    stale.clear();
    stale.push(5u32).push_device(0x30);
    assert_eq!(stale, source, "bytes past the arguments do not count");
    let mut other = source.clone();
    other.set(0, 6u32).unwrap();
    assert_ne!(other, source);
}

#[test]
fn reused_args_with_alignment_padding_compares_equal_to_fresh() {
    #[derive(Clone, Copy)]
    #[repr(C, align(64))]
    struct Wide([u8; 64]);
    // SAFETY: plain bytes, no padding.
    unsafe impl KernelArg for Wide {}

    // u64 -> clear -> u32, u64 leaves bytes 4..8 as alignment padding.
    let fresh_u32_u64 = Args::new().arg(1u32).arg(2u64);
    let mut reused = Args::new().arg(u64::MAX);
    let cap = reused.storage.capacity();
    reused.clear();
    reused.push(1u32).push(2u64);
    assert_eq!(reused, fresh_u32_u64);
    assert_eq!(fresh_u32_u64, reused);
    assert_eq!(reused.clone(), fresh_u32_u64);
    assert_eq!(reused.storage.capacity(), cap);

    // u8 -> u64 -> u16 -> u32 leaves multiple alignment gaps.
    let fresh_mixed = Args::new().arg(7u8).arg(0xDEAD_BEEFu64).arg(3u16).arg(9u32);
    let mut reused_mixed = Args::new().arg([u64::MAX; 4]);
    let mixed_cap = reused_mixed.storage.capacity();
    reused_mixed.clear();
    reused_mixed
        .push(7u8)
        .push(0xDEAD_BEEFu64)
        .push(3u16)
        .push(9u32);
    assert_eq!(reused_mixed, fresh_mixed);
    assert_eq!(reused_mixed.storage.capacity(), mixed_cap);

    // 64-byte alignment gap after u8.
    let fresh_wide = Args::new().arg(1u8).arg(Wide([4; 64]));
    let mut reused_wide = Args::new().arg([u64::MAX; 16]);
    reused_wide.clear();
    reused_wide.push(1u8).push(Wide([4; 64]));
    assert_eq!(reused_wide, fresh_wide);

    // Builder `arg()` on a cleared buffer.
    let mut via_arg = Args::new().arg(u64::MAX);
    via_arg.clear();
    let via_arg = via_arg.arg(1u32).arg(2u64);
    assert_eq!(via_arg, fresh_u32_u64);

    // Zero-sized aligned argument still creates an alignment gap.
    let fresh_zst = Args::new().arg(1u8).arg([0u64; 0]);
    let mut reused_zst = Args::new().arg(u64::MAX);
    reused_zst.clear();
    reused_zst.push(1u8).push([0u64; 0]);
    assert_eq!(reused_zst, fresh_zst);
}

#[test]
fn reused_args_growing_storage_zeroes_stale_padding() {
    #[derive(Clone, Copy)]
    #[repr(C, align(64))]
    struct Wide([u8; 64]);
    // SAFETY: plain bytes, no padding.
    unsafe impl KernelArg for Wide {}

    let fresh = Args::new().arg(1u8).arg(Wide([4; 64]));
    let mut reused = Args::new().arg(u64::MAX);
    let initial_len = reused.storage.len();
    reused.clear();
    reused.push(1u8).push(Wide([4; 64]));
    assert!(
        reused.storage.len() > initial_len,
        "second push must resize storage while zeroing stale padding"
    );
    assert_eq!(reused, fresh);
    assert_eq!(fresh, reused);
    assert_eq!(reused.clone(), fresh);
}

#[test]
fn assign_after_clear_preserves_equality_with_mixed_alignments() {
    let fresh = Args::new().arg(5u32).arg(0x30u64);

    let mut target = Args::new().arg([u64::MAX; 4]);
    let cap = target.storage.capacity();
    target.clear();
    target.assign(&fresh);
    assert_eq!(target, fresh);
    assert_eq!(fresh, target);
    assert_eq!(target.storage.capacity(), cap);

    // Assign from a reused Args into another cleared dirty Args.
    let mut reused_source = Args::new().arg(u64::MAX).arg(u64::MAX);
    reused_source.clear();
    reused_source.push(5u32).push(0x30u64);

    let mut second_target = Args::new().arg([u64::MAX; 4]);
    second_target.clear();
    second_target.assign(&reused_source);
    assert_eq!(second_target, fresh);

    // Mutating a slot in place with `set` preserves equality with a matching fresh Args.
    second_target.set(0, 99u32).unwrap();
    assert_eq!(second_target, Args::new().arg(99u32).arg(0x30u64));

    // Assigning from a shrunken reused Args copies only the used storage words.
    let mut shrunken = Args::new().arg([u64::MAX; 8]);
    shrunken.clear();
    shrunken.push(5u32).push(0x30u64);
    let mut small_target = Args::new();
    small_target.assign(&shrunken);
    assert_eq!(small_target, fresh);
    assert_eq!(small_target.storage.len(), fresh.used.div_ceil(16));
}

#[test]
fn different_argument_values_compare_unequal_after_reuse() {
    fn assert_eq_trait<T: Eq>(_: &T) {}

    let mut reused = Args::new().arg(u64::MAX);
    reused.clear();
    reused.push(1u32).push(2u64);
    assert_eq_trait(&reused);

    assert_ne!(reused, Args::new().arg(9u32).arg(2u64));
    assert_ne!(reused, Args::new().arg(1u32).arg(3u64));
    assert_ne!(reused, Args::new().arg(1u64).arg(2u64));

    let mut mutated = reused.clone();
    mutated.set(1, 3u64).unwrap();
    assert_ne!(reused, mutated);

    // Equality is bitwise, so identical NaN bit patterns compare equal (consistent with `Eq`).
    let nan = Args::new().arg(f32::NAN);
    assert_eq!(nan, nan);
}

#[test]
fn offsets_and_layout_of_small_alignments_are_as_they_were() {
    let a = Args::new()
        .arg(1u8)
        .arg(2u64)
        .arg(3u16)
        .arg([7u64, 9])
        .arg(5u32);
    assert_eq!(
        a.slots,
        [(0, 1, 1), (8, 8, 8), (16, 2, 2), (24, 16, 8), (40, 4, 4)]
    );
    assert_eq!(a.used, 44);
    let mut literal = Vec::new();
    for (size, align) in [(1u16, 1u16), (8, 8), (2, 2), (16, 8), (4, 4)] {
        literal.extend_from_slice(&size.to_le_bytes());
        literal.extend_from_slice(&align.to_le_bytes());
    }
    assert_eq!(a.layout(), hash_bytes_with_seed(&literal, 0));
    // SAFETY: `used` initialized bytes.
    let bytes = unsafe { std::slice::from_raw_parts(a.storage.as_ptr().cast::<u8>(), a.used) };
    assert_eq!(bytes[0], 1);
    assert_eq!(&bytes[8..16], &2u64.to_ne_bytes());
    assert_eq!(&bytes[16..18], &3u16.to_ne_bytes());
    assert_eq!(&bytes[24..32], &7u64.to_ne_bytes());
    assert_eq!(&bytes[40..44], &5u32.to_ne_bytes());
}

#[test]
fn a_64_aligned_argument_sits_at_a_64_aligned_offset() {
    #[derive(Clone, Copy)]
    #[repr(C, align(64))]
    struct Wide([u8; 64]);
    // SAFETY: plain bytes, no padding.
    unsafe impl KernelArg for Wide {}
    let a = Args::new().arg(1u8).arg(Wide([4; 64])).arg(2u8);
    assert_eq!(a.slots, [(0, 1, 1), (64, 64, 64), (128, 1, 1)]);
}

#[test]
fn layout_ignores_values_and_sees_types() {
    assert_eq!(
        Args::new().arg(1u32).layout(),
        Args::new().arg(2u32).layout()
    );
    assert_ne!(
        Args::new().arg(1u32).layout(),
        Args::new().arg(1u64).layout()
    );
}

#[test]
fn linear_launch_rounds_up() {
    assert_eq!(Launch::linear(1000, 256).grid, Dim3::x(4));
    assert_eq!(Launch::linear(1024, 256).grid, Dim3::x(4));
    assert_eq!(Launch::linear(0, 256).grid, Dim3::x(1));
}

#[test]
fn bytes_exposes_packed_zero_padded_arguments_and_clean_reuse() {
    let empty = Args::new();
    assert!(empty.bytes().is_empty());

    // Mixed alignments: u8 at 0, 7 zero-padding bytes, u64 at 8..16, u8 at 16 (total 17 bytes).
    let mixed = Args::new()
        .arg(0xABu8)
        .device(0x0102_0304_0506_0708)
        .arg(0xCDu8);
    let raw = mixed.bytes();
    assert_eq!(raw.len(), 17);
    assert_eq!(raw[0], 0xAB);
    assert_eq!(&raw[1..8], &[0u8; 7]);
    assert_eq!(&raw[8..16], &0x0102_0304_0506_0708u64.to_ne_bytes());
    assert_eq!(raw[16], 0xCD);

    // Dirty storage cleared and refilled exposes only the new packed bytes with zeroed padding.
    let mut reused = Args::new().arg([u64::MAX; 4]);
    assert_eq!(reused.bytes().len(), 32);
    reused.clear();
    assert!(reused.bytes().is_empty());
    reused
        .push(0xABu8)
        .push_device(0x0102_0304_0506_0708)
        .push(0xCDu8);
    assert_eq!(reused.bytes(), mixed.bytes());
}
