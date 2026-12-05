use super::*;

#[test]
fn equal_sets_built_differently_compare_equal() {
    let a = CpuSet::from_words(&[0b101, 0, 0]);
    let b: CpuSet = [2, 0].into_iter().collect();
    assert_eq!(a, b);
    assert_eq!(a.words(), &[0b101]);
    assert_eq!(CpuSet::from_words(&[0, 0]), CpuSet::new());
}

#[test]
fn the_nth_cpu_of_an_intersection_is_found_without_building_it() {
    let a: CpuSet = [1, 3, 5, 64, 70, 130, 200].into_iter().collect();
    let b: CpuSet = [3, 4, 5, 64, 130, 131].into_iter().collect();
    let both = a.intersection(&b);
    assert_eq!(a.intersection_len(&b), both.len());
    for (n, cpu) in both.iter().enumerate() {
        assert_eq!(a.nth_of_intersection(&b, n), Some(cpu));
        assert_eq!(b.nth_of_intersection(&a, n), Some(cpu));
    }
    assert_eq!(a.nth_of_intersection(&b, both.len()), None);
    assert_eq!(a.nth_of_intersection(&CpuSet::new(), 0), None);
    assert_eq!(CpuSet::new().intersection_len(&a), 0);
}

#[test]
fn iterates_in_ascending_order_across_words() {
    let set: CpuSet = [130, 0, 63, 64].into_iter().collect();
    assert_eq!(set.iter().collect::<Vec<_>>(), vec![0, 63, 64, 130]);
    assert_eq!(set.len(), 4);
    assert_eq!(set.span(), 131);
    assert_eq!(set.first(), Some(0));
    assert_eq!(set.last(), Some(130));
    assert_eq!(CpuSet::new().span(), 0);
    assert_eq!(CpuSet::new().iter().next(), None);
}

#[test]
fn set_operations_return_new_canonical_sets() {
    let a = CpuSet::range(0, 70);
    let b = CpuSet::range(64, 200);
    assert_eq!(a.intersection(&b), CpuSet::range(64, 70));
    assert_eq!(a.union(&b), CpuSet::range(0, 200));
    assert_eq!(b.difference(&a), CpuSet::range(70, 200));
    assert_eq!(a.difference(&CpuSet::range(0, 70)), CpuSet::new());
    assert!(a.intersects(&b));
    assert!(CpuSet::range(65, 66).is_subset(&a));
    assert_eq!(a.with(500).without(500), a);
    assert_eq!(CpuSet::range(0, 1).without(0).words(), &[] as &[u64]);
}

#[test]
fn formats_like_java_bitset() {
    assert_eq!(CpuSet::from_words(&[0b1101]).to_string(), "{0, 2, 3}");
    assert_eq!(CpuSet::new().to_string(), "{}");
}

#[test]
fn is_subset_checks_word_by_word_across_word_boundaries() {
    let empty = CpuSet::new();
    let superset: CpuSet = [0, 63, 64, 127, 128, 200].into_iter().collect();
    let subset: CpuSet = [0, 64, 128].into_iter().collect();
    let low_only: CpuSet = [0, 63].into_iter().collect();
    let extra_low: CpuSet = [0, 1, 64].into_iter().collect();
    let extra_high: CpuSet = [0, 64, 256].into_iter().collect();

    assert!(empty.is_subset(&empty));
    assert!(empty.is_subset(&superset));
    assert!(!superset.is_subset(&empty));
    assert!(superset.is_subset(&superset));
    assert!(subset.is_subset(&superset));
    assert!(low_only.is_subset(&superset));
    assert!(!superset.is_subset(&low_only));
    assert!(!extra_low.is_subset(&superset));
    assert!(!extra_high.is_subset(&superset));
}
