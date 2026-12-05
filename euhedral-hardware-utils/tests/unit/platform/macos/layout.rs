use super::*;
use std::collections::HashMap;

/// An M1 Pro: two efficiency cores sharing a 4 MiB L2, eight performance cores in two 12 MiB
/// L2 clusters.
fn m1_pro() -> HashMap<&'static str, u64> {
    HashMap::from([
        ("hw.logicalcpu", 10),
        ("hw.physicalcpu", 10),
        ("hw.nperflevels", 2),
        ("hw.perflevel0.logicalcpu", 8),
        ("hw.perflevel0.l1dcachesize", 128 * 1024),
        ("hw.perflevel0.l2cachesize", 12 * 1024 * 1024),
        ("hw.perflevel0.cpusperl2", 4),
        ("hw.perflevel1.logicalcpu", 2),
        ("hw.perflevel1.l1dcachesize", 64 * 1024),
        ("hw.perflevel1.l2cachesize", 4 * 1024 * 1024),
        ("hw.perflevel1.cpusperl2", 2),
        ("hw.l1dcachesize", 64 * 1024),
        ("hw.l2cachesize", 4 * 1024 * 1024),
        ("hw.cachelinesize", 128),
    ])
}

#[test]
fn efficiency_cores_come_first_with_their_own_caches() {
    let input = collect(&m1_pro(), 1);
    let kinds: Vec<CoreKind> = input.cpus.iter().map(|cpu| cpu.kind).collect();
    assert_eq!(&kinds[..2], [CoreKind::Efficiency; 2]);
    assert_eq!(&kinds[2..], [CoreKind::Performance; 8]);
    assert_eq!(input.cpus[9].core_key, "macos:core:00000009");

    let l2: Vec<(u64, Vec<usize>)> = input
        .caches
        .iter()
        .filter(|cache| cache.level == 2)
        .map(|cache| (cache.size_bytes, cache.sharers.iter().collect()))
        .collect();
    assert_eq!(
        l2,
        [
            (4 * 1024 * 1024, vec![0, 1]),
            (12 * 1024 * 1024, vec![2, 3, 4, 5]),
            (12 * 1024 * 1024, vec![6, 7, 8, 9]),
        ]
    );
    let l1: Vec<u64> = input
        .caches
        .iter()
        .filter(|c| c.level == 1)
        .map(|c| c.size_bytes)
        .collect();
    assert_eq!(l1, [[64 * 1024; 2].as_slice(), &[128 * 1024; 8]].concat());
    assert!(
        input
            .caches
            .iter()
            .all(|cache| cache.line_size_bytes == 128 && cache.level != 3)
    );

    let topology = source::normalize(input).unwrap();
    assert_eq!(topology.cpu_span(), 10);
}

#[test]
fn mismatched_levels_are_homogeneous_with_smt_siblings() {
    let sysctl = HashMap::from([
        ("hw.logicalcpu", 8),
        ("hw.physicalcpu", 4),
        ("hw.nperflevels", 2),
        ("hw.perflevel0.logicalcpu", 3),
        ("hw.perflevel1.logicalcpu", 3),
        ("hw.l1dcachesize", 32 * 1024),
        ("hw.l2cachesize", 256 * 1024),
        ("hw.perflevel0.cpusperl2", 2),
        ("hw.l3cachesize", 8 * 1024 * 1024),
    ]);
    let input = collect(&sysctl, 1);
    assert!(input.cpus.iter().all(|cpu| cpu.kind == CoreKind::Unknown));
    assert_eq!(input.cpus[1].core_key, input.cpus[0].core_key);
    assert_ne!(input.cpus[2].core_key, input.cpus[1].core_key);
    let sharers = |level| -> Vec<Vec<usize>> {
        input
            .caches
            .iter()
            .filter(|cache| cache.level == level)
            .map(|cache| cache.sharers.iter().collect())
            .collect()
    };
    assert_eq!(sharers(1), [vec![0, 1], vec![2, 3], vec![4, 5], vec![6, 7]]);
    assert_eq!(sharers(2), sharers(1));
    assert_eq!(sharers(3), [(0..8).collect::<Vec<_>>()]);
    assert_eq!(input.caches[0].line_size_bytes, 64);
    assert!(source::normalize(input).is_ok());
}

#[test]
fn missing_sysctls_use_the_processor_count() {
    let input = collect(&HashMap::new(), 3);
    assert_eq!(input.cpus.len(), 3);
    assert!(input.caches.is_empty());
    assert_eq!(discover(&HashMap::new(), 3).cpu_span(), 3);
}

#[test]
fn groups_cover_the_range_exactly() {
    let all: Vec<Vec<usize>> = groups(2, 5, 2).map(|set| set.iter().collect()).collect();
    assert_eq!(all, [vec![2, 3], vec![4, 5], vec![6]]);
    assert_eq!(groups(0, 3, 0).count(), 3);
    assert_eq!(groups(0, 0, 4).count(), 0);
}
