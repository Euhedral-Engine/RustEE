use super::*;
use crate::topology::source;

fn affinity_bytes(groups: &[(u16, u64)]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for &(group, mask) in groups {
        bytes.extend_from_slice(&mask.to_le_bytes()[..KAFFINITY_BYTES]);
        bytes.extend_from_slice(&group.to_le_bytes());
        bytes.extend_from_slice(&[0; 6]);
    }
    bytes
}

fn record(relationship: u32, payload: Vec<u8>) -> Vec<u8> {
    let mut bytes = relationship.to_le_bytes().to_vec();
    bytes.extend_from_slice(&(payload.len() as u32 + 8).to_le_bytes());
    bytes.extend(payload);
    bytes
}

pub(crate) fn processor(relationship: u32, class: u8, groups: &[(u16, u64)]) -> Vec<u8> {
    let mut payload = vec![0u8; 24];
    payload[1] = class;
    payload[22..24].copy_from_slice(&(groups.len() as u16).to_le_bytes());
    payload.extend(affinity_bytes(groups));
    record(relationship, payload)
}

/// `count` overrides the group count field, as older Windows leaves it zero.
pub(crate) fn cache(level: u8, kind: u32, size: u32, groups: &[(u16, u64)], count: u16) -> Vec<u8> {
    let mut payload = vec![0u8; 32];
    payload[0] = level;
    payload[2..4].copy_from_slice(&64u16.to_le_bytes());
    payload[4..8].copy_from_slice(&size.to_le_bytes());
    payload[8..12].copy_from_slice(&kind.to_le_bytes());
    payload[30..32].copy_from_slice(&count.to_le_bytes());
    payload.extend(affinity_bytes(groups));
    record(RELATION_CACHE, payload)
}

/// A hybrid package: two SMT performance cores (class 2), two efficiency cores (class 1) and one
/// low-power core (class 0).
pub(crate) fn hybrid() -> Vec<u8> {
    [
        processor(RELATION_PROCESSOR_PACKAGE, 0, &[(0, 0x7f)]),
        processor(RELATION_PROCESSOR_CORE, 2, &[(0, 0b11)]),
        processor(RELATION_PROCESSOR_CORE, 2, &[(0, 0b1100)]),
        processor(RELATION_PROCESSOR_CORE, 1, &[(0, 0b1_0000)]),
        processor(RELATION_PROCESSOR_CORE, 1, &[(0, 0b10_0000)]),
        processor(RELATION_PROCESSOR_CORE, 0, &[(0, 0b100_0000)]),
        cache(1, CACHE_DATA, 48 * 1024, &[(0, 0b11)], 1),
        cache(1, 1, 32 * 1024, &[(0, 0b11)], 1),
        cache(2, CACHE_UNIFIED, 2 << 20, &[(0, 0b1111)], 0),
        cache(3, 3, 1 << 20, &[(0, 0x7f)], 1),
        record(4, vec![0; 16]),
    ]
    .concat()
}

#[test]
fn hybrid_cores_and_caches() {
    let records = parse(&hybrid()).unwrap();
    let input = translate(&records).unwrap();
    let kinds: Vec<CoreKind> = input.cpus.iter().map(|cpu| cpu.kind).collect();
    assert_eq!(
        kinds,
        [
            CoreKind::Performance,
            CoreKind::Performance,
            CoreKind::Performance,
            CoreKind::Performance,
            CoreKind::Efficiency,
            CoreKind::Efficiency,
            CoreKind::Efficiency,
        ]
    );
    assert_eq!(input.cpus[1].core_key, "windows:core:g0=0000000000000003");
    assert_eq!(
        input.cpus[0].socket_key,
        "windows:package:g0=000000000000007f"
    );
    // The instruction and trace caches are dropped; the pre-Windows 11 L2 record still reads.
    let caches: Vec<(u8, Vec<usize>)> = input
        .caches
        .iter()
        .map(|cache| (cache.level, cache.sharers.iter().collect()))
        .collect();
    assert_eq!(caches, [(1, vec![0, 1]), (2, vec![0, 1, 2, 3])]);
    assert_eq!(source::normalize(input).unwrap().cpu_span(), 7);
}

#[test]
fn second_group_cpus_start_at_64() {
    let buffer = [
        processor(RELATION_PROCESSOR_PACKAGE, 0, &[(0, 0b1), (1, 0b1)]),
        processor(RELATION_PROCESSOR_CORE, 0, &[(0, 0b1)]),
        processor(RELATION_PROCESSOR_CORE, 0, &[(1, 0b1)]),
    ]
    .concat();
    let input = translate(&parse(&buffer).unwrap()).unwrap();
    let ids: Vec<usize> = input.cpus.iter().map(|cpu| cpu.id).collect();
    assert_eq!(ids, [0, 64]);
    assert_eq!(
        input.cpus[1].socket_key,
        "windows:package:g0=0000000000000001;g1=0000000000000001"
    );
    assert!(input.cpus.iter().all(|cpu| cpu.kind == CoreKind::Unknown));
    assert!(source::normalize(input).is_ok());
}

#[test]
fn malformed_buffers_and_inconsistent_ownership_are_rejected() {
    let good = processor(RELATION_PROCESSOR_CORE, 0, &[(0, 1)]);
    assert!(parse(&good[..good.len() - 1]).is_none());
    let mut tiny = good.clone();
    tiny[4..8].copy_from_slice(&4u32.to_le_bytes());
    assert!(parse(&tiny).is_none());
    assert_eq!(parse(&[]), Some(vec![]));

    let orphan = parse(&good).unwrap();
    assert!(
        translate(&orphan)
            .unwrap_err()
            .contains("exactly one package")
    );
    let doubled = parse(
        &[
            processor(RELATION_PROCESSOR_PACKAGE, 0, &[(0, 0b11)]),
            processor(RELATION_PROCESSOR_CORE, 0, &[(0, 0b11)]),
            processor(RELATION_PROCESSOR_CORE, 0, &[(0, 0b10)]),
        ]
        .concat(),
    )
    .unwrap();
    assert!(translate(&doubled).unwrap_err().contains("conflicting"));
    let empty = parse(&processor(RELATION_PROCESSOR_PACKAGE, 0, &[(0, 0)])).unwrap();
    assert!(translate(&empty).is_err());
}

#[test]
fn discovery_falls_back_without_a_valid_buffer() {
    assert_eq!(discover(Some(&hybrid()), 1).cpu_span(), 7);
    assert_eq!(discover(None, 3).cpu_span(), 3);
    assert_eq!(discover(Some(&[1, 2, 3]), 2).cpu_span(), 2);
}
