use super::*;

fn fallback_cpu(id: usize, core: usize, kind: CoreKind) -> LogicalCpu {
    LogicalCpu {
        id,
        socket_key: "fallback:package:0".to_string(),
        die_key: "fallback:die:0".to_string(),
        core_key: format!("fallback:core:{core:08x}"),
        kind,
    }
}

fn input(cpus: Vec<LogicalCpu>) -> TopologyInput {
    TopologyInput {
        provider: "fallback".to_string(),
        cpus,
        caches: Vec::new(),
    }
}

#[test]
fn accepts_the_maximum_logical_id_and_rejects_the_next() {
    let id = MAX_LOGICAL_CPU_ID;
    let topology = normalize(input(vec![fallback_cpu(id, id, CoreKind::Unknown)])).unwrap();
    assert_eq!(topology.cpu_span(), 1_048_576);
    let error = normalize(input(vec![fallback_cpu(id + 1, 0, CoreKind::Unknown)])).unwrap_err();
    assert_eq!(error.category, "logical-id");
}

#[test]
fn rejects_duplicate_ids_and_conflicting_sibling_kinds() {
    let cpu = fallback_cpu(0, 0, CoreKind::Performance);
    assert_eq!(
        normalize(input(vec![cpu.clone(), cpu]))
            .unwrap_err()
            .category,
        "logical-id"
    );
    let siblings = vec![
        fallback_cpu(0, 0, CoreKind::Performance),
        fallback_cpu(1, 0, CoreKind::Efficiency),
    ];
    assert_eq!(
        normalize(input(siblings)).unwrap_err().category,
        "core-kind"
    );
}

#[test]
fn rejects_the_index_budget_before_building_per_core_masks() {
    let cpus = (0..18)
        .map(|core| fallback_cpu(1_000_000 + core, core, CoreKind::Unknown))
        .collect();
    assert_eq!(
        normalize(input(cpus)).unwrap_err().category,
        "core-index-sum"
    );
}

#[test]
fn rejects_more_active_cpus_than_the_bound_before_anything_else() {
    let cpus = vec![fallback_cpu(0, 0, CoreKind::Unknown); MAX_ACTIVE_CPUS + 1];
    assert_eq!(normalize(input(cpus)).unwrap_err().category, "active-count");
    assert_eq!(
        normalize(input(Vec::new())).unwrap_err().category,
        "logical-cpus"
    );
}

#[test]
fn shuffled_input_produces_an_identical_topology() {
    let mut cpus = vec![
        fallback_cpu(8, 8, CoreKind::Unknown),
        fallback_cpu(0, 0, CoreKind::Unknown),
        fallback_cpu(2, 2, CoreKind::Unknown),
    ];
    let first = normalize(input(cpus.clone())).unwrap();
    cpus.reverse();
    assert_eq!(normalize(input(cpus)).unwrap(), first);
}

#[test]
fn rejects_keys_outside_the_provider_encoding() {
    let mut cpu = fallback_cpu(0, 0, CoreKind::Unknown);
    cpu.core_key = "fallback:core:0".to_string();
    assert_eq!(
        normalize(input(vec![cpu])).unwrap_err().category,
        "source-key"
    );
    let mut upper = fallback_cpu(0, 0, CoreKind::Unknown);
    upper.die_key = "fallback:Die:0".to_string();
    assert_eq!(
        normalize(input(vec![upper])).unwrap_err().category,
        "die-key"
    );
    let mut linux = fallback_cpu(0, 0, CoreKind::Unknown);
    linux.socket_key = "linux:package:0000000000".to_string();
    let error = normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus: vec![linux],
        caches: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(error.category, "source-key");
}

#[test]
fn caches_resolve_to_unique_observations_or_documented_defaults() {
    let cpus = vec![
        fallback_cpu(0, 0, CoreKind::Unknown),
        fallback_cpu(1, 0, CoreKind::Unknown),
        fallback_cpu(2, 1, CoreKind::Unknown),
    ];
    let caches = vec![
        CacheDomain {
            level: 1,
            size_bytes: 48 * 1024,
            line_size_bytes: 64,
            sharers: [0, 1].into_iter().collect(),
        },
        // Two different L2 observations for CPU 2 are ambiguous, so it uses the default.
        CacheDomain {
            level: 2,
            size_bytes: 1 << 20,
            line_size_bytes: 128,
            sharers: [2].into_iter().collect(),
        },
        CacheDomain {
            level: 2,
            size_bytes: 2 << 20,
            line_size_bytes: 128,
            sharers: [2].into_iter().collect(),
        },
        // Inactive sharers are dropped; an invalid line size becomes 64.
        CacheDomain {
            level: 3,
            size_bytes: 8 << 20,
            line_size_bytes: 3,
            sharers: [0, 1, 2, 9].into_iter().collect(),
        },
    ];
    let topology = normalize(TopologyInput {
        provider: "fallback".to_string(),
        cpus,
        caches,
    })
    .unwrap();
    let cpu0 = topology.cache_layout(0).unwrap();
    assert_eq!((cpu0.bytes_l1, cpu0.shares_l1()), (48 * 1024, 2));
    assert_eq!(
        (cpu0.bytes_l2, cpu0.mask_l2.clone()),
        (DEFAULT_L2_BYTES, [0, 1].into_iter().collect())
    );
    assert_eq!((cpu0.bytes_l3, cpu0.shares_l3()), (8 << 20, 3));
    let cpu2 = topology.cache_layout(2).unwrap();
    assert_eq!(cpu2.bytes_l1, DEFAULT_L1_BYTES);
    assert_eq!(
        (cpu2.bytes_l2, cpu2.cache_line_bytes),
        (DEFAULT_L2_BYTES, 64)
    );
    assert_eq!(topology.cache_line_bytes(), 64);
    assert_eq!(topology.socket_l3_cache_bytes(0), 8 << 20);
}

#[test]
fn fallback_has_one_socket_and_one_core_per_cpu() {
    let topology = fallback(0);
    assert_eq!(
        (
            topology.cpu_span(),
            topology.core_count(),
            topology.socket_count()
        ),
        (1, 1, 1)
    );
    let topology = fallback(4);
    assert_eq!(topology.core_count(), 4);
    assert_eq!(topology.cpu_set(), &CpuSet::range(0, 4));
    assert_eq!(topology.p_core_set(), &CpuSet::range(0, 4));
    assert!(topology.e_cpu_set().is_empty());
}

fn linux_cpu(id: usize, socket: usize, core: usize, kind: CoreKind) -> LogicalCpu {
    LogicalCpu {
        id,
        socket_key: format!("linux:package:{socket:010}"),
        die_key: "linux:die:0000000000".to_string(),
        core_key: format!("linux:core:{core:010}"),
        kind,
    }
}

#[test]
fn cache_resolution_handles_multi_socket_duplicates_cross_socket_and_ambiguity() {
    // Two sockets with sparse CPU ids spanning multiple CpuSet words.
    let cpus = vec![
        linux_cpu(0, 0, 0, CoreKind::Performance),
        linux_cpu(1, 0, 0, CoreKind::Performance),
        linux_cpu(64, 0, 1, CoreKind::Performance),
        linux_cpu(65, 0, 1, CoreKind::Performance),
        linux_cpu(130, 1, 0, CoreKind::Efficiency),
        linux_cpu(131, 1, 0, CoreKind::Efficiency),
    ];
    let caches = vec![
        // Duplicate L1 reports with one invalid line size (3 -> 64) and one explicit 64.
        CacheDomain {
            level: 1,
            size_bytes: 48 * 1024,
            line_size_bytes: 3,
            sharers: [0, 1, 999].into_iter().collect(),
        },
        CacheDomain {
            level: 1,
            size_bytes: 48 * 1024,
            line_size_bytes: 64,
            sharers: [0, 1].into_iter().collect(),
        },
        // Valid L2 with 128-byte line size for core (0, 1).
        CacheDomain {
            level: 2,
            size_bytes: 1 << 20,
            line_size_bytes: 128,
            sharers: [0, 1].into_iter().collect(),
        },
        // Ambiguous L2 for core (64, 65): two different sizes must fall back to defaults.
        CacheDomain {
            level: 2,
            size_bytes: 512 * 1024,
            line_size_bytes: 64,
            sharers: [64, 65].into_iter().collect(),
        },
        CacheDomain {
            level: 2,
            size_bytes: 1 << 20,
            line_size_bytes: 64,
            sharers: [64, 65].into_iter().collect(),
        },
        // Socket 0 L3 reported twice with inactive CPU mixed in.
        CacheDomain {
            level: 3,
            size_bytes: 16 << 20,
            line_size_bytes: 64,
            sharers: [0, 1, 64, 65, 500].into_iter().collect(),
        },
        CacheDomain {
            level: 3,
            size_bytes: 16 << 20,
            line_size_bytes: 0,
            sharers: [0, 1, 64, 65].into_iter().collect(),
        },
        // Cross-socket L3 must be dropped even though it covers socket 1 too.
        CacheDomain {
            level: 3,
            size_bytes: 32 << 20,
            line_size_bytes: 64,
            sharers: [0, 130, 131].into_iter().collect(),
        },
        // Ignored levels and zero size.
        CacheDomain {
            level: 0,
            size_bytes: 4096,
            line_size_bytes: 64,
            sharers: [130, 131].into_iter().collect(),
        },
        CacheDomain {
            level: 4,
            size_bytes: 64 << 20,
            line_size_bytes: 64,
            sharers: [130, 131].into_iter().collect(),
        },
        CacheDomain {
            level: 1,
            size_bytes: 0,
            line_size_bytes: 64,
            sharers: [130, 131].into_iter().collect(),
        },
    ];

    let topology = normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus,
        caches,
    })
    .unwrap();

    let cpu0 = topology.cache_layout(0).unwrap();
    assert_eq!(cpu0.bytes_l1, 48 * 1024);
    assert_eq!(cpu0.mask_l1, [0, 1].into_iter().collect());
    assert_eq!(cpu0.bytes_l2, 1 << 20);
    assert_eq!(cpu0.bytes_l3, 16 << 20);
    assert_eq!(cpu0.mask_l3, [0, 1, 64, 65].into_iter().collect());
    assert_eq!(cpu0.cache_line_bytes, 128);

    let cpu64 = topology.cache_layout(64).unwrap();
    assert_eq!(cpu64.bytes_l1, DEFAULT_L1_BYTES);
    assert_eq!(cpu64.bytes_l2, DEFAULT_L2_BYTES);
    assert_eq!(cpu64.mask_l2, [64, 65].into_iter().collect());
    assert_eq!(cpu64.bytes_l3, 16 << 20);
    assert_eq!(cpu64.cache_line_bytes, DEFAULT_LINE_BYTES);

    let cpu130 = topology.cache_layout(130).unwrap();
    assert_eq!(cpu130.bytes_l1, DEFAULT_L1_BYTES);
    assert_eq!(cpu130.bytes_l2, DEFAULT_L2_BYTES);
    assert_eq!(cpu130.bytes_l3, DEFAULT_L3_BYTES);
    assert_eq!(cpu130.mask_l3, [130, 131].into_iter().collect());
    assert_eq!(topology.cache_line_bytes(), 128);
    assert_eq!(topology.socket_l3_cache_bytes(0), 16 << 20);
    assert_eq!(topology.socket_l3_cache_bytes(1), DEFAULT_L3_BYTES);
}

#[test]
fn normalizes_large_multi_socket_topology_with_duplicate_shared_caches() {
    let sockets = if cfg!(miri) { 2 } else { 4 };
    let cores_per_socket = if cfg!(miri) { 4 } else { 64 };
    let threads_per_core = 2usize;
    let cpus_per_socket = cores_per_socket * threads_per_core;
    let total_cpus = sockets * cpus_per_socket;

    let mut cpus = Vec::with_capacity(total_cpus);
    let mut caches = Vec::with_capacity(total_cpus * 3);
    for socket in 0..sockets {
        let socket_start = socket * cpus_per_socket;
        let socket_mask = CpuSet::range(socket_start, socket_start + cpus_per_socket);
        let l3_bytes = (32 + socket as u64 * 16) << 20;
        for core in 0..cores_per_socket {
            let core_start = socket_start + core * threads_per_core;
            let core_mask = CpuSet::range(core_start, core_start + threads_per_core);
            for thread in 0..threads_per_core {
                let id = core_start + thread;
                cpus.push(linux_cpu(id, socket, core, CoreKind::Performance));
                caches.push(CacheDomain {
                    level: 1,
                    size_bytes: 48 * 1024,
                    line_size_bytes: 64,
                    sharers: core_mask.clone(),
                });
                caches.push(CacheDomain {
                    level: 2,
                    size_bytes: 1 << 20,
                    line_size_bytes: 64,
                    sharers: core_mask.clone(),
                });
                caches.push(CacheDomain {
                    level: 3,
                    size_bytes: l3_bytes,
                    line_size_bytes: 64,
                    sharers: socket_mask.clone(),
                });
            }
        }
    }

    let topology = normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus,
        caches,
    })
    .unwrap();

    assert_eq!(topology.cpu_count(), total_cpus);
    assert_eq!(topology.socket_count(), sockets);
    assert_eq!(topology.core_count(), sockets * cores_per_socket);
    for socket in 0..sockets {
        let expected_l3 = (32 + socket as u64 * 16) << 20;
        assert_eq!(topology.socket_l3_cache_bytes(socket), expected_l3);
        let socket_start = socket * cpus_per_socket;
        let expected_socket_mask = CpuSet::range(socket_start, socket_start + cpus_per_socket);
        let first = topology.cache_layout(socket_start).unwrap();
        assert_eq!(first.bytes_l1, 48 * 1024);
        assert_eq!(first.bytes_l2, 1 << 20);
        assert_eq!(first.bytes_l3, expected_l3);
        assert_eq!(first.mask_l3, expected_socket_mask);
    }
}
