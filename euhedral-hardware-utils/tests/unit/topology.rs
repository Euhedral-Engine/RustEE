use super::source::{CoreKind, LogicalCpu, TopologyInput, normalize};
use super::*;

fn sparse() -> Topology {
    let cpu = |id: usize, socket: usize, core: usize| LogicalCpu {
        id,
        socket_key: format!("linux:package:{socket:010}"),
        die_key: "linux:die:0000000000".to_string(),
        core_key: format!("linux:core:{core:010}"),
        kind: CoreKind::Unknown,
    };
    normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus: vec![
            cpu(0, 0, 0),
            cpu(1, 0, 1),
            cpu(2, 0, 2),
            cpu(3, 0, 3),
            cpu(6, 1, 0),
            cpu(7, 1, 1),
        ],
        caches: Vec::new(),
    })
    .unwrap()
}

#[test]
fn presence_matches_the_nullable_lookups_on_sparse_ids() {
    let topology = sparse();
    assert_eq!(topology.cpu_span(), 8);
    assert_eq!(topology.cpu_count(), 6);
    for cpu in 0..10 {
        assert_eq!(
            topology.is_active_cpu(cpu),
            topology.cpu_info(cpu).is_some(),
            "{cpu}"
        );
        assert_eq!(
            topology.cpu_info_or_err(cpu).is_ok(),
            topology.is_active_cpu(cpu)
        );
    }
    assert!(!topology.is_active_core(6));
    assert!(topology.is_active_socket(1) && !topology.is_active_socket(2));
}

#[test]
fn strict_lookups_name_the_id_and_the_active_ranges() {
    let topology = sparse();
    let error = topology.cpu_info_or_err(4).unwrap_err();
    assert_eq!(
        error.to_string(),
        "cpu 4 is not an active logical CPU (active: 0-3,6-7)"
    );
    assert_eq!(
        topology.core_info_or_err(9).unwrap_err().to_string(),
        "core 9 is not an active core (active: 0-5)"
    );
    assert_eq!(
        topology.socket_info_or_err(3).unwrap_err().to_string(),
        "socket 3 is not an active socket (active: 0-1)"
    );
    assert!(topology.cache_layout_or_err(5).is_err());
}

#[test]
fn ranges_formats_runs_and_singletons() {
    assert_eq!(ranges([0, 1, 2, 3, 6, 7]), "0-3,6-7");
    assert_eq!(ranges([5]), "5");
    assert_eq!(ranges([1, 3, 4]), "1,3-4");
    assert_eq!(ranges(std::iter::empty()), "");
}

#[test]
fn records_display_like_upstream() {
    let topology = sparse();
    assert_eq!(
        topology.cpu_info(6).unwrap().to_string(),
        "CpuInfo: [cpu = 6, core = 4, socket = 1]"
    );
    assert_eq!(
        topology.socket_info(1).unwrap().to_string(),
        "SocketInfo: [cpuHexMask = \"c0\", coreHexMask = \"30\", socket = 1]"
    );
    assert!(
        topology
            .cache_layout(0)
            .unwrap()
            .to_string()
            .contains("bytesL3 = 4MB")
    );
    assert!(topology.to_string().lines().count() > 20);
}

#[test]
fn the_system_topology_is_consistent() {
    let topology = Topology::system();
    assert!(topology.cpu_count() >= 1);
    assert_eq!(topology.cpu_set().len(), topology.cpu_count());
    assert_eq!(topology.cpu_set().span(), topology.cpu_span());
    assert_eq!(
        topology.p_core_set().union(topology.e_core_set()),
        *topology.core_set()
    );
    for cpu in topology.cpu_set() {
        let info = topology.cpu_info(cpu).unwrap();
        assert!(topology.core_info(info.core).unwrap().cpus.contains(cpu));
        assert!(
            topology
                .socket_info(info.socket)
                .unwrap()
                .cpus
                .contains(cpu)
        );
    }
}
