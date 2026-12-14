use super::*;
use crate::platform::testing::{TempDir, write};

fn cpu(root: &Path, id: usize, package: Option<&str>, core: Option<&str>) {
    let base = format!("devices/system/cpu/cpu{id}");
    write(root, &format!("{base}/uevent"), "");
    if let Some(package) = package {
        write(
            root,
            &format!("{base}/topology/physical_package_id"),
            package,
        );
    }
    if let Some(core) = core {
        write(root, &format!("{base}/topology/core_id"), core);
    }
}

fn cache(root: &Path, id: usize, index: usize, kind: &str, level: u8, size: &str, map: &str) {
    let base = format!("devices/system/cpu/cpu{id}/cache/index{index}");
    write(root, &format!("{base}/type"), kind);
    write(root, &format!("{base}/level"), &level.to_string());
    write(root, &format!("{base}/size"), size);
    write(root, &format!("{base}/coherency_line_size"), "64");
    write(root, &format!("{base}/shared_cpu_map"), map);
}

fn frequency(root: &Path, id: usize, khz: u64) {
    write(
        root,
        &format!("devices/system/cpu/cpu{id}/cpufreq/cpuinfo_max_freq"),
        &khz.to_string(),
    );
}

fn p_core(topology: &Topology, cpu: usize) -> bool {
    topology
        .core_info(topology.cpu_info(cpu).unwrap().core)
        .unwrap()
        .p_core
}

#[test]
fn scans_a_sparse_multi_socket_tree() {
    let dir = TempDir::new("layout-sparse");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    cache(dir.path(), 0, 0, "Data", 1, "32K", "1");
    cpu(dir.path(), 2, Some("0"), Some("1"));
    cpu(dir.path(), 8, Some("1"), Some("0"));
    let topology = discover(dir.path());
    assert_eq!(topology.system_cpus(), [0, 2, 8]);
    assert_eq!((topology.core_count(), topology.socket_count()), (3, 2));
    assert!(topology.cpu_info(1).is_none());
    assert_ne!(
        topology.cpu_info(0).unwrap().core,
        topology.cpu_info(8).unwrap().core
    );
    assert_eq!(topology.cache_layout(0).unwrap().bytes_l1, 32 << 10);
}

#[test]
fn classifies_hybrid_cores_by_frequency() {
    let dir = TempDir::new("layout-freq");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    frequency(dir.path(), 0, 5_000_000);
    cpu(dir.path(), 1, Some("0"), Some("1"));
    frequency(dir.path(), 1, 3_000_000);
    let topology = discover(dir.path());
    assert!(p_core(&topology, 0));
    assert!(!p_core(&topology, 1));
}

#[test]
fn classifies_hybrid_cores_by_cache_capacity_without_frequencies() {
    let dir = TempDir::new("layout-cache");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    cache(dir.path(), 0, 0, "Data", 1, "64K", "1");
    cache(dir.path(), 0, 1, "Unified", 2, "2M", "1");
    cpu(dir.path(), 1, Some("0"), Some("1"));
    cache(dir.path(), 1, 0, "Data", 1, "32K", "2");
    cache(dir.path(), 1, 1, "Unified", 2, "512K", "2");
    let topology = discover(dir.path());
    assert!(p_core(&topology, 0));
    assert!(!p_core(&topology, 1));
}

#[test]
fn small_or_absent_differences_leave_cores_unclassified() {
    let dir = TempDir::new("layout-homogeneous");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    frequency(dir.path(), 0, 3_000_000);
    cpu(dir.path(), 1, Some("0"), Some("1"));
    frequency(dir.path(), 1, 3_000_000);
    cpu(dir.path(), 2, Some("0"), Some("2"));
    // A preferred core boosting 10% higher is not an efficiency split.
    frequency(dir.path(), 2, 3_300_000);
    let topology = discover(dir.path());
    assert!((0..3).all(|cpu| p_core(&topology, cpu)));
    assert!(topology.e_core_set().is_empty());
}

#[test]
fn hybrid_pmu_lists_take_precedence() {
    let dir = TempDir::new("layout-pmu");
    for id in 0..4 {
        cpu(dir.path(), id, Some("0"), Some(&id.to_string()));
        frequency(dir.path(), id, 4_000_000);
    }
    write(dir.path(), "devices/cpu_core/cpus", "0-1\n");
    write(dir.path(), "devices/cpu_atom/cpus", "2-3\n");
    let topology = discover(dir.path());
    assert_eq!(topology.p_cpu_set(), &CpuSet::range(0, 2));
    assert_eq!(topology.e_cpu_set(), &CpuSet::range(2, 4));
}

#[test]
fn cpu_capacity_classifies_arm_big_little() {
    let dir = TempDir::new("layout-capacity");
    for (id, capacity) in [(0, "1024"), (1, "1024"), (2, "446"), (3, "446")] {
        cpu(dir.path(), id, Some("0"), Some(&id.to_string()));
        write(
            dir.path(),
            &format!("devices/system/cpu/cpu{id}/cpu_capacity"),
            capacity,
        );
    }
    let topology = discover(dir.path());
    assert_eq!(topology.e_cpu_set(), &CpuSet::range(2, 4));
}

#[test]
fn an_unreadable_root_falls_back() {
    let dir = TempDir::new("layout-missing");
    let topology = discover(&dir.path().join("nonexistent"));
    let expected = std::thread::available_parallelism().map_or(1, |n| n.get());
    assert_eq!(topology.cpu_count(), expected);
    assert!(topology.cpu_info(0).is_some());
}

#[test]
fn an_empty_sysfs_tree_falls_back_to_available_parallelism() {
    let dir = TempDir::new("layout-empty");
    std::fs::create_dir_all(dir.path().join("devices/system/cpu")).unwrap();
    let topology = discover(dir.path());
    let expected = std::thread::available_parallelism().map_or(1, |n| n.get());
    assert!(topology.cpu_count() >= 1);
    assert_eq!(topology.cpu_count(), expected);
    assert!(topology.cpu_info(0).is_some());
}

#[test]
fn offline_cpus_are_excluded() {
    let dir = TempDir::new("layout-offline");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    cpu(dir.path(), 1, Some("0"), Some("1"));
    cache(dir.path(), 2, 0, "Data", 1, "32K", "4");
    cpu(dir.path(), 3, Some("0"), Some("3"));
    write(dir.path(), "devices/system/cpu/online", "0-1,3\n");
    let topology = discover(dir.path());
    assert_eq!(topology.system_cpus(), [0, 1, 3]);
    assert_eq!(topology.core_count(), 3);
    assert!(topology.cache_layout(2).is_none());
    assert!(
        topology
            .cache_layouts()
            .all(|layout| !layout.mask_l1.contains(2))
    );
}

#[test]
fn missing_identities_neither_merge_nor_inflate() {
    let dir = TempDir::new("layout-identity");
    for id in 0..4 {
        write(
            dir.path(),
            &format!("devices/system/cpu/cpu{id}/uevent"),
            "",
        );
    }
    let topology = discover(dir.path());
    assert_eq!(
        (
            topology.cpu_count(),
            topology.socket_count(),
            topology.core_count()
        ),
        (4, 1, 4)
    );

    let dir = TempDir::new("layout-core-id");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    cpu(dir.path(), 5, Some("0"), None);
    cpu(dir.path(), 6, Some("0"), None);
    let topology = discover(dir.path());
    assert_eq!(topology.core_count(), 3);

    let dir = TempDir::new("layout-package-id");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    cpu(dir.path(), 1, None, Some("0"));
    cpu(dir.path(), 2, None, Some("1"));
    let topology = discover(dir.path());
    assert_eq!(topology.socket_count(), 2);
    let socket = |cpu| topology.cpu_info(cpu).unwrap().socket;
    assert_eq!(socket(0), 0, "real packages keep the low socket ids");
    assert_eq!(socket(1), socket(2));
    assert_ne!(
        topology.cpu_info(0).unwrap().core,
        topology.cpu_info(1).unwrap().core
    );
}

#[test]
fn a_malformed_online_list_keeps_every_cpu() {
    let dir = TempDir::new("layout-online");
    cpu(dir.path(), 0, Some("0"), Some("0"));
    cpu(dir.path(), 1, Some("0"), Some("1"));
    write(dir.path(), "devices/system/cpu/online", "3-1");
    assert_eq!(discover(dir.path()).cpu_count(), 2);
}
