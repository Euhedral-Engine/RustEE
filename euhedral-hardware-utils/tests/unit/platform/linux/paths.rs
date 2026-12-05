use super::*;
use crate::platform::testing::{TempDir, write};

const V2_MOUNTINFO: &str = "29 23 0:26 / /sys/fs/cgroup rw,nosuid,nodev,noexec,relatime shared:4 - cgroup2 cgroup2 rw,nsdelegate\n\
                                22 1 8:1 / / rw,relatime - ext4 /dev/sda1 rw\n";

#[test]
fn unified_hierarchy() {
    let dir = TempDir::new("paths-v2");
    write(dir.path(), "proc/self/mountinfo", V2_MOUNTINFO);
    write(dir.path(), "proc/self/cgroup", "0::/user.slice/app.scope\n");
    write(
        dir.path(),
        "sys/fs/cgroup/user.slice/app.scope/cpu.max",
        "max 100000\n",
    );
    write(dir.path(), "sys/fs/cgroup/cpu.max", "host\n");
    let paths = LinuxPaths::discover(dir.path());
    assert_eq!(paths.mode(), CgroupMode::V2);
    assert_eq!(
        paths.v2("cpu.max"),
        Some(
            dir.path()
                .join("sys/fs/cgroup/user.slice/app.scope/cpu.max")
        )
    );
    // A file missing from the process's cgroup is never taken from the host's root cgroup.
    write(dir.path(), "sys/fs/cgroup/memory.max", "1\n");
    assert_eq!(paths.v2("memory.max"), None);
}

#[test]
fn a_namespaced_mount_root_is_stripped() {
    let dir = TempDir::new("paths-ns");
    write(
        dir.path(),
        "proc/self/mountinfo",
        "40 30 0:30 /kubepods/pod1 /sys/fs/cgroup ro - cgroup2 cgroup rw\n",
    );
    write(dir.path(), "proc/self/cgroup", "0::/kubepods/pod1/ctr\n");
    write(dir.path(), "sys/fs/cgroup/ctr/cpu.stat", "usage_usec 1\n");
    let paths = LinuxPaths::discover(dir.path());
    assert_eq!(
        paths.v2("cpu.stat"),
        Some(dir.path().join("sys/fs/cgroup/ctr/cpu.stat"))
    );
}

#[test]
fn v1_controllers_and_escaped_mount_points() {
    let dir = TempDir::new("paths-v1");
    write(
        dir.path(),
        "proc/self/mountinfo",
        "31 25 0:27 / /sys/fs/cgroup/cpu,cpuacct rw,nosuid - cgroup cgroup rw,cpu,cpuacct\n\
             32 25 0:28 / /sys/fs/cgroup/mem\\040ory rw - cgroup cgroup rw,memory\n\
             33 25 0:29 / /sys/fs/cgroup/systemd rw - cgroup cgroup rw,xattr,name=systemd\n",
    );
    write(
        dir.path(),
        "proc/self/cgroup",
        "4:cpu,cpuacct:/docker/abc\n3:memory:/docker/abc\n1:name=systemd:/docker/abc\n",
    );
    write(
        dir.path(),
        "sys/fs/cgroup/cpu,cpuacct/docker/abc/cpu.cfs_quota_us",
        "50000\n",
    );
    write(
        dir.path(),
        "sys/fs/cgroup/mem ory/docker/abc/memory.limit_in_bytes",
        "1024\n",
    );
    let paths = LinuxPaths::discover(dir.path());
    assert_eq!(paths.mode(), CgroupMode::V1);
    assert!(paths.v1("cpu", "cpu.cfs_quota_us").is_some());
    assert!(paths.v1("cpuacct", "cpu.cfs_quota_us").is_some());
    assert!(paths.v1("memory", "memory.limit_in_bytes").is_some());
    assert_eq!(paths.v1("cpuset", "cpuset.cpus"), None);
}

#[test]
fn hybrid_and_bare_host() {
    let dir = TempDir::new("paths-hybrid");
    write(
        dir.path(),
        "proc/self/mountinfo",
        "31 25 0:27 / /sys/fs/cgroup/memory rw - cgroup cgroup rw,memory\n\
             30 25 0:26 / /sys/fs/cgroup/unified rw - cgroup2 cgroup2 rw\n",
    );
    write(dir.path(), "proc/self/cgroup", "3:memory:/a\n0::/a\n");
    write(dir.path(), "sys/fs/cgroup/memory/a/memory.stat", "");
    write(dir.path(), "sys/fs/cgroup/unified/a/cgroup.procs", "");
    assert_eq!(LinuxPaths::discover(dir.path()).mode(), CgroupMode::Hybrid);

    let bare = TempDir::new("paths-bare");
    let paths = LinuxPaths::discover(bare.path());
    assert_eq!(paths.mode(), CgroupMode::BareHost);
    assert_eq!(paths.proc("stat"), bare.path().join("proc/stat"));
}

#[test]
fn hierarchy_paths_cannot_escape_the_mount() {
    let dir = TempDir::new("paths-escape");
    write(dir.path(), "proc/self/mountinfo", V2_MOUNTINFO);
    write(dir.path(), "proc/self/cgroup", "0::/../../etc\n");
    assert_eq!(
        LinuxPaths::discover(dir.path()).mode(),
        CgroupMode::BareHost
    );
}
