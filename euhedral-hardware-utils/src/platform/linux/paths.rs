//! Locates the calling process's cgroup directories (upstream `LinuxPaths`).
//!
//! Everything is resolved under one filesystem root, `/` in production and a fixture directory in
//! tests, from `<root>/proc/self/mountinfo` and `<root>/proc/self/cgroup`.

use super::fs::read_bounded;
use super::parse::unescape_mount_path;
use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};

/// Which cgroup hierarchies the process is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CgroupMode {
    V2,
    V1,
    /// Both: v1 controllers and the unified hierarchy.
    Hybrid,
    /// No cgroup information; host-wide sources only.
    BareHost,
}

#[derive(Clone, Debug)]
struct Mount {
    /// The hierarchy path mounted, as mountinfo's fourth field.
    root: String,
    /// Where it is mounted, under the filesystem root.
    point: PathBuf,
}

#[derive(Clone, Debug)]
pub(crate) struct LinuxPaths {
    root: PathBuf,
    mode: CgroupMode,
    v2: Option<PathBuf>,
    v1: HashMap<String, PathBuf>,
}

/// `base` joined with an absolute or relative path whose components never climb above `base`.
fn join_under(base: &Path, path: &str) -> Option<PathBuf> {
    let mut joined = base.to_path_buf();
    for component in Path::new(path).components() {
        match component {
            Component::Normal(part) => joined.push(part),
            Component::RootDir | Component::CurDir => {}
            Component::ParentDir | Component::Prefix(_) => return None,
        }
    }
    Some(joined)
}

/// The directory of hierarchy path `path` inside `mount`, if the mount contains it.
fn locate(mount: &Mount, path: &str) -> Option<PathBuf> {
    let root = mount.root.trim_end_matches('/');
    let relative = path.strip_prefix(root)?;
    if !relative.is_empty() && !relative.starts_with('/') {
        return None;
    }
    join_under(&mount.point, relative)
}

impl LinuxPaths {
    /// Reads the cgroup layout under `root`. Missing or malformed files leave the affected hierarchy
    /// unknown; a directory that does not exist is never used.
    pub(crate) fn discover(root: &Path) -> Self {
        let (v2_mounts, v1_mounts) = Self::mounts(root);
        let membership = read_bounded(&root.join("proc/self/cgroup")).unwrap_or_default();
        let mut v2 = None;
        let mut v1 = HashMap::new();
        for line in membership.lines() {
            let mut parts = line.splitn(3, ':');
            let (Some(hierarchy), Some(controllers), Some(path)) =
                (parts.next(), parts.next(), parts.next())
            else {
                continue;
            };
            if hierarchy == "0" && controllers.is_empty() {
                let fallback = Mount {
                    root: "/".into(),
                    point: root.join("sys/fs/cgroup"),
                };
                v2 = v2_mounts
                    .iter()
                    .chain(v2_mounts.is_empty().then_some(&fallback))
                    .find_map(|mount| locate(mount, path).filter(|dir| dir.is_dir()));
            } else {
                for controller in controllers
                    .split(',')
                    .filter(|c| !c.is_empty() && !c.starts_with("name="))
                {
                    let dir = v1_mounts
                        .get(controller)
                        .and_then(|mount| locate(mount, path))
                        .filter(|dir| dir.is_dir());
                    if let Some(dir) = dir {
                        v1.insert(controller.to_owned(), dir);
                    }
                }
            }
        }
        let mode = match (v2.is_some(), !v1.is_empty()) {
            (true, true) => CgroupMode::Hybrid,
            (true, false) => CgroupMode::V2,
            (false, true) => CgroupMode::V1,
            (false, false) => CgroupMode::BareHost,
        };
        Self {
            root: root.to_path_buf(),
            mode,
            v2,
            v1,
        }
    }

    /// The cgroup2 mounts and the v1 mount of each controller.
    fn mounts(root: &Path) -> (Vec<Mount>, HashMap<String, Mount>) {
        let mut v2 = Vec::new();
        let mut v1 = HashMap::new();
        let Ok(mountinfo) = read_bounded(&root.join("proc/self/mountinfo")) else {
            return (v2, v1);
        };
        for line in mountinfo.lines() {
            let fields: Vec<&str> = line.split(' ').collect();
            let Some(separator) = fields
                .iter()
                .skip(6)
                .position(|&field| field == "-")
                .map(|i| i + 6)
            else {
                continue;
            };
            let (Some(fs_type), Some(&mount_root), Some(&point)) =
                (fields.get(separator + 1), fields.get(3), fields.get(4))
            else {
                continue;
            };
            let Some(point) = join_under(root, &unescape_mount_path(point)) else {
                continue;
            };
            let mount = Mount {
                root: unescape_mount_path(mount_root),
                point,
            };
            match *fs_type {
                "cgroup2" => v2.push(mount),
                "cgroup" => {
                    let super_options = fields.get(separator + 3).copied().unwrap_or("");
                    for option in super_options.split(',') {
                        if !matches!(option, "" | "rw" | "ro") && !option.contains('=') {
                            v1.entry(option.to_owned()).or_insert_with(|| mount.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        (v2, v1)
    }

    pub(crate) fn mode(&self) -> CgroupMode {
        self.mode
    }

    /// `<root>/proc/<relative>`.
    pub(crate) fn proc(&self, relative: &str) -> PathBuf {
        self.root.join("proc").join(relative)
    }

    /// `<root>/sys/<relative>`.
    pub(crate) fn sys(&self, relative: &str) -> PathBuf {
        self.root.join("sys").join(relative)
    }

    /// A file of the process's cgroup v2 directory, if it exists.
    pub(crate) fn v2(&self, file: &str) -> Option<PathBuf> {
        self.v2
            .as_ref()
            .map(|dir| dir.join(file))
            .filter(|path| path.exists())
    }

    /// A file of the process's directory for a v1 controller, if it exists.
    pub(crate) fn v1(&self, controller: &str, file: &str) -> Option<PathBuf> {
        self.v1
            .get(controller)
            .map(|dir| dir.join(file))
            .filter(|path| path.exists())
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/platform/linux/paths.rs"]
mod tests;
