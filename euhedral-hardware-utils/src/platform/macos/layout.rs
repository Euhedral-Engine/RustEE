//! macOS topology from sysctl (upstream `MacosSystemLayout`).
//!
//! On a machine with two performance levels, `hw.perflevel1` (efficiency) CPUs come first and
//! `hw.perflevel0` (performance) CPUs follow, each its own core. Otherwise the CPUs are homogeneous
//! and `hw.logicalcpu / hw.physicalcpu` consecutive CPUs share a core.

use super::Sysctl;
use crate::topology::Topology;
use crate::topology::source::{self, CacheDomain, CoreKind, LogicalCpu, TopologyInput};
use crate::util::CpuSet;

const DEFAULT_LINE_BYTES: u64 = 64;

/// The topology `sysctl` describes, or the fallback when it is invalid.
pub(crate) fn discover(sysctl: &dyn Sysctl, processors: usize) -> Topology {
    source::normalize(collect(sysctl, processors)).unwrap_or_else(|error| {
        log::error!("failed to read the macOS topology ({error}); using the fallback topology");
        source::fallback(processors)
    })
}

/// One performance level: its CPUs are `first..first + count`.
struct Level {
    /// The `hw.perflevelN` index.
    index: u32,
    first: usize,
    count: usize,
    kind: CoreKind,
}

fn positive(sysctl: &dyn Sysctl, name: &str) -> Option<u64> {
    sysctl.integer(name).filter(|&value| value > 0)
}

fn count(sysctl: &dyn Sysctl, name: &str) -> Option<usize> {
    positive(sysctl, name).and_then(|value| usize::try_from(value).ok())
}

/// The efficiency and performance levels, when they exist and account for every CPU.
fn levels(sysctl: &dyn Sysctl, logical: usize) -> Option<[Level; 2]> {
    if positive(sysctl, "hw.nperflevels")? < 2 {
        return None;
    }
    let performance = count(sysctl, "hw.perflevel0.logicalcpu")?;
    let efficiency = count(sysctl, "hw.perflevel1.logicalcpu")?;
    (performance.checked_add(efficiency)? == logical).then_some([
        Level {
            index: 1,
            first: 0,
            count: efficiency,
            kind: CoreKind::Efficiency,
        },
        Level {
            index: 0,
            first: efficiency,
            count: performance,
            kind: CoreKind::Performance,
        },
    ])
}

/// `first..first + count` split into consecutive groups of `per_group`.
fn groups(first: usize, count: usize, per_group: usize) -> impl Iterator<Item = CpuSet> {
    let per_group = per_group.clamp(1, count.max(1));
    (first..first + count)
        .step_by(per_group)
        .map(move |start| CpuSet::range(start, (start + per_group).min(first + count)))
}

fn cpu(id: usize, core: usize, kind: CoreKind) -> LogicalCpu {
    LogicalCpu {
        id,
        socket_key: "macos:package:0".to_owned(),
        die_key: "macos:die:0".to_owned(),
        core_key: format!("macos:core:{core:08x}"),
        kind,
    }
}

pub(crate) fn collect(sysctl: &dyn Sysctl, processors: usize) -> TopologyInput {
    let logical = count(sysctl, "hw.logicalcpu").unwrap_or(processors.max(1));
    let physical = count(sysctl, "hw.physicalcpu").unwrap_or(logical);
    let line = u32::try_from(positive(sysctl, "hw.cachelinesize").unwrap_or(DEFAULT_LINE_BYTES))
        .unwrap_or(u32::MAX);
    let cache = |level: u8, size: Option<u64>, sharers: CpuSet| {
        size.map(|size_bytes| CacheDomain {
            level,
            size_bytes,
            line_size_bytes: line,
            sharers,
        })
    };
    let mut cpus = Vec::with_capacity(logical);
    let mut caches = Vec::new();

    if let Some(levels) = levels(sysctl, logical) {
        for level in &levels {
            let key = |name: &str| format!("hw.perflevel{}.{name}", level.index);
            cpus.extend((level.first..level.first + level.count).map(|id| cpu(id, id, level.kind)));
            let l1 = positive(sysctl, &key("l1dcachesize"))
                .or_else(|| positive(sysctl, "hw.l1dcachesize"));
            caches
                .extend(groups(level.first, level.count, 1).filter_map(|core| cache(1, l1, core)));
            let l2 = positive(sysctl, &key("l2cachesize"))
                .or_else(|| positive(sysctl, "hw.l2cachesize"));
            let per_l2 = count(sysctl, &key("cpusperl2")).unwrap_or(level.count);
            caches.extend(
                groups(level.first, level.count, per_l2)
                    .filter_map(|cluster| cache(2, l2, cluster)),
            );
        }
    } else {
        let threads_per_core = if logical > physical {
            logical / physical
        } else {
            1
        };
        cpus.extend((0..logical).map(|id| cpu(id, id / threads_per_core, CoreKind::Unknown)));
        let l1 = positive(sysctl, "hw.perflevel0.l1dcachesize")
            .or_else(|| positive(sysctl, "hw.l1dcachesize"));
        caches.extend(groups(0, logical, threads_per_core).filter_map(|core| cache(1, l1, core)));
        let l2 = positive(sysctl, "hw.perflevel0.l2cachesize")
            .or_else(|| positive(sysctl, "hw.l2cachesize"));
        let per_l2 = count(sysctl, "hw.perflevel0.cpusperl2").unwrap_or(logical);
        caches.extend(groups(0, logical, per_l2).filter_map(|cluster| cache(2, l2, cluster)));
    }

    let l3 = positive(sysctl, "hw.l3cachesize");
    caches.extend(cache(3, l3, CpuSet::range(0, logical)));
    TopologyInput {
        provider: "macos".to_owned(),
        cpus,
        caches,
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/platform/macos/layout.rs"]
mod tests;
