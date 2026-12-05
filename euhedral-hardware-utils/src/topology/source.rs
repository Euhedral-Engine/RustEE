//! Raw topology observations and their normalization into a [`Topology`] (upstream
//! `topology.internal`: `TopologyInput`, `LogicalCpu`, `CacheDomain`, `TopologyNormalizer`,
//! `TopologyBootstrap.fallback`).
//!
//! These are public so a caller can build a fixture topology, or describe a machine this crate does
//! not probe, and hand it to everything that takes a `&Topology`.

use super::{CoreInfo, CpuCacheLayout, CpuInfo, SocketInfo, Topology};
use crate::util::CpuSet;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::error::Error;
use std::fmt;

/// Largest accepted logical CPU id.
pub const MAX_LOGICAL_CPU_ID: usize = 1_048_575;
/// Largest accepted number of logical CPUs.
pub const MAX_ACTIVE_CPUS: usize = 65_536;
/// Bound on the sum over cores of (highest CPU id + 1), which bounds the memory of the per-core
/// masks.
pub const MAX_CORE_INDEX_SUM: u64 = 16_777_216;

pub const DEFAULT_L1_BYTES: u64 = 32 * 1024;
pub const DEFAULT_L2_BYTES: u64 = 256 * 1024;
pub const DEFAULT_L3_BYTES: u64 = 4 * 1024 * 1024;
const DEFAULT_LINE_BYTES: u32 = 64;

/// Performance class of a core.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CoreKind {
    Performance,
    Efficiency,
    /// The platform cannot tell; treated as a performance core.
    Unknown,
}

/// One logical CPU as a provider observed it.
///
/// The keys identify the package, die and core the CPU belongs to. Each provider has one canonical
/// key encoding (see [`normalize`]), so equal keys mean the same hardware and sorting the keys gives
/// a stable numbering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogicalCpu {
    pub id: usize,
    pub socket_key: String,
    pub die_key: String,
    pub core_key: String,
    pub kind: CoreKind,
}

/// One data or unified cache and the logical CPUs sharing it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheDomain {
    /// 1, 2 or 3; other levels are ignored.
    pub level: u8,
    pub size_bytes: u64,
    pub line_size_bytes: u32,
    pub sharers: CpuSet,
}

/// Everything a provider observed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TopologyInput {
    /// `linux`, `windows`, `macos` or `fallback`; selects the key encoding that is enforced.
    pub provider: String,
    pub cpus: Vec<LogicalCpu>,
    pub caches: Vec<CacheDomain>,
}

/// Why a [`TopologyInput`] was rejected (upstream `TopologyValidationException`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TopologyValidationError {
    pub provider: String,
    pub category: &'static str,
    pub value: String,
    pub reason: String,
}

impl fmt::Display for TopologyValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "topology provider={} category={} value={}: {}",
            self.provider, self.category, self.value, self.reason
        )
    }
}

impl Error for TopologyValidationError {}

fn failure(
    provider: &str,
    category: &'static str,
    value: impl Into<String>,
    reason: impl Into<String>,
) -> TopologyValidationError {
    TopologyValidationError {
        provider: provider.to_string(),
        category,
        value: value.into(),
        reason: reason.into(),
    }
}

/// The topology used when the platform cannot be probed: one package, one core per CPU, private L1
/// and L2, a shared L3, CPUs `0..processor_count` (at least one).
pub fn fallback(processor_count: usize) -> Topology {
    let cpus = (0..processor_count.max(1))
        .map(|cpu| LogicalCpu {
            id: cpu,
            socket_key: "fallback:package:0".to_string(),
            die_key: "fallback:die:0".to_string(),
            core_key: format!("fallback:core:{cpu:08x}"),
            kind: CoreKind::Unknown,
        })
        .collect();
    normalize(TopologyInput {
        provider: "fallback".to_string(),
        cpus,
        caches: Vec::new(),
    })
    .expect("the fallback topology is always valid")
}

/// Validates provider observations and numbers sockets and cores densely.
///
/// Sockets are numbered in key order, and cores in (socket, die key, core key) order, so the result
/// does not depend on the order the provider listed CPUs in. Logical CPU ids are kept as the OS
/// reports them and may be sparse. A cache level a CPU has no unique observation for falls back to
/// its core (L1, L2) or socket (L3) with a default size; a cache shared across sockets is dropped.
///
/// Key encodings, all lowercase ASCII:
/// - `linux`: `linux:package:` then ten decimal digits or `unknown`; `linux:die:` then ten digits;
///   `linux:core:` then ten digits or `cpu` and seven digits (a CPU without a core id).
/// - `windows`: `windows:package:` / `windows:core:` then `g<group>=<16 hex digits>` items joined
///   by `;`; the die is `windows:die:0`.
/// - `macos` and `fallback`: `<p>:package:0`, `<p>:die:0`, `<p>:core:` then 8 hex digits.
pub fn normalize(source: TopologyInput) -> Result<Topology, TopologyValidationError> {
    let provider = source.provider.as_str();
    validate_key(provider, provider, "provider")?;
    if source.cpus.is_empty() {
        return Err(failure(
            provider,
            "logical-cpus",
            "empty",
            "at least one CPU is required",
        ));
    }
    if source.cpus.len() > MAX_ACTIVE_CPUS {
        return Err(failure(
            provider,
            "active-count",
            source.cpus.len().to_string(),
            format!("active CPU count exceeds {MAX_ACTIVE_CPUS}"),
        ));
    }
    let mut ids = HashSet::with_capacity(source.cpus.len());
    for cpu in &source.cpus {
        if cpu.id > MAX_LOGICAL_CPU_ID {
            return Err(failure(
                provider,
                "logical-id",
                cpu.id.to_string(),
                format!("logical ID is outside [0,{MAX_LOGICAL_CPU_ID}]"),
            ));
        }
        if !ids.insert(cpu.id) {
            return Err(failure(
                provider,
                "logical-id",
                cpu.id.to_string(),
                "logical ID is duplicated",
            ));
        }
        validate_key(provider, &cpu.socket_key, "socket-key")?;
        validate_key(provider, &cpu.die_key, "die-key")?;
        validate_key(provider, &cpu.core_key, "core-key")?;
        if !valid_encoding(provider, cpu) {
            return Err(failure(
                provider,
                "source-key",
                cpu.id.to_string(),
                "keys do not match the provider's canonical encoding",
            ));
        }
    }
    let mut cpus = source.cpus;
    cpus.sort_by_key(|cpu| cpu.id);

    let mut socket_keys: Vec<&str> = cpus.iter().map(|cpu| cpu.socket_key.as_str()).collect();
    socket_keys.sort_unstable_by(|a, b| compare_keys(a, b));
    socket_keys.dedup();
    let sockets: HashMap<&str, usize> = socket_keys
        .iter()
        .enumerate()
        .map(|(i, key)| (*key, i))
        .collect();

    let mut core_keys: Vec<(usize, &str, &str)> = cpus
        .iter()
        .map(|cpu| {
            (
                sockets[cpu.socket_key.as_str()],
                cpu.die_key.as_str(),
                cpu.core_key.as_str(),
            )
        })
        .collect();
    core_keys.sort_unstable_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| compare_keys(a.1, b.1))
            .then_with(|| compare_keys(a.2, b.2))
    });
    core_keys.dedup();
    let cores: HashMap<(usize, &str, &str), usize> = core_keys
        .iter()
        .enumerate()
        .map(|(i, key)| (*key, i))
        .collect();
    let core_of = |cpu: &LogicalCpu| {
        let socket = sockets[cpu.socket_key.as_str()];
        (
            socket,
            cores[&(socket, cpu.die_key.as_str(), cpu.core_key.as_str())],
        )
    };

    let mut highest_cpu_by_core = vec![0usize; core_keys.len()];
    for cpu in &cpus {
        let (_, core) = core_of(cpu);
        highest_cpu_by_core[core] = highest_cpu_by_core[core].max(cpu.id);
    }
    let index_sum: u64 = highest_cpu_by_core
        .iter()
        .map(|&highest| highest as u64 + 1)
        .sum();
    if index_sum > MAX_CORE_INDEX_SUM {
        return Err(failure(
            provider,
            "core-index-sum",
            index_sum.to_string(),
            format!("core index sum exceeds {MAX_CORE_INDEX_SUM}"),
        ));
    }

    let mut core_cpus: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut socket_cpus: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut socket_cores: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut core_kinds: HashMap<usize, CoreKind> = HashMap::new();
    let mut cpu_info = BTreeMap::new();
    for cpu in &cpus {
        let (socket, core) = core_of(cpu);
        let previous = *core_kinds.entry(core).or_insert(cpu.kind);
        if previous != cpu.kind {
            return Err(failure(
                provider,
                "core-kind",
                cpu.core_key.clone(),
                "logical siblings disagree on core kind",
            ));
        }
        core_cpus.entry(core).or_default().push(cpu.id);
        socket_cpus.entry(socket).or_default().push(cpu.id);
        socket_cores.entry(socket).or_default().push(core);
        cpu_info.insert(
            cpu.id,
            CpuInfo {
                cpu: cpu.id,
                core,
                socket,
            },
        );
    }
    let core_cpus: BTreeMap<usize, CpuSet> = core_cpus
        .into_iter()
        .map(|(core, ids)| (core, ids.into_iter().collect()))
        .collect();
    let socket_cpus: BTreeMap<usize, CpuSet> = socket_cpus
        .into_iter()
        .map(|(socket, ids)| (socket, ids.into_iter().collect()))
        .collect();

    let mut core_info = Vec::with_capacity(core_cpus.len());
    let (mut p_cores, mut e_cores, mut p_cpus, mut e_cpus) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for (&core, members) in &core_cpus {
        let first = members.first().expect("every core has a CPU");
        let socket = cpu_info[&first].socket;
        let performance = core_kinds[&core] != CoreKind::Efficiency;
        if performance {
            p_cores.push(core);
            p_cpus.extend(members.iter());
        } else {
            e_cores.push(core);
            e_cpus.extend(members.iter());
        }
        core_info.push(CoreInfo {
            core,
            socket,
            p_core: performance,
            cpus: members.clone(),
        });
    }
    let socket_info: Vec<SocketInfo> = (0..socket_keys.len())
        .map(|socket| SocketInfo {
            socket,
            cpus: socket_cpus[&socket].clone(),
            cores: socket_cores[&socket].iter().copied().collect(),
        })
        .collect();

    let active: CpuSet = cpus.iter().map(|cpu| cpu.id).collect();
    let cpu_index: HashMap<usize, (usize, usize)> = cpus
        .iter()
        .enumerate()
        .map(|(index, cpu)| (cpu.id, (index, cpu_info[&cpu.id].socket)))
        .collect();
    let domains = canonical_domains(&source.caches, &active, &cpu_index, &socket_cpus);
    let mut matches = vec![[DomainMatch::None; 3]; cpus.len()];
    for (domain_index, domain) in domains.iter().enumerate() {
        let level_index = usize::from(domain.level - 1);
        for cpu in domain.mask.iter() {
            let Some(&(dense_index, _)) = cpu_index.get(&cpu) else {
                continue;
            };
            let slot = &mut matches[dense_index][level_index];
            *slot = match *slot {
                DomainMatch::None => DomainMatch::One(domain_index),
                DomainMatch::One(_) | DomainMatch::Ambiguous => DomainMatch::Ambiguous,
            };
        }
    }
    let mut cache_layout = BTreeMap::new();
    let mut max_line = DEFAULT_LINE_BYTES;
    for (dense_index, cpu) in cpus.iter().enumerate() {
        let identity = cpu_info[&cpu.id];
        let core_mask = &core_cpus[&identity.core];
        let socket_mask = &socket_cpus[&identity.socket];
        let [l1_match, l2_match, l3_match] = matches[dense_index];
        let l1 = select(&domains, l1_match, core_mask, DEFAULT_L1_BYTES);
        let l2 = select(&domains, l2_match, core_mask, DEFAULT_L2_BYTES);
        let l3 = select(&domains, l3_match, socket_mask, DEFAULT_L3_BYTES);
        let line = l1.line.max(l2.line).max(l3.line);
        max_line = max_line.max(line);
        cache_layout.insert(
            cpu.id,
            CpuCacheLayout {
                cpu: cpu.id,
                bytes_l1: l1.bytes,
                bytes_l2: l2.bytes,
                bytes_l3: l3.bytes,
                mask_l1: l1.mask,
                mask_l2: l2.mask,
                mask_l3: l3.mask,
                cache_line_bytes: line,
            },
        );
    }

    let core_set: CpuSet = (0..core_info.len()).collect();
    Ok(Topology {
        active_ids: cpus.iter().map(|cpu| cpu.id).collect(),
        cpu_span: cpus.last().expect("at least one CPU").id + 1,
        cpu_set: active,
        core_set,
        p_core_set: p_cores.into_iter().collect(),
        e_core_set: e_cores.into_iter().collect(),
        p_cpu_set: p_cpus.into_iter().collect(),
        e_cpu_set: e_cpus.into_iter().collect(),
        cache_layout,
        cpu_info,
        core_info,
        socket_info,
        cache_line_bytes: max_line,
    })
}

#[derive(PartialEq, Eq, Hash)]
struct Domain {
    level: u8,
    bytes: u64,
    line: u32,
    mask: CpuSet,
}

#[derive(Clone, Copy, Default)]
enum DomainMatch {
    #[default]
    None,
    One(usize),
    Ambiguous,
}

struct Selection {
    bytes: u64,
    line: u32,
    mask: CpuSet,
}

fn canonical_domains(
    input: &[CacheDomain],
    active: &CpuSet,
    cpu_index: &HashMap<usize, (usize, usize)>,
    socket_cpus: &BTreeMap<usize, CpuSet>,
) -> Vec<Domain> {
    let mut unique: HashSet<Domain> = HashSet::with_capacity(input.len());
    for value in input {
        if !(1..=3).contains(&value.level) || value.size_bytes == 0 {
            continue;
        }
        let mask = value.sharers.intersection(active);
        if mask.is_empty() {
            continue;
        }
        let line = if valid_line(value.line_size_bytes) {
            value.line_size_bytes
        } else {
            DEFAULT_LINE_BYTES
        };
        unique.insert(Domain {
            level: value.level,
            bytes: value.size_bytes,
            line,
            mask,
        });
    }
    unique
        .into_iter()
        .filter(|domain| {
            let Some(first) = domain.mask.first() else {
                return false;
            };
            cpu_index
                .get(&first)
                .is_some_and(|&(_, socket)| domain.mask.is_subset(&socket_cpus[&socket]))
        })
        .collect()
}

fn select(
    domains: &[Domain],
    matched: DomainMatch,
    fallback_mask: &CpuSet,
    fallback_bytes: u64,
) -> Selection {
    match matched {
        DomainMatch::One(index) => {
            let domain = &domains[index];
            Selection {
                bytes: domain.bytes,
                line: domain.line,
                mask: domain.mask.clone(),
            }
        }
        DomainMatch::None | DomainMatch::Ambiguous => Selection {
            bytes: fallback_bytes,
            line: DEFAULT_LINE_BYTES,
            mask: fallback_mask.clone(),
        },
    }
}

fn valid_line(line: u32) -> bool {
    (16..=1024).contains(&line) && line.is_power_of_two()
}

fn validate_key(
    provider: &str,
    key: &str,
    category: &'static str,
) -> Result<(), TopologyValidationError> {
    if key.trim().is_empty() || key != key.trim() {
        return Err(failure(
            provider,
            category,
            key,
            "key must be nonblank and trimmed",
        ));
    }
    if !key.bytes().all(|b| b.is_ascii() && !b.is_ascii_uppercase()) {
        return Err(failure(
            provider,
            category,
            key,
            "key must be lowercase ASCII",
        ));
    }
    Ok(())
}

fn valid_encoding(provider: &str, cpu: &LogicalCpu) -> bool {
    let digits = |s: &str, n: usize| s.len() == n && s.bytes().all(|b| b.is_ascii_digit());
    let hex = |s: &str, n: usize| {
        s.len() == n && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    };
    let groups = |s: &str| {
        s.split(';').all(|item| {
            item.strip_prefix('g')
                .and_then(|rest| rest.split_once('='))
                .is_some_and(|(group, mask)| {
                    !group.is_empty() && digits(group, group.len()) && hex(mask, 16)
                })
        })
    };
    match provider {
        "linux" => {
            cpu.socket_key
                .strip_prefix("linux:package:")
                .is_some_and(|rest| rest == "unknown" || digits(rest, 10))
                && cpu
                    .die_key
                    .strip_prefix("linux:die:")
                    .is_some_and(|rest| digits(rest, 10))
                && cpu
                    .core_key
                    .strip_prefix("linux:core:")
                    .is_some_and(|rest| {
                        digits(rest, 10) || rest.strip_prefix("cpu").is_some_and(|id| digits(id, 7))
                    })
        }
        "windows" => {
            cpu.socket_key
                .strip_prefix("windows:package:")
                .is_some_and(groups)
                && cpu.die_key == "windows:die:0"
                && cpu
                    .core_key
                    .strip_prefix("windows:core:")
                    .is_some_and(groups)
        }
        "macos" | "fallback" => {
            cpu.socket_key
                .strip_prefix(provider)
                .is_some_and(|rest| rest == ":package:0")
                && cpu
                    .die_key
                    .strip_prefix(provider)
                    .is_some_and(|rest| rest == ":die:0")
                && cpu
                    .core_key
                    .strip_prefix(provider)
                    .and_then(|rest| rest.strip_prefix(":core:"))
                    .is_some_and(|rest| hex(rest, 8))
        }
        _ => false,
    }
}

/// Unsigned byte-wise order; every canonical encoding is fixed-width where it is numeric, so this is
/// also numeric order.
fn compare_keys(left: &str, right: &str) -> Ordering {
    left.as_bytes().cmp(right.as_bytes())
}

#[cfg(test)]
#[path = "../../tests/unit/topology/source.rs"]
mod tests;
