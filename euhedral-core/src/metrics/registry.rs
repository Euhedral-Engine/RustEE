use super::{FlowStats, HistogramSnapshot};
use euhedral_data_structures::sync::LifecycleMutex;
use std::collections::HashMap;
use std::fmt;
use std::sync::{Arc, Weak};

/// Minimum map length before `register` compacts dropped weak sources.
const MIN_COMPACT_SOURCES: usize = 64;

/// Registered weak sources keyed by thin data pointer address, with registration order preserved
/// for deterministic snapshots.
struct Sources {
    map: HashMap<usize, (u64, Weak<dyn MeterSource>)>,
    next_sequence: u64,
    next_compact_len: usize,
}

impl Default for Sources {
    fn default() -> Self {
        Self {
            map: HashMap::new(),
            next_sequence: 0,
            next_compact_len: MIN_COMPACT_SOURCES,
        }
    }
}

impl Sources {
    fn compact(&mut self) {
        self.map.retain(|_, (_, source)| source.strong_count() > 0);
        self.next_compact_len = self.map.len().saturating_mul(2).max(MIN_COMPACT_SOURCES);
    }
}

/// Something whose meters a [`MetricsRegistry`] reads: a fragment, a cache, or a custom source.
pub trait MeterSource: Send + Sync {
    /// Appends the source's current meters to `out`.
    fn collect(&self, out: &mut Vec<Meter>);
}

/// Where fragments and caches register their meters, and where readers take a
/// [`MetricsSnapshot`] of them (Micrometer's `MeterRegistry` with `MetricsAggregator`'s lookups,
/// upstream).
///
/// Give one to [`FragmentConfig::with_metrics`](crate::config::FragmentConfig::with_metrics) (or
/// [`LatticeConfig::with_metrics`](crate::config::LatticeConfig::with_metrics)) and keep a
/// handle: each fragment and cache built from the config registers itself, and leaves when it is
/// closed or dropped. With no registry configured nothing registers and nothing is recorded.
///
/// The registry holds its sources weakly and is locked only to register, leave and list them; a
/// snapshot then reads each source's atomics without stopping its worker.
///
/// Two registries are equal only if they are the same registry.
#[derive(Default)]
pub struct MetricsRegistry {
    sources: LifecycleMutex<Sources>,
}

impl MetricsRegistry {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    /// Registers `source` weakly by its data pointer address so [`snapshot`](Self::snapshot)
    /// collects its meters while it remains alive.
    pub fn register(&self, source: Weak<dyn MeterSource>) {
        let key = source.as_ptr().cast::<()>() as usize;
        let mut sources = self.sources.lock();
        if sources.map.len() >= sources.next_compact_len {
            sources.compact();
        }
        let sequence = sources.next_sequence;
        sources.next_sequence = sequence.wrapping_add(1);
        sources.map.insert(key, (sequence, source));
    }

    /// Removes the source registered under `address` (`Weak::as_ptr().cast::<()>()`, or
    /// `Arc::as_ptr().cast::<()>()`).
    ///
    /// `address` is only used as a map key and is never dereferenced.
    pub fn remove(&self, address: *const ()) {
        self.sources.lock().map.remove(&(address as usize));
    }

    /// The live sources registered.
    pub fn len(&self) -> usize {
        self.sources
            .lock()
            .map
            .values()
            .filter(|(_, source)| source.strong_count() > 0)
            .count()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Every registered fragment's and cache's meters, now.
    pub fn snapshot(&self) -> MetricsSnapshot {
        let mut live: Vec<(u64, Arc<dyn MeterSource>)> = {
            let mut sources = self.sources.lock();
            sources.compact();
            sources
                .map
                .values()
                .filter_map(|(sequence, source)| source.upgrade().map(|live| (*sequence, live)))
                .collect()
        };
        live.sort_unstable_by_key(|(sequence, _)| *sequence);
        let mut meters = Vec::with_capacity(live.len() * 4);
        for (_, source) in &live {
            source.collect(&mut meters);
        }
        MetricsSnapshot { meters }
    }

    #[cfg(test)]
    pub(super) fn entry_count(&self) -> usize {
        self.sources.lock().map.len()
    }
}

impl PartialEq for MetricsRegistry {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

impl fmt::Debug for MetricsRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MetricsRegistry")
            .field("sources", &self.len())
            .finish()
    }
}

/// What a meter reads.
#[derive(Clone, Debug, PartialEq)]
pub enum MeterValue {
    /// A value now, such as the frames a cache holds.
    Gauge(f64),
    /// A count since the meter was made.
    Counter(u64),
    /// A cumulative distribution summary.
    Summary(HistogramSnapshot),
    /// A flow's current statistics; `None` until it has been measured.
    Flow(Option<FlowStats>),
}

/// One meter of one worker: its full name (the prefix and a suffix, such as
/// `euhedral.execution.serviceTime`), its tags and what it reads.
#[derive(Clone, Debug, PartialEq)]
pub struct Meter {
    pub name: Arc<str>,
    /// The `core` tag: the physical core of the worker's clone.
    pub core: usize,
    /// The `cpu` tag: the CPU of the worker, which tells a core's two SMT workers apart.
    pub cpu: usize,
    pub value: MeterValue,
}

impl Meter {
    /// The value of tag `key` ([`CORE_TAG`](super::CORE_TAG) or [`CPU_TAG`](super::CPU_TAG)).
    pub fn tag(&self, key: &str) -> Option<usize> {
        match key {
            super::CORE_TAG => Some(self.core),
            super::CPU_TAG => Some(self.cpu),
            _ => None,
        }
    }

    pub fn gauge(&self) -> Option<f64> {
        match self.value {
            MeterValue::Gauge(value) => Some(value),
            _ => None,
        }
    }

    pub fn counter(&self) -> Option<u64> {
        match self.value {
            MeterValue::Counter(value) => Some(value),
            _ => None,
        }
    }

    /// The flow's statistics, if this is a flow meter and it has been measured.
    pub fn flow(&self) -> Option<&FlowStats> {
        match &self.value {
            MeterValue::Flow(stats) => stats.as_ref(),
            _ => None,
        }
    }

    pub fn summary(&self) -> Option<&HistogramSnapshot> {
        match &self.value {
            MeterValue::Summary(summary) => Some(summary),
            _ => None,
        }
    }
}

/// The meters of a [`MetricsRegistry`] at one moment, with the lookups of upstream's
/// `MetricsAggregator`.
///
/// Each meter was read on its own while workers kept running, so meters of different workers, or
/// a gauge and a summary of one worker, may be a few records apart.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct MetricsSnapshot {
    meters: Vec<Meter>,
}

impl MetricsSnapshot {
    pub fn meters(&self) -> &[Meter] {
        &self.meters
    }

    /// The meters named exactly `name`: build it with [`metric_name`](super::metric_name).
    pub fn named<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a Meter> + 'a {
        self.meters.iter().filter(move |meter| &*meter.name == name)
    }

    /// The meter named `name` of the worker on `cpu`.
    pub fn get(&self, name: &str, cpu: usize) -> Option<&Meter> {
        self.meters
            .iter()
            .find(|meter| &*meter.name == name && meter.cpu == cpu)
    }

    /// The meters whose name ends with `suffix`, whatever their prefix.
    pub fn ending_with<'a>(&'a self, suffix: &'a str) -> impl Iterator<Item = &'a Meter> + 'a {
        self.meters
            .iter()
            .filter(move |meter| meter.name.ends_with(suffix))
    }

    /// Every fragment's service-time summary: how long each frame's `execute` took.
    pub fn service_time_summaries(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::SERVICE_TIME_SUFFIX)
    }

    /// Every fragment's throughput summary.
    pub fn throughput_summaries(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::THROUGHPUT_SUMMARY_SUFFIX)
    }

    /// Every fragment's in-progress gauge.
    pub fn in_progress_gauges(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::IN_PROGRESS_SUFFIX)
    }

    /// Every fragment's count of frames run.
    pub fn frames_counters(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::FRAMES_SUFFIX)
    }

    /// Every fragment's service-time flow.
    pub fn service_time_flows(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::SERVICE_TIME_FLOW_SUFFIX)
    }

    /// Every fragment's throughput flow.
    pub fn throughput_flows(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::THROUGHPUT_FLOW_SUFFIX)
    }

    /// Every cache's backlog gauge.
    pub fn cache_backlog_gauges(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::CACHE_BACKLOG_SUFFIX)
    }

    /// Every cache's cap-factor summary.
    pub fn cap_factor_summaries(&self) -> impl Iterator<Item = &Meter> {
        self.ending_with(super::CAP_FACTOR_SUFFIX)
    }
}
