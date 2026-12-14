use super::MetricsRegistry;

impl MetricsRegistry {
    pub(in crate::metrics) fn entry_count(&self) -> usize {
        self.sources.lock().map.len()
    }
}
