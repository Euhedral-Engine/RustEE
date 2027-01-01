use super::LatticeSource;
use std::sync::Arc;

/// An endpoint that attaches to a source.
pub trait LatticeTerminal: Send + Sync {
    /// Receives the upstream handle when the source attaches this terminal.
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>);
}
