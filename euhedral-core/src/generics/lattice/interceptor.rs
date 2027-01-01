use super::{LatticeReceiver, LatticeSource};
use crate::generics::generic_defaults as defaults;
use std::sync::Arc;

/// Receives frames from one source and acts as a source for the next receiver.
pub trait LatticeInterceptor: LatticeSource + LatticeReceiver {
    /// Connects a preceding interceptor. The default ignores the connection.
    fn add_upstream_interceptor(&self, upstream: Arc<dyn LatticeInterceptor>) {
        defaults::ignore(upstream);
    }

    /// Connects a following interceptor. The default ignores the connection.
    fn add_downstream_interceptor(self: Arc<Self>, downstream: Arc<dyn LatticeInterceptor>) {
        defaults::ignore(downstream);
    }
}
