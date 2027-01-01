//! Endpoints for demand, frame delivery and completion.

mod interceptor;
mod receiver;
mod source;
mod terminal;

pub use interceptor::LatticeInterceptor;
pub use receiver::LatticeReceiver;
pub use source::LatticeSource;
pub use terminal::LatticeTerminal;

#[cfg(test)]
use crate::frames::{Failure, FrameBox};
#[cfg(test)]
use std::sync::Arc;

#[cfg(test)]
#[path = "../../tests/unit/generics/lattice.rs"]
mod tests;
