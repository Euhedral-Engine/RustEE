//! Owns a caller-driven server until its driver retires or attaches to a lattice.

mod driver;

use std::sync::atomic::{AtomicU8, Ordering};
use std::{fmt, io, net::TcpStream, num::NonZeroU64, sync::Arc};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::generics::{AbstractExecutor, DownstreamSlot};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterReason, give_up};

use super::HttpServerHandle;
pub(super) use driver::ServerDriver;
use driver::{ATTACHED, AttachedDriver, REGISTERING, wait_for_shutdown_progress};

/// Owns the caller-thread driver of a running HTTP server.
///
/// Dropping an active driver can block until its pending kernel operations have been canceled and
/// reaped. Use the server handle and keep driving for a graceful stop or socket detach.
pub struct ManualHttpServer {
    pub(super) handle: HttpServerHandle,
    pub(super) driver: Option<Arc<ServerDriver>>,
}

impl fmt::Debug for ManualHttpServer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ManualHttpServer")
            .field("handle", &self.handle)
            .finish_non_exhaustive()
    }
}

impl Drop for ManualHttpServer {
    fn drop(&mut self) {
        let Some(driver) = self.driver.take() else {
            return;
        };
        let handle = &self.handle.inner;
        let barrier = &handle.barrier;
        barrier.abandon();
        barrier.begin_stop();
        handle.control.stop_manual();
        barrier.release_start_sentinel();
        driver.cancel_and_reap();

        let executor = DefaultExecutor::new();
        while !driver.can_retire(barrier) {
            let driven = driver.visit(u64::MAX, &mut |frame| {
                if handle.control.is_request_frame(&frame) {
                    give_up(
                        frame,
                        driver.io.options().dead_letters.as_ref(),
                        DeadLetterReason::SourceDropped,
                    );
                } else {
                    executor.run(frame);
                }
            });
            if driven == 0 && !driver.can_retire(barrier) {
                wait_for_shutdown_progress();
            }
        }
        driver.retire(barrier);
    }
}

impl ManualHttpServer {
    /// Returns the thread-safe server handle.
    pub fn handle(&self) -> &HttpServerHandle {
        &self.handle
    }

    /// Visits the server sources and runs at most `budget` frames on the calling thread.
    ///
    /// An empty visit can occur while operations or deadlines are pending. The caller
    /// schedules the next visit.
    pub fn drive(&mut self, budget: NonZeroU64) -> u64 {
        let Some(driver) = &self.driver else {
            return 0;
        };
        let barrier = &self.handle.inner.barrier;
        let executor = DefaultExecutor::new();
        let count = driver.visit(budget.get(), &mut |frame| executor.run(frame));
        if driver.can_retire(barrier) {
            driver.retire(barrier);
            self.driver = None;
        }
        count
    }

    /// Adopts an already-connected TCP stream using this server's TCP configuration.
    ///
    /// Returns the socket to the caller if admission is refused.
    pub fn adopt_tcp(&mut self, stream: TcpStream) -> Result<(), (io::Error, TcpStream)> {
        self.handle.inner.control.adopt_tcp(stream)
    }

    /// Gives this server's drive to `lattice`, preserving its sockets and pending work.
    ///
    /// On refusal, returns the driver for continued manual use.
    pub fn attach(
        mut self,
        lattice: &Arc<ControlPlaneLattice>,
    ) -> Result<HttpServerHandle, (io::Error, Self)> {
        let Some(driver) = &self.driver else {
            return Err((
                io::Error::new(io::ErrorKind::NotConnected, "the HTTP server has detached"),
                self,
            ));
        };
        let source = Arc::new(AttachedDriver {
            driver: Arc::clone(driver),
            barrier: self.handle.inner.barrier.clone(),
            downstream: DownstreamSlot::new(),
            state: AtomicU8::new(REGISTERING),
        });
        if let Err(error) = lattice.add_upstream(source.clone()) {
            return Err((io::Error::other(error), self));
        }
        if source
            .state
            .compare_exchange(REGISTERING, ATTACHED, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err((
                io::Error::other("the lattice closed during attachment"),
                self,
            ));
        }
        self.driver = None;
        Ok(self.handle.clone())
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/server/manual.rs"]
mod tests;
