//! Owns a caller-driven server until its driver retires or attaches to a lattice.

mod driver;

use std::sync::atomic::Ordering;
use std::sync::{Arc, Weak};
use std::{fmt, io, net::TcpStream, num::NonZeroU64};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterReason, give_up};

use super::{HttpServerHandle, StopBarrier};
use driver::{ATTACHED, REGISTERING, wait_for_shutdown_progress};
pub(super) use driver::{AttachedDriver, ServerDriver};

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
        self,
        lattice: &Arc<ControlPlaneLattice>,
    ) -> Result<HttpServerHandle, (io::Error, Self)> {
        self.register(lattice, AttachedDriver::fixed)
    }

    /// Attaches this driver with support for [live detach](HttpServerHandle::detach_live).
    ///
    /// Preserves open connections and pending operations. Every dispatched frame travels
    /// in a pooled envelope with its original routing and cancellation header. Custom
    /// lattice executors see the envelope, which runs the payload using the default
    /// executor. With worker service timing enabled, normal execution records both
    /// the payload and the envelope. The latter includes payload finalization.
    /// Use [attach](Self::attach) for direct dispatch of the original frames. On
    /// refusal, the returned manual server retains the driver.
    pub fn attach_live(
        self,
        lattice: &Arc<ControlPlaneLattice>,
    ) -> Result<HttpServerHandle, (io::Error, Self)> {
        self.register(lattice, AttachedDriver::live)
    }

    fn register(
        mut self,
        lattice: &Arc<ControlPlaneLattice>,
        attach: fn(Arc<ServerDriver>, Arc<StopBarrier>) -> AttachedDriver,
    ) -> Result<HttpServerHandle, (io::Error, Self)> {
        let Some(driver) = &self.driver else {
            return Err((
                io::Error::new(io::ErrorKind::NotConnected, "the HTTP server has detached"),
                self,
            ));
        };
        let barrier = self.handle.inner.barrier.clone();
        let source = Arc::new(attach(Arc::clone(driver), barrier.clone()));
        if source.supports_live_detach() {
            let Some(mut slot) = barrier.live.try_enter() else {
                return Err((io::Error::from(io::ErrorKind::WouldBlock), self));
            };
            *slot = Arc::downgrade(&source);
        }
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

impl HttpServerHandle {
    /// Pauses dispatch from the current [live attachment](ManualHttpServer::attach_live).
    ///
    /// Thread safe. One handle wins across all clones. A manual server without a live
    /// attachment, shared I/O, a pending live detach or shutdown refuses this operation.
    /// Keep the lattice running until [try_take](HttpServerLiveDetach::try_take) succeeds
    /// or [is_failed](HttpServerLiveDetach::is_failed) reports failure.
    ///
    /// Settle application exchanges first. The handoff waits for the old driver's
    /// dispatched frames in both directions through finalization. It cannot track
    /// application-owned work such as detached responders or independent subgraphs.
    /// Unread data, pending reads and writes, and queued frames stay with the server.
    /// Timeouts keep using its clock. A stop or socket detach can interrupt a
    /// pending live detach. The lattice then drives the shutdown.
    pub fn detach_live(&self) -> io::Result<HttpServerLiveDetach> {
        let barrier = &self.inner.barrier;
        if !barrier.is_dedicated() {
            return Err(io::Error::from(io::ErrorKind::Unsupported));
        }
        let source = barrier
            .live
            .try_enter()
            .ok_or(io::ErrorKind::WouldBlock)?
            .upgrade()
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotConnected, "no live HTTP attachment")
            })?;
        if !source.pause() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "HTTP attachment is closing or paused",
            ));
        }
        Ok(HttpServerLiveDetach {
            pending: Some((Arc::downgrade(&source), self.clone())),
        })
    }
}

/// Single-use handoff from a lattice to the caller. Dropping it before taking the
/// driver resumes the same attachment unless the lattice has closed it.
pub struct HttpServerLiveDetach {
    pending: Option<(Weak<AttachedDriver>, HttpServerHandle)>,
}

impl fmt::Debug for HttpServerLiveDetach {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServerLiveDetach")
            .finish_non_exhaustive()
    }
}

impl HttpServerLiveDetach {
    /// Returns true if the attachment went away, shutdown started or a dispatch was lost.
    pub fn is_failed(&self) -> bool {
        self.pending
            .as_ref()
            .is_some_and(|(source, _)| source.upgrade().is_none_or(|source| source.interrupted()))
    }

    /// Takes the same running server once the attachment is idle. Returns None
    /// while work is outstanding, on failure, or after the server has been taken.
    /// Drive or reattach the returned server to resume processing, including any
    /// shutdown requested after the transfer.
    pub fn try_take(&mut self) -> Option<ManualHttpServer> {
        let driver = self.pending.as_ref()?.0.upgrade()?.reclaim()?;
        let (_, handle) = self.pending.take()?;
        Some(ManualHttpServer {
            handle,
            driver: Some(driver),
        })
    }
}

impl Drop for HttpServerLiveDetach {
    fn drop(&mut self) {
        if let Some((source, _)) = &self.pending
            && let Some(source) = source.upgrade()
        {
            source.resume();
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/server/manual.rs"]
mod tests;
