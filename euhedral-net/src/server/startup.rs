//! Binds transports and attaches them before starting intake.

#[cfg(feature = "http3")]
use super::StopPolicy;

use super::conn::TcpConnSource;
#[cfg(feature = "http3")]
use super::{BoundUdp, quic::QuicEndpointSource};
use super::{
    HttpServerConfig, HttpServerConfigError, HttpServerCounters, HttpServerHandle,
    HttpServerSockets, ManualHttpServer, StopBarrier,
};
use super::{
    control::ServerControlImpl, handle::HandleInner, listener::TcpListenerSource,
    manual::ServerDriver,
};
use crate::frame::HttpService;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::generics::LatticeSource;
use euhedral_graph::clock::Clock;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, OnceLock, Weak};
use std::{
    io,
    net::{TcpListener, TcpStream},
};

/// Entry point for starting a multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 lattice server.
#[derive(Debug)]
pub struct EuhedralHttpServer;

impl EuhedralHttpServer {
    /// Validates `config`, binds configured TCP/UDP listeners, attaches all server
    /// `LatticeSource`s to `lattice`, and returns an [`HttpServerHandle`].
    ///
    /// `io` must already be attached to `lattice` by the caller. Timeouts (accept back-off, drain
    /// limits, QUIC timers) read `clock`: pass [`Clock::wall`] unless a test steps time.
    pub fn serve<H: HttpService>(
        config: HttpServerConfig,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        Self::serve_inner(
            config,
            &mut None,
            &mut None,
            #[cfg(feature = "http3")]
            &mut None,
            Some(lattice),
            None,
            io,
            clock,
            service,
        )
    }

    /// Validates `config`, adopts a caller-supplied pre-bound TCP `listener` (along with any
    /// configured `udp_bind`), attaches all server `LatticeSource`s to `lattice`, and returns an
    /// [`HttpServerHandle`].
    ///
    /// Refuses with `ErrorKind::InvalidInput` ([`HttpServerConfigError::ConflictingTcpBind`]) if
    /// `config.tcp_bind` is `Some(_)`. On Windows, `listener` must be an overlapped socket (which
    /// `std::net::TcpListener::bind` produces by default).
    pub fn serve_with_listener<H: HttpService>(
        config: HttpServerConfig,
        listener: TcpListener,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        Self::serve_inner(
            config,
            &mut Some(listener),
            &mut None,
            #[cfg(feature = "http3")]
            &mut None,
            Some(lattice),
            None,
            io,
            clock,
            service,
        )
    }

    /// Binds a server that the caller drives on its own thread.
    pub fn serve_manual<H: HttpService>(
        config: HttpServerConfig,
        options: AsyncIoOptions,
        clock: Clock,
        service: H,
    ) -> io::Result<ManualHttpServer> {
        Self::start_manual(config, &mut None, options, clock, service)
    }

    /// Starts a caller-driven server with a prebound TCP listener.
    pub fn serve_manual_with_listener<H: HttpService>(
        config: HttpServerConfig,
        listener: TcpListener,
        options: AsyncIoOptions,
        clock: Clock,
        service: H,
    ) -> Result<ManualHttpServer, (io::Error, TcpListener)> {
        let mut listener = Some(listener);
        Self::start_manual(config, &mut listener, options, clock, service)
            .map_err(|error| (error, listener.expect("refusal preserves the TCP listener")))
    }

    fn start_manual<H: HttpService>(
        config: HttpServerConfig,
        listener: &mut Option<TcpListener>,
        options: AsyncIoOptions,
        clock: Clock,
        service: H,
    ) -> io::Result<ManualHttpServer> {
        let driver = ServerDriver::new(AsyncIo::unattached(options)?);
        let handle = Self::serve_inner(
            config,
            listener,
            &mut None,
            #[cfg(feature = "http3")]
            &mut None,
            None,
            Some(&driver),
            driver.io(),
            clock,
            service,
        )?;
        Ok(ManualHttpServer {
            handle,
            driver: Some(driver),
        })
    }

    /// Starts a caller-driven server on sockets returned by a completed detach.
    ///
    /// Leave the matching bind addresses unset in `config` to reuse the sockets.
    /// Admits any client retained during detach before accepting new connections.
    /// On refusal, the returned sockets still include that client.
    pub fn serve_manual_with_sockets<H: HttpService>(
        config: HttpServerConfig,
        mut sockets: HttpServerSockets,
        clock: Clock,
        service: H,
    ) -> Result<ManualHttpServer, (io::Error, HttpServerSockets)> {
        let driver = match &sockets.driver {
            Some(driver) => Arc::clone(driver),
            None => match AsyncIo::unattached(AsyncIoOptions::default()) {
                Ok(io) => ServerDriver::new(io),
                Err(error) => return Err((error, sockets)),
            },
        };
        match Self::serve_inner(
            config,
            &mut sockets.tcp,
            &mut sockets.accepted_tcp,
            #[cfg(feature = "http3")]
            &mut sockets.udp,
            None,
            Some(&driver),
            driver.io(),
            clock,
            service,
        ) {
            Ok(handle) => Ok(ManualHttpServer {
                handle,
                driver: Some(driver),
            }),
            Err(error) => Err((error, sockets)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn serve_inner<H: HttpService>(
        config: HttpServerConfig,
        prebound_listener: &mut Option<TcpListener>,
        accepted_tcp: &mut Option<TcpStream>,
        #[cfg(feature = "http3")] prebound_udp: &mut Option<BoundUdp>,
        lattice: Option<&Arc<ControlPlaneLattice>>,
        driver: Option<&Arc<ServerDriver>>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        let has_prebound = prebound_listener.is_some();
        #[cfg(feature = "http3")]
        let has_prebound_udp = prebound_udp.is_some();
        #[cfg(not(feature = "http3"))]
        let has_prebound_udp = false;
        if has_prebound_udp && config.udp_bind.is_some() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "udp_bind conflicts with the prebound UDP socket",
            ));
        }
        config
            .validate_with_sockets(has_prebound, has_prebound_udp)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        if clock.now().checked_add(config.accept_backoff).is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                HttpServerConfigError::AcceptBackoffOutOfRange,
            ));
        }

        let counters = Arc::new(HttpServerCounters::new());
        let shared_config = Arc::new(config);

        let has_tcp = has_prebound || shared_config.tcp_bind.is_some();
        #[cfg(feature = "http3")]
        let has_udp = shared_config.udp_bind.is_some() || has_prebound_udp;
        #[cfg(not(feature = "http3"))]
        let has_udp = false;

        let initial_components = usize::from(has_tcp) + usize::from(has_udp);
        let barrier = if driver.is_some() {
            StopBarrier::with_driver(initial_components, true)
        } else {
            StopBarrier::new(initial_components)
        };
        let final_conns: Arc<OnceLock<Vec<Weak<TcpConnSource<H>>>>> = Arc::new(OnceLock::new());
        let escalated_flag = Arc::new(AtomicBool::new(false));

        // 1. Prepare ALL sockets (TCP + UDP) BEFORE attaching any source to the lattice or
        //    starting AsyncIo operations, so a bind failure leaks zero resources.
        #[cfg(feature = "http3")]
        let mut bound_udp = match shared_config.udp_bind {
            Some(addr) => Some(QuicEndpointSource::<H>::bind_socket(io, addr)?),
            None => None,
        };
        #[cfg(feature = "http3")]
        let udp = if has_prebound_udp {
            &mut *prebound_udp
        } else {
            &mut bound_udp
        };
        #[cfg(feature = "http3")]
        let (quic, udp_addr) = if udp.is_some() {
            let (src, local_addr) = QuicEndpointSource::from_socket(
                udp,
                Arc::clone(&shared_config),
                service.clone(),
                io,
                clock.clone(),
                Arc::clone(&counters),
                Arc::clone(&barrier),
            )?;
            (Some(src), Some(local_addr))
        } else {
            (None, None)
        };

        #[cfg(not(feature = "http3"))]
        let udp_addr = None;

        let listener = if has_prebound {
            TcpListenerSource::from_listener(
                prebound_listener,
                accepted_tcp,
                Arc::clone(&shared_config),
                service.clone(),
                lattice.map_or_else(Weak::new, Arc::downgrade),
                driver.map_or_else(Weak::new, Arc::downgrade),
                Arc::downgrade(io),
                clock.clone(),
                Arc::clone(&counters),
                Arc::clone(&barrier),
                Arc::clone(&final_conns),
                Arc::clone(&escalated_flag),
            )
            .map(Some)
        } else if let Some(bind_addr) = shared_config.tcp_bind {
            TcpListenerSource::bind_and_start(
                bind_addr,
                Arc::clone(&shared_config),
                service.clone(),
                lattice.map_or_else(Weak::new, Arc::downgrade),
                driver.map_or_else(Weak::new, Arc::downgrade),
                Arc::downgrade(io),
                clock.clone(),
                Arc::clone(&counters),
                Arc::clone(&barrier),
                Arc::clone(&final_conns),
                Arc::clone(&escalated_flag),
            )
            .map(Some)
        } else {
            Ok(None)
        };

        let (listener, tcp_addr) = match listener {
            Ok(Some((source, addr))) => (Some(source), Some(addr)),
            Ok(None) => (None, None),
            Err(error) => {
                #[cfg(feature = "http3")]
                if has_prebound_udp && let Some(quic) = &quic {
                    *prebound_udp = quic.take_unstarted_socket();
                }
                return Err(error);
            }
        };

        // 2. Attach sources to the lattice; on any error, cleanly stop/detach already-attached
        //    sources before returning `Err`.
        if let Some(driver) = driver {
            driver.add(barrier.clone());
            if let Some(src) = &listener {
                driver.add(src.clone());
            }
            #[cfg(feature = "http3")]
            if let Some(src) = &quic {
                driver.add(src.clone());
            }
        } else if let Some(lattice) = lattice {
            lattice
                .add_upstream(barrier.clone())
                .map_err(|err| io::Error::other(format!("attach server stop barrier: {err}")))?;

            let mut listener_attached = false;
            if let Some(src) = &listener {
                if let Err(err) = lattice.add_upstream(src.clone()) {
                    barrier.complete();
                    return Err(io::Error::other(format!("attach TCP listener: {err}")));
                }
                listener_attached = true;
            }

            #[cfg(feature = "http3")]
            if let Some(src) = &quic
                && let Err(err) = lattice.add_upstream(src.clone())
            {
                if listener_attached && let Some(l) = &listener {
                    l.stop_with(StopPolicy::immediate());
                }
                barrier.complete();
                return Err(io::Error::other(format!("attach QUIC endpoint: {err}")));
            }
            #[cfg(not(feature = "http3"))]
            let _ = listener_attached;
        }

        // 3. All binds and attachments succeeded: start accept/recv loops now.
        if let Some(src) = &listener {
            src.kick_start();
        }
        #[cfg(feature = "http3")]
        if let Some(src) = &quic {
            src.kick_start();
        }

        let default_stop_policy = shared_config.stop_policy;
        let control = Box::new(ServerControlImpl {
            listener: listener.as_ref().map_or_else(Weak::new, Arc::downgrade),
            final_conns,
            escalated_flag,
            #[cfg(feature = "http3")]
            quic: quic.as_ref().map_or_else(Weak::new, Arc::downgrade),
        });

        Ok(HttpServerHandle {
            inner: Arc::new(HandleInner {
                tcp_addr,
                udp_addr,
                counters,
                clock,
                default_stop_policy,
                barrier,
                control,
            }),
        })
    }
}
