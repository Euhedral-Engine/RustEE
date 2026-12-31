//! Admits accepted or adopted sockets into the configured connection driver.

use std::io;
use std::net::TcpStream;
use std::sync::Arc;

use euhedral_core::generics::LatticeSource;
use euhedral_io::OwnedSock;

use crate::frame::HttpService;

use super::super::conn::{ConnControl, TcpConnSource};
use super::super::tls_io::raw_sock;
use super::{ListenerState, TcpListenerSource};

impl<H: HttpService> TcpListenerSource<H> {
    pub(in crate::server) fn adopt_tcp(
        &self,
        stream: TcpStream,
    ) -> Result<(), (io::Error, TcpStream)> {
        let Some(mut state) = self.state.try_enter() else {
            return Err((io::Error::from(io::ErrorKind::WouldBlock), stream));
        };
        if state.barrier.stop_started() || state.completed {
            return Err((io::Error::from(io::ErrorKind::NotConnected), stream));
        }
        if let Err(kind) = state
            .counters
            .try_reserve_tcp_connection(state.config.max_connections)
        {
            if kind == io::ErrorKind::WouldBlock {
                state.counters.inc_rejected_at_cap();
            }
            return Err((io::Error::from(kind), stream));
        }
        let result = self.prepare_connection(&mut state).and_then(|conn| {
            stream.set_nonblocking(true)?;
            Ok(conn)
        });
        let conn = match result {
            Ok(conn) => conn,
            Err(error) => {
                state.counters.release_tcp_connection();
                return Err((error, stream));
            }
        };
        self.dispatch_connection(&mut state, conn, stream.into())
            .map_err(|(error, owned)| (error, TcpStream::from(owned)))
    }

    pub(super) fn dispatch_socket(
        &self,
        state: &mut ListenerState<H>,
        sock: OwnedSock,
    ) -> Result<(), (io::Error, OwnedSock)> {
        let conn = match self.prepare_connection(state) {
            Ok(conn) => conn,
            Err(error) => {
                state.counters.release_tcp_connection();
                return Err((error, sock));
            }
        };
        self.dispatch_connection(state, conn, sock)
    }

    fn prepare_connection(
        &self,
        state: &mut ListenerState<H>,
    ) -> io::Result<Arc<TcpConnSource<H>>> {
        state.conns.retain(|w| w.strong_count() > 0);
        let service = state.service.clone().ok_or(io::ErrorKind::NotConnected)?;
        TcpConnSource::new(
            state.next_conn_id,
            Arc::clone(&state.config),
            #[cfg(feature = "tls")]
            state.current_tls.clone(),
            service,
            state.io.clone(),
            state.clock.clone(),
            Arc::clone(&state.counters),
            Arc::clone(&state.barrier),
        )
        .map_err(io::Error::other)
    }

    fn dispatch_connection(
        &self,
        state: &mut ListenerState<H>,
        conn: Arc<TcpConnSource<H>>,
        sock: OwnedSock,
    ) -> Result<(), (io::Error, OwnedSock)> {
        state.next_conn_id = state.next_conn_id.wrapping_add(1);
        state.barrier.add_intake();
        state.barrier.add_component();
        let attached = if let Some(driver) = state.driver.upgrade() {
            driver.add(conn.clone());
            true
        } else {
            state
                .lattice
                .upgrade()
                .is_some_and(|lattice| lattice.add_upstream(conn.clone()).is_ok())
        };
        if !attached {
            state.counters.release_tcp_connection();
            return Self::refuse_connection(&conn, sock);
        }

        if state.config.tcp_nodelay
            && let Some(io) = state.io.upgrade()
        {
            let _ = io.set_tcp_nodelay(raw_sock(&sock), true);
        }
        state.counters.inc_accepted();
        conn.post_control(ConnControl::AcceptSocket(sock));
        state.conns.push(Arc::downgrade(&conn));
        Ok(())
    }

    pub(super) fn refuse_connection(
        conn: &TcpConnSource<H>,
        sock: OwnedSock,
    ) -> Result<(), (io::Error, OwnedSock)> {
        // The lattice may have already completed the refused source.
        conn.complete();
        Err((io::Error::from(io::ErrorKind::NotConnected), sock))
    }
}
