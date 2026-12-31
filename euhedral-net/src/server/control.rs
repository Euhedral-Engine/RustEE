//! Dispatches handle commands to the transport sources.

#[cfg(doc)]
use super::HttpServerHandle;
#[cfg(feature = "http3")]
use super::quic::{QuicControl, QuicEndpointSource};
use super::{
    StopPolicy,
    conn::{ConnControl, TcpConnSource},
    listener::TcpListenerSource,
};
use crate::frame::{HttpFrame, HttpService};
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;
use euhedral_core::frames::FrameBox;
use std::sync::atomic::{AtomicBool, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};
use std::{io, net::TcpStream};

/// Type-erased control dispatch held by [`HttpServerHandle`] so the handle does not carry `<H>`.
pub(super) trait ServerControl: Send + Sync {
    fn stop_manual(&self);
    fn is_request_frame(&self, frame: &FrameBox) -> bool;
    fn adopt_tcp(&self, stream: TcpStream) -> Result<(), (io::Error, TcpStream)>;
    #[cfg(feature = "tls")]
    fn reload_tls(&self, config: Arc<TlsServerConfig>);
    #[cfg(feature = "http3")]
    fn reload_quic_tls(&self, config: Arc<TlsServerConfig>);
    fn initiate_stop(&self, policy: StopPolicy);
    fn escalate_now(&self);
}

pub(super) struct ServerControlImpl<H: HttpService> {
    pub(super) listener: Weak<TcpListenerSource<H>>,
    /// Snapshot of live TCP connections published when `TcpListenerSource::finish_stop` completes,
    /// so a later `escalate_now()` still reaches active connections after the listener detaches.
    pub(super) final_conns: Arc<OnceLock<Vec<Weak<TcpConnSource<H>>>>>,
    pub(super) escalated_flag: Arc<AtomicBool>,
    #[cfg(feature = "http3")]
    pub(super) quic: Weak<QuicEndpointSource<H>>,
}

impl<H: HttpService> ServerControl for ServerControlImpl<H> {
    fn stop_manual(&self) {
        self.initiate_stop(StopPolicy::immediate());
        self.escalate_now();
        if let Some(listener) = self.listener.upgrade() {
            listener.stop_manual_connections();
        }
    }

    fn is_request_frame(&self, frame: &FrameBox) -> bool {
        frame.downcast_ref::<HttpFrame<H>>().is_some()
    }

    fn adopt_tcp(&self, stream: TcpStream) -> Result<(), (io::Error, TcpStream)> {
        match self.listener.upgrade() {
            Some(listener) => listener.adopt_tcp(stream),
            None => Err((io::Error::from(io::ErrorKind::Unsupported), stream)),
        }
    }

    #[cfg(feature = "tls")]
    fn reload_tls(&self, config: Arc<TlsServerConfig>) {
        if let Some(listener) = self.listener.upgrade() {
            listener.reload_tls(Arc::clone(&config));
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::ReloadTls(config));
        }
    }

    #[cfg(feature = "http3")]
    fn reload_quic_tls(&self, config: Arc<TlsServerConfig>) {
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::ReloadTls(config));
        }
    }

    fn initiate_stop(&self, policy: StopPolicy) {
        if let Some(listener) = self.listener.upgrade() {
            listener.stop_with(policy);
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::DrainOrStop(policy));
        }
    }

    fn escalate_now(&self) {
        self.escalated_flag.store(true, Ordering::SeqCst);
        // Symmetric Dekker pair with `TcpListenerSource::finish_stop` (`final_conns.set`,
        // `fence(SeqCst)`, `escalated_flag.load(SeqCst)`): `OnceLock::get` is Acquire, not
        // SeqCst, so this fence is required to forbid both sides missing each other's write.
        fence(Ordering::SeqCst);
        if let Some(listener) = self.listener.upgrade() {
            listener.escalate_now();
        }
        if let Some(conns) = self.final_conns.get() {
            for weak_conn in conns {
                if let Some(conn) = weak_conn.upgrade() {
                    conn.post_control(ConnControl::EscalateNow);
                }
            }
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::EscalateNow);
        }
    }
}
