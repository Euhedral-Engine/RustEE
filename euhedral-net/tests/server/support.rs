use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use euhedral_hardware_utils::affinity;
use euhedral_net::frame::ServerStreamSender;
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::server::HttpServerConfig;
#[cfg(feature = "http3")]
use euhedral_net::tls::TlsServerConfig;
use std::io;
use std::io::{Read, Write};
#[cfg(feature = "http2")]
use std::net::TcpStream;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::{Arc, mpsc};
use std::time::Duration;

pub(super) const PATIENCE: Duration = Duration::from_secs(20);

pub(super) fn loopback_ephemeral() -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0)
}

pub(super) fn tcp_config(addr: SocketAddr) -> HttpServerConfig {
    HttpServerConfig {
        tcp_bind: Some(addr),
        ..HttpServerConfig::default()
    }
}

#[cfg(feature = "http3")]
pub(super) fn udp_config(addr: SocketAddr, quic_tls: Arc<TlsServerConfig>) -> HttpServerConfig {
    HttpServerConfig {
        udp_bind: Some(addr),
        quic_tls: Some(quic_tls),
        ..HttpServerConfig::default()
    }
}

pub(super) fn recv_patience<T>(rx: &mpsc::Receiver<T>, what: &str) -> T {
    rx.recv_timeout(PATIENCE)
        .unwrap_or_else(|err| panic!("timed out waiting for {what}: {err}"))
}

pub(super) fn read_eintr<S: Read>(stream: &mut S, buf: &mut [u8]) -> io::Result<usize> {
    loop {
        match stream.read(buf) {
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

pub(super) fn write_all_eintr<S: Write>(stream: &mut S, mut data: &[u8]) -> io::Result<()> {
    while !data.is_empty() {
        match stream.write(data) {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::WriteZero, "write zero")),
            Ok(n) => data = &data[n..],
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        }
    }
    loop {
        match stream.flush() {
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

pub(super) fn start_lattice() -> Arc<ControlPlaneLattice> {
    start_lattice_with_cpu_limit(2)
}

pub(super) fn start_lattice_with_cpu_limit(limit: usize) -> Arc<ControlPlaneLattice> {
    let allowed = affinity::base_mask();
    let cpus: Vec<usize> = allowed.iter().take(limit).collect();
    assert!(!cpus.is_empty(), "this process must have at least one CPU");
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    config.name = "net-http-server-test".into();
    config.shard_name = "net-http-server-test".into();
    config.allowed_cpus = cpus.into_iter().collect();
    config.shutdown_timeout = Duration::from_secs(5);
    config.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(config).unwrap();
    lattice.start().unwrap();
    lattice
}

// ---------------------------------------------------------------------------
// Signal frame helper (used for stopped, on_drain, and on_cancel callbacks)
// ---------------------------------------------------------------------------

pub(super) struct SignalFrame {
    pub(super) tx: Option<mpsc::Sender<()>>,
}

impl SignalFrame {
    pub(super) fn pair() -> (FrameBox, mpsc::Receiver<()>) {
        let (tx, rx) = mpsc::channel();
        let frame = FrameBox::new(FrameHeader::new(7), Self { tx: Some(tx) });
        (frame, rx)
    }

    pub(super) fn from_tx(tx: mpsc::Sender<()>) -> FrameBox {
        FrameBox::new(FrameHeader::new(7), Self { tx: Some(tx) })
    }
}

impl Frame for SignalFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(());
        }
        Ok(())
    }
}

pub(super) struct DrainCompleteFrame {
    sender: Option<ServerStreamSender>,
    pub(super) payload: &'static [u8],
    fired: Option<mpsc::Sender<()>>,
}

impl DrainCompleteFrame {
    pub(super) fn into_box(
        sender: ServerStreamSender,
        payload: &'static [u8],
        fired: mpsc::Sender<()>,
    ) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(8),
            Self {
                sender: Some(sender),
                payload,
                fired: Some(fired),
            },
        )
    }
}

impl Frame for DrainCompleteFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(sender) = self.sender.take() {
            let _ = sender.send_pieces(PieceChain::single(Piece::from_static(self.payload)));
            let _ = sender.complete();
        }
        if let Some(tx) = self.fired.take() {
            let _ = tx.send(());
        }
        Ok(())
    }
}

#[cfg(feature = "http2")]
pub(super) fn read_until_peer_closed(stream: &mut TcpStream) {
    let mut buf = [0u8; 4096];
    loop {
        match read_eintr(stream, &mut buf) {
            Ok(0) => return,
            Ok(_) => {}
            Err(err) => {
                assert!(
                    !matches!(
                        err.kind(),
                        io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
                    ),
                    "timed out waiting for peer to close socket: {err}"
                );
                return;
            }
        }
    }
}
