use super::support::PATIENCE;
use euhedral_net::tls::{
    AlpnProtocol, ServerCertSource, TlsOffloadMode, TlsProtocolVersion, TlsServerConfig,
    TlsServerOptions, provider,
};
use rustls::RootCertStore;
use rustls_pki_types::{CertificateDer, PrivateKeyDer, ServerName};
use std::io;
use std::net::{SocketAddr, TcpStream};
use std::sync::Arc;

#[cfg(feature = "tls")]
pub(super) fn make_tcp_tls_server_config(
    ca: CertificateDer<'static>,
    leaf: CertificateDer<'static>,
    key: PrivateKeyDer<'static>,
    alpn: Vec<AlpnProtocol>,
    offload: TlsOffloadMode,
) -> Arc<TlsServerConfig> {
    let mut opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![leaf, ca],
        key,
    });
    opts.alpn_protocols = alpn;
    opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    opts.offload = offload;
    Arc::new(TlsServerConfig::new(opts).expect("build TlsServerConfig"))
}

#[cfg(feature = "http3")]
pub(super) fn make_quic_tls_server_config(
    ca: CertificateDer<'static>,
    leaf: CertificateDer<'static>,
    key: PrivateKeyDer<'static>,
) -> Arc<TlsServerConfig> {
    let mut opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![leaf, ca],
        key,
    });
    opts.alpn_protocols = vec![AlpnProtocol::Http3];
    opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    opts.offload = TlsOffloadMode::UserspaceOnly;
    Arc::new(TlsServerConfig::new_for_quic(opts).expect("build QUIC TlsServerConfig"))
}

#[cfg(feature = "tls")]
pub(super) fn make_rustls_client_config(
    ca: CertificateDer<'static>,
    alpn: &[&[u8]],
) -> Arc<rustls::ClientConfig> {
    let mut roots = RootCertStore::empty();
    roots.add(ca).expect("add test CA");
    let mut cfg = rustls::ClientConfig::builder_with_provider(Arc::clone(provider()))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("tls 1.3")
        .with_root_certificates(roots)
        .with_no_client_auth();
    cfg.alpn_protocols = alpn.iter().map(|p| p.to_vec()).collect();
    Arc::new(cfg)
}

#[cfg(feature = "tls")]
pub(super) fn connect_tls(
    addr: SocketAddr,
    client_cfg: Arc<rustls::ClientConfig>,
) -> io::Result<rustls::StreamOwned<rustls::ClientConnection, TcpStream>> {
    let tcp = TcpStream::connect(addr)?;
    tcp.set_nodelay(true)?;
    tcp.set_read_timeout(Some(PATIENCE))?;
    tcp.set_write_timeout(Some(PATIENCE))?;
    let server_name = ServerName::try_from("localhost").expect("valid server name");
    let conn = rustls::ClientConnection::new(client_cfg, server_name)
        .map_err(|e| io::Error::other(e.to_string()))?;
    let mut stream = rustls::StreamOwned::new(conn, tcp);
    while stream.conn.is_handshaking() {
        match stream.conn.complete_io(&mut stream.sock) {
            Ok(_) => {}
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        }
    }
    Ok(stream)
}
