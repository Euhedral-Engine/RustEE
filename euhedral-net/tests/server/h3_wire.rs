use super::support::{PATIENCE, loopback_ephemeral};
use super::tls::make_rustls_client_config;
use bytes::{Bytes, BytesMut};
use euhedral_net::message::{
    HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, Scheme, Version,
};
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::proto::h3::frame::H3ErrorCode;
use euhedral_net::proto::h3::{
    H3Config, H3EndpointCore, H3EndpointEvent, H3Event, H3Role, H3Transmit,
};
use quinn_proto::crypto::rustls::QuicClientConfig;
use quinn_proto::{ClientConfig as QuinnClientConfig, EndpointConfig, TransportConfig};
use rustls_pki_types::CertificateDer;
use std::collections::HashMap;
use std::io;
use std::net::{SocketAddr, UdpSocket};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[cfg(feature = "http3")]
#[derive(Debug, Default)]
pub(super) struct H3StreamState {
    pub(super) status: Option<u16>,
    pub(super) body: Vec<u8>,
    pub(super) trailers: Option<HeaderList>,
    pub(super) ended: bool,
    pub(super) reset: bool,
    pub(super) reset_raw_code: Option<u64>,
    pub(super) send_stopped: Option<u64>,
}

#[cfg(feature = "http3")]
pub(super) struct H3LoopbackClient {
    pub(super) sock: UdpSocket,
    pub(super) core: H3EndpointCore,
    pub(super) handle: quinn_proto::ConnectionHandle,
    pub(super) connected: bool,
    pub(super) conn_lost: bool,
    pub(super) goaway_seen: bool,
    pub(super) streams: HashMap<u64, H3StreamState>,
}

#[cfg(feature = "http3")]
impl H3LoopbackClient {
    pub(super) fn connect(server_addr: SocketAddr, ca: CertificateDer<'static>) -> Self {
        let sock = UdpSocket::bind(loopback_ephemeral()).expect("bind client udp");
        sock.set_read_timeout(Some(Duration::from_millis(50)))
            .expect("udp read timeout");

        let client_tls = make_rustls_client_config(ca, &[b"h3"]);
        let quic_crypto = QuicClientConfig::try_from(client_tls).expect("QuicClientConfig");
        let mut quinn_client = QuinnClientConfig::new(Arc::new(quic_crypto));
        let mut transport = TransportConfig::default();
        transport.max_idle_timeout(Some(Duration::from_secs(30).try_into().unwrap()));
        quinn_client.transport_config(Arc::new(transport));

        let mut core = H3EndpointCore::new(
            H3Role::Client,
            Arc::new(EndpointConfig::default()),
            None,
            H3Config::default(),
            false,
            None,
        )
        .expect("client H3EndpointCore");
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let handle = core
            .connect(
                Instant::now(),
                quinn_client,
                server_addr,
                "localhost",
                &mut events,
                &mut transmits,
            )
            .expect("h3 client connect");

        let mut client = Self {
            sock,
            core,
            handle,
            connected: false,
            conn_lost: false,
            goaway_seen: false,
            streams: HashMap::new(),
        };
        client.flush_transmits(&mut transmits);
        client.process_events(&mut events);
        client.drive_until("h3 handshake connected", |c| c.connected);
        client
    }

    fn send_udp_eintr(&self, data: &[u8], dest: SocketAddr) {
        loop {
            match self.sock.send_to(data, dest) {
                Ok(_) => return,
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => panic!("udp send failed: {err}"),
            }
        }
    }

    pub(super) fn flush_transmits(&self, transmits: &mut Vec<H3Transmit>) {
        for tx in transmits.drain(..) {
            if let Some(stride) = tx.segment_size
                && stride > 0
                && tx.payload.len() > stride
            {
                for chunk in tx.payload.chunks(stride) {
                    self.send_udp_eintr(chunk, tx.destination);
                }
            } else {
                self.send_udp_eintr(&tx.payload, tx.destination);
            }
        }
    }

    pub(super) fn process_events(&mut self, events: &mut Vec<H3EndpointEvent>) {
        for ev in events.drain(..) {
            match ev {
                H3EndpointEvent::Connected { .. } => {
                    self.connected = true;
                }
                H3EndpointEvent::ConnectionLost { .. }
                | H3EndpointEvent::ConnectionDrained { .. } => {
                    self.conn_lost = true;
                }
                H3EndpointEvent::H3 { event, .. } => match event {
                    H3Event::ResponseHeaders { stream_id, head } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.status = Some(head.status);
                    }
                    H3Event::Data { stream_id, data } => {
                        let len = data.len();
                        let st = self.streams.entry(stream_id).or_default();
                        st.body.extend_from_slice(data.as_slice());
                        if len > 0 {
                            let mut sub_ev = Vec::new();
                            let mut sub_tx = Vec::new();
                            self.core.credit_stream_recv(
                                self.handle,
                                Instant::now(),
                                stream_id,
                                len,
                                &mut sub_ev,
                                &mut sub_tx,
                            );
                            self.flush_transmits(&mut sub_tx);
                            self.process_events(&mut sub_ev);
                        }
                    }
                    H3Event::Trailers {
                        stream_id,
                        trailers,
                    } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.trailers = Some(trailers);
                    }
                    H3Event::StreamFinished { stream_id } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.ended = true;
                    }
                    H3Event::StreamReset {
                        stream_id,
                        raw_code,
                        ..
                    } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.reset = true;
                        st.reset_raw_code = Some(raw_code);
                        st.ended = true;
                    }
                    H3Event::SendStopped {
                        stream_id,
                        raw_code,
                        ..
                    } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.send_stopped = Some(raw_code);
                    }
                    H3Event::GoAway { .. } => {
                        self.goaway_seen = true;
                    }
                    _ => {}
                },
            }
        }
    }

    pub(super) fn pump_once(&mut self) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let mut buf = [0u8; 64 * 1024];
        match self.sock.recv_from(&mut buf) {
            Ok((n, peer)) => {
                let data = BytesMut::from(&buf[..n]);
                self.core.handle_datagram(
                    Instant::now(),
                    peer,
                    None,
                    None,
                    data,
                    &mut events,
                    &mut transmits,
                );
            }
            Err(err)
                if err.kind() == io::ErrorKind::WouldBlock
                    || err.kind() == io::ErrorKind::TimedOut
                    || err.kind() == io::ErrorKind::Interrupted =>
            {
                self.core
                    .handle_timeouts(Instant::now(), &mut events, &mut transmits);
            }
            Err(err) => panic!("h3 client udp recv error: {err}"),
        }
        self.core
            .handle_timeouts(Instant::now(), &mut events, &mut transmits);
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    pub(super) fn drive_until<F: Fn(&Self) -> bool>(&mut self, what: &str, pred: F) {
        let deadline = Instant::now() + PATIENCE;
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for H3: {what}; streams={:?}",
                self.streams
            );
            self.pump_once();
        }
    }

    pub(super) fn send_request(&mut self, method: Method, path: &str, end_stream: bool) -> u64 {
        let mut head = RequestHead::new(
            method,
            Piece::from_bytes(Bytes::copy_from_slice(path.as_bytes())),
        )
        .with_version(Version::Http3)
        .with_scheme(Scheme::Https);
        head.headers.push(
            HeaderName::Known(KnownHeader::Host),
            HeaderValue::from_bytes(b"localhost").unwrap(),
        );
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let sid = self
            .core
            .open_request(
                self.handle,
                Instant::now(),
                &head,
                end_stream,
                &mut events,
                &mut transmits,
            )
            .expect("send h3 request");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
        sid
    }

    pub(super) fn send_data(&mut self, stream_id: u64, data: &'static [u8], end_stream: bool) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core
            .send_data(
                self.handle,
                Instant::now(),
                stream_id,
                PieceChain::single(Piece::from_static(data)),
                end_stream,
                &mut events,
                &mut transmits,
            )
            .expect("send h3 data");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    pub(super) fn send_trailers(&mut self, stream_id: u64, trailers: &HeaderList) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core
            .send_trailers(
                self.handle,
                Instant::now(),
                stream_id,
                trailers,
                &mut events,
                &mut transmits,
            )
            .expect("send h3 trailers");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    pub(super) fn reset_stream(&mut self, stream_id: u64, code: H3ErrorCode) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core
            .reset_stream(
                self.handle,
                Instant::now(),
                stream_id,
                code,
                &mut events,
                &mut transmits,
            )
            .expect("reset h3 stream");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    pub(super) fn close_connection(&mut self, code: H3ErrorCode) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core.close_connection(
            self.handle,
            Instant::now(),
            code,
            Bytes::from_static(b"client-close"),
            &mut events,
            &mut transmits,
        );
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }
}
