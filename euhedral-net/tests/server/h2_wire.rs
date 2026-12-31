use super::service::chain_to_vec;
use super::support::{PATIENCE, read_eintr, write_all_eintr};
use bytes::Bytes;
use euhedral_net::message::{
    HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, Scheme, Version,
};
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::proto::h2::{H2Config, H2Conn, H2Event, H2Role};
use std::collections::HashMap;
use std::io;
use std::io::{Read, Write};
use std::time::Instant;

#[cfg(feature = "http2")]
#[derive(Default)]
pub(super) struct H2StreamState {
    pub(super) status: Option<u16>,
    pub(super) headers: HeaderList,
    pub(super) body: Vec<u8>,
    pub(super) trailers: Option<HeaderList>,
    pub(super) ended: bool,
    pub(super) reset: bool,
    pub(super) reset_raw_code: Option<u32>,
}

#[cfg(feature = "http2")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum H2DrainOutcome {
    Matched,
    PeerEof,
    PeerAborted,
}

#[cfg(feature = "http2")]
pub(super) struct H2LoopbackClient<S: Read + Write> {
    pub(super) stream: S,
    pub(super) h2: H2Conn,
    pub(super) events: Vec<H2Event>,
    pub(super) streams: HashMap<u32, H2StreamState>,
    pub(super) goaway_seen: bool,
}

#[cfg(feature = "http2")]
impl<S: Read + Write> H2LoopbackClient<S> {
    pub(super) fn new(stream: S) -> Self {
        let mut client = Self {
            stream,
            h2: H2Conn::new(H2Role::Client, H2Config::default()).expect("client H2Conn"),
            events: Vec::new(),
            streams: HashMap::new(),
            goaway_seen: false,
        };
        client.flush_out();
        client
    }

    pub(super) fn flush_out(&mut self) {
        let mut chain = PieceChain::empty();
        while self.h2.has_pending_write() {
            let wrote = self.h2.poll_write(&mut chain, 64 * 1024);
            if wrote == 0 {
                break;
            }
        }
        if !chain.is_empty() {
            let flat = chain_to_vec(&chain);
            write_all_eintr(&mut self.stream, &flat).expect("write h2 bytes");
        }
    }

    pub(super) fn feed_wire_bytes(&mut self, bytes: &[u8]) {
        let piece = Piece::from_bytes(Bytes::copy_from_slice(bytes));
        self.h2
            .feed(piece, &mut self.events)
            .expect("feed h2 bytes");
        let drained = std::mem::take(&mut self.events);
        for ev in drained {
            match ev {
                H2Event::ResponseHeaders {
                    stream_id,
                    head,
                    end_stream,
                } => {
                    let st = self.streams.entry(stream_id).or_default();
                    st.status = Some(head.status);
                    st.headers = head.headers;
                    if end_stream {
                        st.ended = true;
                    }
                }
                H2Event::Data {
                    stream_id,
                    data,
                    end_stream,
                } => {
                    let len = data.len() as u32;
                    let st = self.streams.entry(stream_id).or_default();
                    st.body.extend_from_slice(data.as_slice());
                    if end_stream {
                        st.ended = true;
                    }
                    if len > 0 {
                        self.h2.credit_stream_recv(stream_id, len);
                    }
                }
                H2Event::Trailers {
                    stream_id,
                    trailers,
                } => {
                    let st = self.streams.entry(stream_id).or_default();
                    st.trailers = Some(trailers);
                    st.ended = true;
                }
                H2Event::StreamReset {
                    stream_id,
                    raw_code,
                    ..
                } => {
                    let st = self.streams.entry(stream_id).or_default();
                    st.reset = true;
                    st.reset_raw_code = Some(raw_code);
                    st.ended = true;
                }
                H2Event::GoAway { .. } => {
                    self.goaway_seen = true;
                }
                _ => {}
            }
        }
    }

    pub(super) fn pump_once(&mut self) {
        self.flush_out();
        let mut buf = [0u8; 16 * 1024];
        let n = read_eintr(&mut self.stream, &mut buf).expect("read h2 wire bytes");
        assert!(n > 0, "unexpected EOF on HTTP/2 connection");
        self.feed_wire_bytes(&buf[..n]);
        self.flush_out();
    }

    /// Reads frames from a closing connection without writing back to the socket (writing
    /// `SETTINGS ACK` or `WINDOW_UPDATE` into a peer-closed socket triggers a TCP RST).
    pub(super) fn drain_read_only_until<F: Fn(&Self) -> bool>(
        &mut self,
        what: &str,
        pred: F,
    ) -> H2DrainOutcome {
        let deadline = Instant::now() + PATIENCE;
        let mut buf = [0u8; 16 * 1024];
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for H2: {what}"
            );
            match read_eintr(&mut self.stream, &mut buf) {
                Ok(0) => return H2DrainOutcome::PeerEof,
                Ok(n) => self.feed_wire_bytes(&buf[..n]),
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::ConnectionReset | io::ErrorKind::ConnectionAborted
                    ) =>
                {
                    return H2DrainOutcome::PeerAborted;
                }
                Err(err) => panic!("read h2 wire bytes ({what}): {err}"),
            }
        }
        H2DrainOutcome::Matched
    }

    pub(super) fn drive_until<F: Fn(&Self) -> bool>(&mut self, what: &str, pred: F) {
        let deadline = Instant::now() + PATIENCE;
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for H2: {what}"
            );
            self.pump_once();
        }
    }

    pub(super) fn drive_while_progressing(
        &mut self,
        what: &str,
        pred: impl Fn(&Self) -> bool,
        progress: impl Fn(&Self) -> usize,
    ) {
        let mut deadline = Instant::now() + PATIENCE;
        let mut last = progress(self);
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out with no progress waiting for H2: {what} (stuck at {last} bytes)"
            );
            self.pump_once();
            let now = progress(self);
            if now != last {
                last = now;
                deadline = Instant::now() + PATIENCE;
            }
        }
    }

    pub(super) fn queue_request(&mut self, method: Method, path: &str, end_stream: bool) -> u32 {
        let mut head = RequestHead::new(
            method,
            Piece::from_bytes(Bytes::copy_from_slice(path.as_bytes())),
        )
        .with_version(Version::Http2)
        .with_scheme(Scheme::Http);
        head.headers.push(
            HeaderName::Known(KnownHeader::Host),
            HeaderValue::from_bytes(b"localhost").unwrap(),
        );
        self.h2
            .open_request(&head, end_stream)
            .expect("send h2 request")
    }

    pub(super) fn send_request(&mut self, method: Method, path: &str, end_stream: bool) -> u32 {
        let sid = self.queue_request(method, path, end_stream);
        self.flush_out();
        sid
    }
}
