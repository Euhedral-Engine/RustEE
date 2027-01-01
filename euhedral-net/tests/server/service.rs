use super::support::{DrainCompleteFrame, SignalFrame};
use bytes::Bytes;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::ingest::QueueIngestSink;
#[cfg(any(feature = "tls", feature = "http2"))]
use euhedral_net::error::StreamAbortReason;
use euhedral_net::error::{ProtocolError, ServerErrorOrigin};
use euhedral_net::frame::{
    CommunicationMethod, DetachedResponder, HttpService, RouteDecision, ServerInbound,
    ServerResponder, ServerStreamSender, StreamToken,
};
use euhedral_net::message::{HeaderList, HeaderName, HeaderValue, RequestHead, ResponseHead};
use euhedral_net::piece::{Piece, PieceChain};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};

struct SubgraphTestReceiver {
    delivered: Arc<AtomicUsize>,
    sink: Arc<QueueIngestSink>,
    upstream: Mutex<Option<Arc<dyn LatticeSource>>>,
}

impl SubgraphTestReceiver {
    fn new(delivered: Arc<AtomicUsize>, sink: Arc<QueueIngestSink>) -> Arc<Self> {
        Arc::new(Self {
            delivered,
            sink,
            upstream: Mutex::new(None),
        })
    }
}

impl LatticeTerminal for SubgraphTestReceiver {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        upstream.request(16);
        *self.upstream.lock().expect("upstream lock") = Some(upstream);
    }
}

impl LatticeReceiver for SubgraphTestReceiver {
    fn push(&self, frame: FrameBox) {
        self.delivered.fetch_add(1, Ordering::AcqRel);
        let _ = self.sink.offer(frame);
    }

    fn on_complete(&self) {
        *self.upstream.lock().expect("upstream lock") = None;
    }

    fn on_error(&self, _error: Failure) {
        *self.upstream.lock().expect("upstream lock") = None;
    }
}

// ---------------------------------------------------------------------------
// Shared multi-route test service
// ---------------------------------------------------------------------------

struct ClientStreamAcc {
    body: Vec<u8>,
    trailer: Option<String>,
}

#[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct AbortedNotice {
    pub(super) reason: StreamAbortReason,
    pub(super) canceled: bool,
}

struct ServiceGates {
    server_stream_sender: Mutex<Option<mpsc::Sender<ServerStreamSender>>>,
    parked_sender: Mutex<Option<mpsc::Sender<ServerStreamSender>>>,
    detached_responder: Mutex<Option<mpsc::Sender<DetachedResponder>>>,
    drain_stream_open: Mutex<Option<mpsc::Sender<()>>>,
    drain_callback_fired: Mutex<Option<mpsc::Sender<()>>>,
    hung_stream_open: Mutex<Option<mpsc::Sender<()>>>,
    hung_drain_fired: Mutex<Option<mpsc::Sender<()>>>,
    hung_cancel_fired: Mutex<Option<mpsc::Sender<()>>>,
    hung_kill_switch: Mutex<Option<Arc<AtomicBool>>>,
    #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
    aborted: Mutex<Option<mpsc::Sender<AbortedNotice>>>,
    client_stream_data: Mutex<Option<mpsc::Sender<Vec<u8>>>>,
    subgraph_delivered: Arc<AtomicUsize>,
    subgraph_sink: Mutex<Option<Arc<QueueIngestSink>>>,
}

impl Default for ServiceGates {
    fn default() -> Self {
        Self {
            server_stream_sender: Mutex::new(None),
            parked_sender: Mutex::new(None),
            detached_responder: Mutex::new(None),
            drain_stream_open: Mutex::new(None),
            drain_callback_fired: Mutex::new(None),
            hung_stream_open: Mutex::new(None),
            hung_drain_fired: Mutex::new(None),
            hung_cancel_fired: Mutex::new(None),
            hung_kill_switch: Mutex::new(None),
            #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
            aborted: Mutex::new(None),
            client_stream_data: Mutex::new(None),
            subgraph_delivered: Arc::new(AtomicUsize::new(0)),
            subgraph_sink: Mutex::new(None),
        }
    }
}

pub(super) enum AsyncDetachedOp {
    Respond { status: u16, body: Vec<u8> },
    OpenStream { chunks: Vec<&'static [u8]> },
    SendError { status: u16, body: &'static [u8] },
    DropUnanswered,
}

struct AsyncDetachedFrame {
    detached: Option<DetachedResponder>,
    op: AsyncDetachedOp,
}

impl AsyncDetachedFrame {
    fn into_box(id_hash: u64, detached: DetachedResponder, op: AsyncDetachedOp) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(id_hash),
            Self {
                detached: Some(detached),
                op,
            },
        )
    }
}

impl Frame for AsyncDetachedFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(mut detached) = self.detached.take() else {
            return Ok(());
        };
        match &mut self.op {
            AsyncDetachedOp::Respond { status, body } => {
                let payload = std::mem::take(body);
                let _ = detached.respond(ResponseHead::new(*status), piece_from_vec(payload));
            }
            AsyncDetachedOp::OpenStream { chunks } => {
                if let Ok(sender) = detached.open_stream(ResponseHead::new(200)) {
                    for chunk in chunks.iter() {
                        let _ = sender.send_pieces(PieceChain::single(Piece::from_static(chunk)));
                    }
                    let _ = sender.complete();
                }
            }
            AsyncDetachedOp::SendError { status, body } => {
                let _ = detached.send_error(
                    *status,
                    ServerErrorOrigin::ServiceUnavailable,
                    HeaderList::new(),
                    PieceChain::single(Piece::from_static(body)),
                );
            }
            AsyncDetachedOp::DropUnanswered => {
                drop(detached);
            }
        }
        Ok(())
    }
}

struct TestServiceInner {
    gates: ServiceGates,
    client_streams: Mutex<HashMap<StreamToken, ClientStreamAcc>>,
    bidi_senders: Mutex<HashMap<StreamToken, ServerStreamSender>>,
    bidi_unary: Mutex<HashMap<StreamToken, Vec<u8>>>,
}

#[derive(Clone)]
pub(super) struct TestService {
    inner: Arc<TestServiceInner>,
}

impl TestService {
    pub(super) fn new() -> Self {
        Self {
            inner: Arc::new(TestServiceInner {
                gates: ServiceGates::default(),
                client_streams: Mutex::new(HashMap::new()),
                bidi_senders: Mutex::new(HashMap::new()),
                bidi_unary: Mutex::new(HashMap::new()),
            }),
        }
    }

    pub(super) fn set_subgraph_sink(&self, sink: Arc<QueueIngestSink>) {
        *self.inner.gates.subgraph_sink.lock().unwrap() = Some(sink);
    }

    pub(super) fn set_detached_gate(&self) -> mpsc::Receiver<DetachedResponder> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.detached_responder.lock().unwrap() = Some(tx);
        rx
    }

    pub(super) fn schedule_async_detached(
        &self,
        id_hash: u64,
        detached: DetachedResponder,
        op: AsyncDetachedOp,
    ) {
        let sink = self
            .inner
            .gates
            .subgraph_sink
            .lock()
            .unwrap()
            .clone()
            .expect("subgraph sink configured");
        let _ = sink.offer(AsyncDetachedFrame::into_box(id_hash, detached, op));
    }

    pub(super) fn set_server_stream_gate(&self) -> mpsc::Receiver<ServerStreamSender> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.server_stream_sender.lock().unwrap() = Some(tx);
        rx
    }

    #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
    pub(super) fn set_aborted_gate(&self) -> mpsc::Receiver<AbortedNotice> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.aborted.lock().unwrap() = Some(tx);
        rx
    }

    #[cfg(feature = "tls")]
    pub(super) fn set_client_stream_data_gate(&self) -> mpsc::Receiver<Vec<u8>> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.client_stream_data.lock().unwrap() = Some(tx);
        rx
    }

    pub(super) fn set_parked_gate(&self) -> mpsc::Receiver<ServerStreamSender> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.parked_sender.lock().unwrap() = Some(tx);
        rx
    }

    pub(super) fn set_drain_aware_gates(&self) -> (mpsc::Receiver<()>, mpsc::Receiver<()>) {
        let (open_tx, open_rx) = mpsc::channel();
        let (fired_tx, fired_rx) = mpsc::channel();
        *self.inner.gates.drain_stream_open.lock().unwrap() = Some(open_tx);
        *self.inner.gates.drain_callback_fired.lock().unwrap() = Some(fired_tx);
        (open_rx, fired_rx)
    }

    pub(super) fn set_hung_stream_gates(
        &self,
    ) -> (mpsc::Receiver<()>, mpsc::Receiver<()>, mpsc::Receiver<()>) {
        let (open_tx, open_rx) = mpsc::channel();
        let (drain_tx, drain_rx) = mpsc::channel();
        let (cancel_tx, cancel_rx) = mpsc::channel();
        *self.inner.gates.hung_stream_open.lock().unwrap() = Some(open_tx);
        *self.inner.gates.hung_drain_fired.lock().unwrap() = Some(drain_tx);
        *self.inner.gates.hung_cancel_fired.lock().unwrap() = Some(cancel_tx);
        (open_rx, drain_rx, cancel_rx)
    }

    pub(super) fn hung_kill_switch(&self) -> Option<Arc<AtomicBool>> {
        self.inner.gates.hung_kill_switch.lock().unwrap().clone()
    }

    pub(super) fn subgraph_delivered(&self) -> usize {
        self.inner.gates.subgraph_delivered.load(Ordering::Acquire)
    }
}

pub(super) fn chain_to_vec(chain: &PieceChain) -> Vec<u8> {
    let mut out = Vec::with_capacity(chain.len_bytes());
    for piece in chain.iter() {
        out.extend_from_slice(piece.as_slice());
    }
    out
}

pub(super) fn piece_from_vec(data: Vec<u8>) -> PieceChain {
    if data.is_empty() {
        PieceChain::empty()
    } else {
        PieceChain::single(Piece::from_bytes(Bytes::from(data)))
    }
}

pub(super) fn head_path(head: &RequestHead) -> &str {
    std::str::from_utf8(head.target.as_slice()).unwrap_or("")
}

impl HttpService for TestService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        match head_path(head) {
            "/unary" | "/expect-accept" | "/async-unary" | "/async-error" | "/async-drop-unary"
            | "/gated-detached" => RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: true,
                max_body_bytes: None,
            },
            "/limit-body" => RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: false,
                max_body_bytes: Some(16),
            },
            "/client-stream" | "/async-drop-cs" | "/async-error-cs" => RouteDecision::Handle {
                method: CommunicationMethod::ClientStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/server-stream"
            | "/server-stream-unary"
            | "/server-stream-reject"
            | "/async-server-stream"
            | "/async-drop-ss"
            | "/parked"
            | "/drain-aware"
            | "/hung-stream" => RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/bidi" | "/bidi-reset" | "/bidi-early-done" | "/bidi-unary" | "/bidi-unary-early"
            | "/async-drop-bidi" | "/async-error-bidi" => RouteDecision::Handle {
                method: CommunicationMethod::Bidi,
                ordered: true,
                max_body_bytes: None,
            },
            "/bidi-limit" | "/bidi-limit-done" => RouteDecision::Handle {
                method: CommunicationMethod::Bidi,
                ordered: true,
                max_body_bytes: Some(16),
            },
            "/early-close" => RouteDecision::EarlyResponse {
                head: ResponseHead::new(200).with_connection_close(),
                body: PieceChain::single(Piece::from_static(b"last")),
            },
            "/expect-reject" => {
                let head = ResponseHead::new(401);
                RouteDecision::EarlyResponse {
                    head,
                    body: PieceChain::single(Piece::from_static(b"denied")),
                }
            }
            "/subgraph" => {
                let sink = self
                    .inner
                    .gates
                    .subgraph_sink
                    .lock()
                    .unwrap()
                    .clone()
                    .expect("subgraph sink configured");
                RouteDecision::AttachSubgraph {
                    method: CommunicationMethod::SingleResponse,
                    ordered: true,
                    receiver: SubgraphTestReceiver::new(
                        Arc::clone(&self.inner.gates.subgraph_delivered),
                        sink,
                    ),
                }
            }
            _ => RouteDecision::EarlyResponse {
                head: ResponseHead::new(404),
                body: PieceChain::single(Piece::from_static(b"not-found")),
            },
        }
    }

    fn execute_frame(
        &self,
        header: &mut FrameHeader,
        method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let token = responder.token();
        match (method, inbound) {
            (CommunicationMethod::SingleResponse, ServerInbound::Request { head, body, .. }) => {
                let path = head_path(head);
                match path {
                    "/async-unary" => {
                        let mut out = b"async-unary:".to_vec();
                        out.extend_from_slice(&chain_to_vec(body));
                        let detached = responder.take().expect("detach async-unary");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::Respond {
                                status: 200,
                                body: out,
                            },
                        );
                        return Ok(());
                    }
                    "/async-error" => {
                        let detached = responder.take().expect("detach async-error");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::SendError {
                                status: 503,
                                body: b"async-503",
                            },
                        );
                        return Ok(());
                    }
                    "/async-drop-unary" => {
                        let detached = responder.take().expect("detach async-drop-unary");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        return Ok(());
                    }
                    "/gated-detached" => {
                        let detached = responder.take().expect("detach gated-detached");
                        if let Some(tx) = self.inner.gates.detached_responder.lock().unwrap().take()
                        {
                            let _ = tx.send(detached);
                        }
                        return Ok(());
                    }
                    _ => {}
                }
                let prefix = match path {
                    "/expect-accept" => b"accepted:".as_slice(),
                    "/subgraph" => b"subgraph:".as_slice(),
                    _ => b"unary:".as_slice(),
                };
                let mut out = Vec::with_capacity(prefix.len() + body.len_bytes());
                out.extend_from_slice(prefix);
                out.extend_from_slice(&chain_to_vec(body));

                let mut resp = ResponseHead::new(200);
                resp.headers.push(
                    HeaderName::from_bytes(b"x-method").unwrap(),
                    HeaderValue::from_bytes(b"unary").unwrap(),
                );
                if let Some(val) = head.headers.get_str("x-req") {
                    resp.headers
                        .push(HeaderName::from_bytes(b"x-req").unwrap(), val.clone());
                }
                let _ = responder.respond(resp, piece_from_vec(out));
                Ok(())
            }
            (CommunicationMethod::ClientStream, ServerInbound::StreamOpen { head }) => {
                match head_path(head) {
                    "/async-drop-cs" => {
                        let detached = responder.take().expect("detach async-drop-cs");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        return Ok(());
                    }
                    "/async-error-cs" => {
                        let detached = responder.take().expect("detach async-error-cs");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::SendError {
                                status: 422,
                                body: b"async-cs-422",
                            },
                        );
                        return Ok(());
                    }
                    _ => {}
                }
                self.inner.client_streams.lock().unwrap().insert(
                    token,
                    ClientStreamAcc {
                        body: Vec::new(),
                        trailer: None,
                    },
                );
                Ok(())
            }
            (
                CommunicationMethod::ClientStream,
                ServerInbound::StreamData { pieces, end_stream },
            ) => {
                if responder.is_detached() || responder.has_responded() {
                    return Ok(());
                }
                let chunk = chain_to_vec(pieces);
                let mut map = self.inner.client_streams.lock().unwrap();
                let acc = map.entry(token).or_insert_with(|| ClientStreamAcc {
                    body: Vec::new(),
                    trailer: None,
                });
                acc.body.extend_from_slice(&chunk);
                if *end_stream {
                    let acc = map.remove(&token).unwrap();
                    drop(map);
                    if let Some(tx) = self.inner.gates.client_stream_data.lock().unwrap().take() {
                        let _ = tx.send(chunk);
                    }
                    let reply = format!(
                        "cs:{}|trailer={}",
                        String::from_utf8_lossy(&acc.body),
                        acc.trailer.as_deref().unwrap_or("none")
                    );
                    let _ = responder
                        .respond(ResponseHead::new(200), piece_from_vec(reply.into_bytes()));
                } else {
                    drop(map);
                    if let Some(tx) = self.inner.gates.client_stream_data.lock().unwrap().take() {
                        let _ = tx.send(chunk);
                    }
                }
                Ok(())
            }
            (CommunicationMethod::ClientStream, ServerInbound::StreamTrailers { trailers }) => {
                let mut map = self.inner.client_streams.lock().unwrap();
                let mut acc = map.remove(&token).unwrap_or(ClientStreamAcc {
                    body: Vec::new(),
                    trailer: None,
                });
                drop(map);
                if let Some(v) = trailers.get_str("x-trailer") {
                    acc.trailer = Some(String::from_utf8_lossy(v.as_bytes()).into_owned());
                }
                let reply = format!(
                    "cs:{}|trailer={}",
                    String::from_utf8_lossy(&acc.body),
                    acc.trailer.as_deref().unwrap_or("none")
                );
                let _ =
                    responder.respond(ResponseHead::new(200), piece_from_vec(reply.into_bytes()));
                Ok(())
            }
            (CommunicationMethod::ServerStream, ServerInbound::Request { head, body, .. }) => {
                match head_path(head) {
                    "/server-stream-unary" => {
                        let mut out = b"ss-unary:".to_vec();
                        out.extend_from_slice(&chain_to_vec(body));
                        responder
                            .respond(ResponseHead::new(200), piece_from_vec(out))
                            .expect("respond on ServerStream");
                        Ok(())
                    }
                    "/server-stream-reject" => {
                        responder
                            .respond(
                                ResponseHead::new(422),
                                PieceChain::single(Piece::from_static(b"ss-bad-body")),
                            )
                            .expect("respond 422 on ServerStream");
                        Ok(())
                    }
                    "/async-server-stream" => {
                        let detached = responder.take().expect("detach async-server-stream");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::OpenStream {
                                chunks: vec![b"async-c1:", b"async-c2"],
                            },
                        );
                        Ok(())
                    }
                    "/async-drop-ss" => {
                        let detached = responder.take().expect("detach async-drop-ss");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        Ok(())
                    }
                    "/drain-aware" => {
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open drain-aware stream");
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"initial:")));
                        let fired_tx = self
                            .inner
                            .gates
                            .drain_callback_fired
                            .lock()
                            .unwrap()
                            .take()
                            .expect("drain callback tx");
                        let _ = responder
                            .drain_handle()
                            .on_drain(DrainCompleteFrame::into_box(
                                sender,
                                b"final-drain",
                                fired_tx,
                            ));
                        if let Some(tx) = self.inner.gates.drain_stream_open.lock().unwrap().take()
                        {
                            let _ = tx.send(());
                        }
                        Ok(())
                    }
                    "/hung-stream" => {
                        if let Some(ks) = header.kill_switch() {
                            *self.inner.gates.hung_kill_switch.lock().unwrap() =
                                Some(Arc::clone(ks));
                        }
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open hung stream");
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"started:")));
                        if let Some(tx) = self.inner.gates.hung_drain_fired.lock().unwrap().take() {
                            let _ = responder.drain_handle().on_drain(SignalFrame::from_tx(tx));
                        }
                        if let Some(tx) = self.inner.gates.hung_cancel_fired.lock().unwrap().take()
                        {
                            let _ = responder
                                .cancel_handle()
                                .on_cancel(SignalFrame::from_tx(tx));
                        }
                        if let Some(tx) = self.inner.gates.hung_stream_open.lock().unwrap().take() {
                            let _ = tx.send(());
                        }
                        // A test that wants the stream's sender takes it; otherwise it stays hung.
                        if let Some(tx) = self.inner.gates.parked_sender.lock().unwrap().take() {
                            let _ = tx.send(sender);
                        } else {
                            std::mem::forget(sender);
                        }
                        Ok(())
                    }
                    "/parked" => {
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open parked stream");
                        if let Some(tx) = self.inner.gates.parked_sender.lock().unwrap().take() {
                            let _ = tx.send(sender);
                        }
                        Ok(())
                    }
                    _ => {
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open server stream");
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"chunk-1:")));
                        if let Some(tx) =
                            self.inner.gates.server_stream_sender.lock().unwrap().take()
                        {
                            let _ = tx.send(sender);
                        } else {
                            let _ = sender
                                .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")));
                            let mut trailers = HeaderList::new();
                            trailers.push(
                                HeaderName::from_bytes(b"x-done").unwrap(),
                                HeaderValue::from_bytes(b"yes").unwrap(),
                            );
                            let _ = sender.send_trailers(trailers);
                        }
                        Ok(())
                    }
                }
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamOpen { head }) => {
                match head_path(head) {
                    "/bidi-unary" => {
                        self.inner
                            .bidi_unary
                            .lock()
                            .unwrap()
                            .insert(token, Vec::new());
                        return Ok(());
                    }
                    "/bidi-unary-early" | "/bidi-limit-done" => {
                        responder
                            .respond(
                                ResponseHead::new(200),
                                PieceChain::single(Piece::from_static(b"bidi-early-unary")),
                            )
                            .expect("early respond on Bidi");
                        return Ok(());
                    }
                    "/async-drop-bidi" => {
                        let detached = responder.take().expect("detach async-drop-bidi");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        return Ok(());
                    }
                    "/async-error-bidi" => {
                        let detached = responder.take().expect("detach async-error-bidi");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::SendError {
                                status: 422,
                                body: b"async-bidi-422",
                            },
                        );
                        return Ok(());
                    }
                    _ => {}
                }
                let sender = responder
                    .open_stream(ResponseHead::new(200))
                    .expect("open bidi stream");
                match head_path(head) {
                    "/bidi-reset" => {
                        let _ = sender.reset(ProtocolError::Canceled);
                    }
                    "/bidi-early-done" => {
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"early-ok")));
                        let _ = sender.complete();
                    }
                    _ => {
                        self.inner
                            .bidi_senders
                            .lock()
                            .unwrap()
                            .insert(token, sender);
                    }
                }
                Ok(())
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamData { pieces, end_stream }) => {
                let unary_done = {
                    let mut map = self.inner.bidi_unary.lock().unwrap();
                    if let Some(buf) = map.get_mut(&token) {
                        buf.extend_from_slice(&chain_to_vec(pieces));
                        if *end_stream {
                            map.remove(&token)
                        } else {
                            return Ok(());
                        }
                    } else {
                        None
                    }
                };
                if let Some(buf) = unary_done {
                    let mut out = b"bidi-unary:".to_vec();
                    out.extend_from_slice(&buf);
                    let _ = responder.respond(ResponseHead::new(200), piece_from_vec(out));
                    return Ok(());
                }
                let payload = chain_to_vec(pieces);
                if !payload.is_empty() {
                    let mut out = Vec::with_capacity(5 + payload.len());
                    out.extend_from_slice(b"echo:");
                    out.extend_from_slice(&payload);
                    if let Some(sender) = self.inner.bidi_senders.lock().unwrap().get(&token) {
                        let _ = sender.send_pieces(piece_from_vec(out));
                    }
                }
                if *end_stream
                    && let Some(sender) = self.inner.bidi_senders.lock().unwrap().remove(&token)
                {
                    let _ = sender.complete();
                }
                Ok(())
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamTrailers { .. }) => {
                if let Some(buf) = self.inner.bidi_unary.lock().unwrap().remove(&token) {
                    let mut out = b"bidi-unary:".to_vec();
                    out.extend_from_slice(&buf);
                    let _ = responder.respond(ResponseHead::new(200), piece_from_vec(out));
                    return Ok(());
                }
                if let Some(sender) = self.inner.bidi_senders.lock().unwrap().remove(&token) {
                    let _ = sender.complete();
                }
                Ok(())
            }
            (_, ServerInbound::StreamAborted { reason }) => {
                #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
                if let Some(tx) = self.inner.gates.aborted.lock().unwrap().take() {
                    let _ = tx.send(AbortedNotice {
                        reason: *reason,
                        canceled: responder.is_canceled(),
                    });
                }
                #[cfg(not(any(feature = "tls", feature = "http2", feature = "http3")))]
                let _ = reason;
                self.inner.client_streams.lock().unwrap().remove(&token);
                self.inner.bidi_senders.lock().unwrap().remove(&token);
                self.inner.bidi_unary.lock().unwrap().remove(&token);
                Ok(())
            }
            _ => Ok(()),
        }
    }
}
