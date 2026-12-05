use std::num::{NonZeroU32, NonZeroUsize};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use euhedral_core::frames::{BenchmarkFrame, Failure, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{
    AbstractExecutor, FrameSink, LatticeReceiver, LatticeSource, LatticeTerminal,
};
use euhedral_core::impls::{DefaultExecutor, FrameManager};
use euhedral_data_structures::queues::{MpscQueue, PointerMpscQueue};

use crate::error::{ProtocolError, RefuseReason, ServerErrorOrigin, StreamClientError};
use crate::message::{HeaderList, HeaderValue, KnownHeader, Method, RequestHead, ResponseHead};
use crate::piece::{Piece, PieceChain};

use super::{
    CancelHandle, ClientStreamHandle, CommunicationMethod, ControlEvent, DrainHandle, HttpFrame,
    HttpFrameDispatch, HttpService, OutboundCmd, RouteDecision, ServerInbound, ServerResponder,
    ShardWake, StreamCredit, StreamSourceHandle, StreamToken, checkout_http_frame,
    checkout_http_frame_reuse_headers,
};

#[derive(Debug, Default)]
struct CountingWake {
    wakes: AtomicUsize,
}

impl ShardWake for CountingWake {
    fn wake(&self) {
        self.wakes.fetch_add(1, Ordering::AcqRel);
    }
}

struct RecordingSink {
    frames: PointerMpscQueue<FrameBox>,
    count: AtomicUsize,
}

impl RecordingSink {
    fn new(cap: usize) -> Arc<Self> {
        Arc::new(Self {
            frames: PointerMpscQueue::bounded(cap),
            count: AtomicUsize::new(0),
        })
    }
}

impl FrameSink for RecordingSink {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.frames.producer().offer(frame)?;
        self.count.fetch_add(1, Ordering::AcqRel);
        Ok(())
    }
}

#[derive(Clone, Debug)]
enum TestBehavior {
    RespondOk,
    NoResponse,
    FailFrame,
}

impl HttpService for TestBehavior {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        match self {
            Self::RespondOk => {
                responder
                    .respond(
                        ResponseHead::new(200),
                        PieceChain::single(Piece::from_static(b"ok")),
                    )
                    .expect("outbound queue has space");
                Ok(())
            }
            Self::NoResponse => Ok(()),
            Self::FailFrame => Err(FrameError::failed("handler boom")),
        }
    }
}

fn make_responder(
    token: StreamToken,
    method: CommunicationMethod,
    outbound: &MpscQueue<OutboundCmd>,
    control: &MpscQueue<ControlEvent>,
    wake: Option<Arc<dyn ShardWake>>,
    kill: Arc<AtomicBool>,
) -> ServerResponder {
    let cancel = CancelHandle::with_control(token, kill, None, wake.clone(), None);
    let drain_h = DrainHandle::new(Arc::new(AtomicBool::new(false)), None);
    ServerResponder::new(
        token,
        method,
        outbound.producer(),
        control.producer(),
        wake,
        cancel,
        drain_h,
        ServerResponder::new_shared_state(),
    )
}

#[test]
fn communication_method_and_stream_token_round_trip() {
    for raw in 0..=3u8 {
        let m = CommunicationMethod::from_u8(raw).expect("valid discriminant");
        assert_eq!(m as u8, raw);
    }
    assert_eq!(CommunicationMethod::from_u8(4), None);
    assert!(CommunicationMethod::SingleResponse.auto_completes_on_respond());
    assert!(CommunicationMethod::ClientStream.auto_completes_on_respond());
    assert!(!CommunicationMethod::ServerStream.auto_completes_on_respond());
    assert!(!CommunicationMethod::Bidi.auto_completes_on_respond());
    assert!(CommunicationMethod::ServerStream.is_server_streaming());
    assert!(CommunicationMethod::Bidi.is_server_streaming());
    assert!(CommunicationMethod::ClientStream.is_client_streaming());
    assert!(CommunicationMethod::Bidi.is_client_streaming());

    let token = StreamToken::new(0x1234_5678, 0x9abc_def0);
    assert_eq!(token.conn_slot(), 0x1234_5678);
    assert_eq!(token.stream_gen_id(), 0x9abc_def0);
    assert_eq!(StreamToken::from_u64(token.as_u64()), token);
}

#[test]
fn frame_manager_checkout_resets_header_so_unordered_never_sticks() {
    let mut manager = FrameManager::<(), HttpFrame<TestBehavior>>::with_capacity(4).unwrap();
    let outbound = MpscQueue::<OutboundCmd>::bounded(8);
    let mut out_rx = outbound.consumer();
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
    let token = StreamToken::new(1, 1);

    // 1. Ordered checkout.
    let kill1 = Arc::new(AtomicBool::new(false));
    let r1 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        kill1.clone(),
    );
    let f1 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::RespondOk,
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 0xAA,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: Some(kill1),
            rng_seed: 1,
            inbound: ServerInbound::Empty,
            responder: r1,
            credit: None,
        },
    );
    assert!(f1.header().is_ordered());
    assert_eq!(f1.header().id_hash(), 0xAA);
    assert_eq!(f1.header().routing_hash(), 0xAA);
    DefaultExecutor::new().run(f1.into_box());
    assert!(out_rx.poll().is_some());

    // 2. Re-checkout same pooled frame as UNORDERED (different stream hash).
    let kill2 = Arc::new(AtomicBool::new(false));
    let r2 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        kill2.clone(),
    );
    let f2 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::RespondOk,
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 0xBB,
            ordered: false,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: Some(kill2),
            rng_seed: 42,
            inbound: ServerInbound::Empty,
            responder: r2,
            credit: None,
        },
    );
    assert!(!f2.header().is_ordered());
    assert_eq!(f2.header().id_hash(), 0xBB);
    assert_ne!(f2.header().routing_hash(), 0xBB);
    DefaultExecutor::new().run(f2.into_box());
    assert!(out_rx.poll().is_some());

    // 3. Re-checkout same pooled frame as ORDERED again: unordered MUST NOT stick!
    let kill3 = Arc::new(AtomicBool::new(false));
    let r3 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        kill3.clone(),
    );
    let f3 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::RespondOk,
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 0xCC,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: Some(kill3),
            rng_seed: 99,
            inbound: ServerInbound::Empty,
            responder: r3,
            credit: None,
        },
    );
    assert!(
        f3.header().is_ordered(),
        "ordered checkout after unordered reuse must be ordered"
    );
    assert_eq!(f3.header().id_hash(), 0xCC);
    assert_eq!(f3.header().routing_hash(), 0xCC);
    assert!(f3.header().is_alive());
    DefaultExecutor::new().run(f3.into_box());
}

#[test]
fn http_frame_lifecycle_auto_500_error_path_credit_wakeup_and_header_reuse() {
    let mut manager = FrameManager::<(), HttpFrame<TestBehavior>>::with_capacity(4).unwrap();
    let outbound = MpscQueue::<OutboundCmd>::bounded(8);
    let mut out_rx = outbound.consumer();
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
    let mut ctrl_rx = control.consumer();
    let wake = Arc::new(CountingWake::default());
    let token = StreamToken::new(2, 7);
    let credit = Arc::new(StreamCredit::new(
        token,
        NonZeroU32::new(100).unwrap(),
        control.producer(),
        Some(wake.clone()),
    ));

    // 1. Terminal SingleResponse that does NOT respond -> auto-emits ResponderDropped 500
    //    onto non-refusable ControlInbox and credits 60 bytes (below threshold 100 -> no credit wakeup yet).
    let r1 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        Some(wake.clone()),
        Arc::new(AtomicBool::new(false)),
    );
    let mut req_head = RequestHead::new(Method::Get, Piece::from_static(b"/test"));
    req_head.headers = HeaderList::with_capacity(16);
    req_head
        .headers
        .push(KnownHeader::Host, HeaderValue::from_static("a").unwrap());
    let f1 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::NoResponse,
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 1,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 60,
            kill_switch: None,
            rng_seed: 1,
            inbound: ServerInbound::Request {
                head: req_head,
                body: PieceChain::single(Piece::from_static(b"payload")),
                trailers: None,
            },
            responder: r1,
            credit: Some(credit.clone()),
        },
    );
    DefaultExecutor::new().run(f1.into_box());

    assert!(out_rx.poll().is_none());
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::FailFromFrame {
            token,
            origin: ServerErrorOrigin::ResponderDropped,
        })
    );
    assert_eq!(credit.pending_bytes(), 60);
    assert!(ctrl_rx.poll().is_none());

    // 2. Next checkout reuses warm HeaderList capacity (>= 16) and runs FailFrame ->
    //    do_finally_with_error emits HandlerFailed and credits 50 more bytes (110 >= 100 -> wakeup!).
    let r2 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        Some(wake.clone()),
        Arc::new(AtomicBool::new(false)),
    );
    let mut reused_cap = 0usize;
    let f2 = checkout_http_frame_reuse_headers(
        &mut manager,
        TestBehavior::FailFrame,
        CommunicationMethod::SingleResponse,
        token,
        2,
        true,
        true,
        50,
        None,
        2,
        r2,
        Some(credit.clone()),
        |headers| {
            reused_cap = headers.capacity();
            assert!(headers.is_empty());
            let mut h = RequestHead::new(Method::Post, Piece::from_static(b"/fail"));
            h.headers = headers;
            ServerInbound::StreamOpen { head: h }
        },
    );
    assert!(
        reused_cap >= 16,
        "recycled frame must preserve HeaderList Vec capacity, got {reused_cap}"
    );
    DefaultExecutor::new().run(f2.into_box());

    assert!(out_rx.poll().is_none());
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::FailFromFrame {
            token,
            origin: ServerErrorOrigin::HandlerFailed,
        })
    );
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::StreamCreditReplenished { token })
    );
    // Additional credit while credit_queued is true coalesces (no duplicate ControlEvent).
    credit.credit(200);
    assert!(ctrl_rx.poll().is_none());
    assert_eq!(credit.take_recycled_bytes(), 310);
    // After draining, crossing threshold enqueues again.
    credit.credit(100);
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::StreamCreditReplenished { token })
    );

    // 3. Dead frame (kill_switch set) running do_finally must NOT emit auto-500.
    let dead_kill = Arc::new(AtomicBool::new(true));
    let r3 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        dead_kill.clone(),
    );
    let f3 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::NoResponse,
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 3,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: Some(dead_kill),
            rng_seed: 3,
            inbound: ServerInbound::Empty,
            responder: r3,
            credit: None,
        },
    );
    DefaultExecutor::new().run(f3.into_box());
    assert!(
        out_rx.poll().is_none() && ctrl_rx.poll().is_none(),
        "dead frame do_finally must not emit auto-500"
    );
}

#[test]
fn bounded_outbound_refusal_returns_payload_untouched_and_allows_retry() {
    let outbound = MpscQueue::<OutboundCmd>::bounded(1);
    let mut out_rx = outbound.consumer();
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
    let token = StreamToken::new(3, 9);

    // Fill the 1-slot bounded outbound queue.
    let mut r_fill = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    r_fill
        .respond(ResponseHead::new(200), PieceChain::empty())
        .expect("first slot fits");

    // Second responder's respond() is refused with QueueFull, returning (head, body) untouched.
    let mut r2 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    let body = PieceChain::single(Piece::from_static(b"precious"));
    let err = r2
        .respond(ResponseHead::new(201), body.clone())
        .expect_err("queue is full");
    assert_eq!(err.reason, RefuseReason::QueueFull);
    let (ret_head, ret_body) = err.into_payload();
    assert_eq!(ret_head.status, 201);
    assert_eq!(ret_body, body);
    assert!(
        !r2.has_responded(),
        "refused respond must revert state to Pending"
    );

    // Drain the slot -> retry succeeds!
    let _ = out_rx.poll();
    r2.respond(ret_head, ret_body)
        .expect("retry succeeds once queue drains");
    assert!(r2.has_responded());

    // ClientStreamHandle send_pieces and send_trailers refusal returns payload untouched.
    let client_cancel = CancelHandle::new(Arc::new(AtomicBool::new(false)));
    let handle = ClientStreamHandle::new(token, outbound.producer(), client_cancel, None);
    let p_err = handle
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk")))
        .expect_err("queue is full");
    assert_eq!(p_err.reason, RefuseReason::QueueFull);
    assert_eq!(p_err.into_payload().len_bytes(), 5);

    let mut trailers = HeaderList::new();
    trailers.push(
        KnownHeader::Etag,
        HeaderValue::from_static("\"v1\"").unwrap(),
    );
    let t_err = handle
        .send_trailers(trailers.clone())
        .expect_err("queue is full");
    assert_eq!(t_err.reason, RefuseReason::QueueFull);
    assert_eq!(t_err.into_payload(), trailers);

    // ClientStreamHandle::complete returns self untouched on QueueFull and succeeds on retry.
    let c_err = handle.complete().expect_err("queue is full");
    assert_eq!(c_err.reason, RefuseReason::QueueFull);
    let handle = c_err.into_payload();

    // Drain and verify cancel_handle() remains usable AFTER complete(self).
    let _ = out_rx.poll();
    let cancel_copy = handle.cancel_handle();
    handle.complete().expect("complete succeeds on retry");
    assert!(!cancel_copy.is_canceled());
    cancel_copy.cancel();
    assert!(cancel_copy.is_canceled());
    assert!(matches!(out_rx.poll(), Some(OutboundCmd::Complete { .. })));

    // ServerStreamSender open_stream + complete/reset refusal returns self untouched.
    let mut r_stream = make_responder(
        token,
        CommunicationMethod::ServerStream,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    let sender = r_stream
        .open_stream(ResponseHead::new(200))
        .expect("open_stream succeeds");
    // Outbound queue is still full with OpenStream (capacity 1): complete() and reset() must
    // both return Refused(QueueFull, self) without altering sender state.
    let s_comp_err = sender.complete().expect_err("queue is full");
    assert_eq!(s_comp_err.reason, RefuseReason::QueueFull);
    let sender = s_comp_err.into_payload();
    let s_rst_err = sender
        .reset(ProtocolError::InternalError)
        .expect_err("queue is full");
    assert_eq!(s_rst_err.reason, RefuseReason::QueueFull);
    let sender = s_rst_err.into_payload();

    assert!(matches!(
        out_rx.poll(),
        Some(OutboundCmd::OpenStream { .. })
    ));
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"part1")))
        .expect("send_pieces succeeds");
    assert!(matches!(
        out_rx.poll(),
        Some(OutboundCmd::SendPieces { .. })
    ));
    sender
        .reset(ProtocolError::InternalError)
        .expect("reset succeeds on retry");
    assert!(matches!(
        out_rx.poll(),
        Some(OutboundCmd::Reset {
            error: ProtocolError::InternalError,
            ..
        })
    ));

    // ClientStreamHandle::error returns self untouched without tripping cancel on QueueFull.
    let mut r_fill2 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    r_fill2
        .respond(ResponseHead::new(200), PieceChain::empty())
        .expect("fill 1-slot queue");

    let client_cancel2 = CancelHandle::new(Arc::new(AtomicBool::new(false)));
    let handle2 = ClientStreamHandle::new(token, outbound.producer(), client_cancel2, None);
    let cancel_copy2 = handle2.cancel_handle();
    let e_err = handle2
        .error(StreamClientError::Internal)
        .expect_err("queue is full");
    assert_eq!(e_err.reason, RefuseReason::QueueFull);
    assert!(
        !cancel_copy2.is_canceled(),
        "refused ClientStreamHandle::error must not trip kill_switch"
    );
    let handle2 = e_err.into_payload();
    let _ = out_rx.poll();
    handle2
        .error(StreamClientError::Internal)
        .expect("error succeeds on retry");
    assert!(cancel_copy2.is_canceled());
    assert!(matches!(
        out_rx.poll(),
        Some(OutboundCmd::Reset {
            error: ProtocolError::InternalError,
            ..
        })
    ));
}

#[test]
fn fail_from_frame_delivers_via_control_inbox_even_when_outbound_is_full() {
    let mut manager = FrameManager::<(), HttpFrame<TestBehavior>>::with_capacity(2).unwrap();
    let outbound = MpscQueue::<OutboundCmd>::bounded(1);
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
    let mut ctrl_rx = control.consumer();
    let wake = Arc::new(CountingWake::default());
    let token = StreamToken::new(9, 4);

    // Fill the 1-slot bounded outbound queue completely so no OutboundCmd can fit.
    let mut filler = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    filler
        .respond(ResponseHead::new(200), PieceChain::empty())
        .expect("fill outbound");

    // 1. Auto-500 on ResponderDropped must still enqueue into non-refusable ControlInbox.
    let r1 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        Some(wake.clone()),
        Arc::new(AtomicBool::new(false)),
    );
    let f1 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::NoResponse,
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 1,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: None,
            rng_seed: 1,
            inbound: ServerInbound::Empty,
            responder: r1,
            credit: None,
        },
    );
    DefaultExecutor::new().run(f1.into_box());

    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::FailFromFrame {
            token,
            origin: ServerErrorOrigin::ResponderDropped,
        })
    );
    assert_eq!(wake.wakes.load(Ordering::Acquire), 1);

    // 2. HandlerFailed via do_finally_with_error must also bypass full outbound queue.
    let r2 = make_responder(
        token,
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        Some(wake.clone()),
        Arc::new(AtomicBool::new(false)),
    );
    let f2 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::FailFrame,
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 2,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: None,
            rng_seed: 2,
            inbound: ServerInbound::Empty,
            responder: r2,
            credit: None,
        },
    );
    DefaultExecutor::new().run(f2.into_box());

    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::FailFromFrame {
            token,
            origin: ServerErrorOrigin::HandlerFailed,
        })
    );
    assert_eq!(wake.wakes.load(Ordering::Acquire), 2);
}

#[test]
fn on_cancel_and_on_drain_fire_once_before_or_after_registration() {
    let sink = RecordingSink::new(8);
    let kill = Arc::new(AtomicBool::new(false));
    let drain = Arc::new(AtomicBool::new(false));
    let cancel =
        CancelHandle::with_control(StreamToken::new(1, 2), kill, None, None, Some(sink.clone()));
    let drain_h = DrainHandle::new(drain, Some(sink.clone()));

    // Register before trigger.
    cancel
        .on_cancel(BenchmarkFrame::new(10, None).into_box())
        .expect("registered");
    drain_h
        .on_drain(BenchmarkFrame::new(20, None).into_box())
        .expect("registered");
    assert_eq!(sink.count.load(Ordering::Acquire), 0);

    // Replacing before trigger keeps only the latest frame (bounded(1) slot).
    cancel
        .on_cancel(BenchmarkFrame::new(11, None).into_box())
        .expect("replaced");

    // Drain does NOT trigger cancel.
    drain_h.trigger_drain();
    assert!(drain_h.is_draining());
    assert!(!cancel.is_canceled());
    assert_eq!(sink.count.load(Ordering::Acquire), 1);

    // Second drain is idempotent.
    drain_h.trigger_drain();
    assert_eq!(sink.count.load(Ordering::Acquire), 1);

    // Cancel fires only the replacement frame (id 11), never the replaced frame (id 10).
    cancel.cancel();
    assert!(cancel.is_canceled());
    assert_eq!(sink.count.load(Ordering::Acquire), 2);
    let mut sink_rx = sink.frames.consumer();
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 20);
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 11);
    assert!(sink_rx.poll().is_none());

    // Registering after cancel fires immediately.
    cancel
        .on_cancel(BenchmarkFrame::new(30, None).into_box())
        .expect("immediate dispatch");
    assert_eq!(sink.count.load(Ordering::Acquire), 3);

    // Sink refusal on full FrameSink returns Err(frame) instead of silently dropping it.
    let full_sink = RecordingSink::new(1);
    full_sink
        .offer(BenchmarkFrame::new(99, None).into_box())
        .expect("fill 1-slot sink");
    let full_cancel = CancelHandle::with_control(
        StreamToken::new(1, 3),
        Arc::new(AtomicBool::new(true)),
        None,
        None,
        Some(full_sink),
    );
    let refused = full_cancel
        .on_cancel(BenchmarkFrame::new(40, None).into_box())
        .expect_err("full sink must return frame untouched");
    assert_eq!(refused.header().id_hash(), 40);
}

struct RecordingReceiver {
    pushed: PointerMpscQueue<FrameBox>,
    completed: AtomicUsize,
}

impl RecordingReceiver {
    fn new(cap: usize) -> Arc<Self> {
        Arc::new(Self {
            pushed: PointerMpscQueue::bounded(cap),
            completed: AtomicUsize::new(0),
        })
    }
}

impl LatticeTerminal for RecordingReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for RecordingReceiver {
    fn push(&self, frame: FrameBox) {
        let _ = self.pushed.producer().offer(frame);
    }

    fn on_complete(&self) {
        self.completed.fetch_add(1, Ordering::AcqRel);
    }

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn stream_source_handle_implements_lattice_source_demand_pull_and_complete() {
    let wake = Arc::new(CountingWake::default());
    let source = StreamSourceHandle::new(
        StreamToken::new(4, 1),
        NonZeroUsize::new(2).unwrap(),
        None,
        Some(wake.clone()),
    );
    let receiver = RecordingReceiver::new(8);
    let mut rx_consumer = receiver.pushed.consumer();

    source.clone().add_downstream(receiver.clone());

    // Enqueue 2 frames; 3rd is refused untouched because capacity is 2.
    source
        .enqueue(BenchmarkFrame::new(101, None).into_box())
        .expect("slot 1");
    source
        .enqueue(BenchmarkFrame::new(102, None).into_box())
        .expect("slot 2");
    let refused = source
        .enqueue(BenchmarkFrame::new(103, None).into_box())
        .expect_err("queue full");
    assert_eq!(refused.header().id_hash(), 103);

    // Synchronous pull stops before id 102, leaving 102 in the source.
    let mut pulled_ids = Vec::new();
    let n = source.pull(
        &mut |f| pulled_ids.push(f.header().id_hash()),
        &mut |f| f.header().id_hash() == 102,
        10,
    );
    assert_eq!(n, 1);
    assert_eq!(pulled_ids, vec![101]);
    assert_eq!(source.banked_demand(), 0, "pull must never bank demand");
    assert_eq!(
        wake.wakes.load(Ordering::Acquire),
        1,
        "pull freeing queue capacity wakes producer"
    );

    // request(3) delivers the remaining ready frame (102), banks 2 demand, and wakes shard once.
    source.request(3);
    let pushed = rx_consumer.poll().expect("frame 102 pushed");
    assert_eq!(pushed.header().id_hash(), 102);
    assert!(rx_consumer.poll().is_none());
    assert_eq!(source.banked_demand(), 2);
    assert_eq!(wake.wakes.load(Ordering::Acquire), 2);

    // Enqueue while demand (2) is already banked delivers immediately without stranding!
    source
        .enqueue(BenchmarkFrame::new(105, None).into_box())
        .expect("delivers against banked demand 1");
    source
        .enqueue(BenchmarkFrame::new(106, None).into_box())
        .expect("delivers against banked demand 2");
    assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 105);
    assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 106);
    assert!(rx_consumer.poll().is_none());
    assert_eq!(source.banked_demand(), 0);

    // Complete delivers on_complete exactly once and refuses further enqueues.
    source.complete();
    source.complete();
    assert!(source.is_complete());
    assert_eq!(receiver.completed.load(Ordering::Acquire), 1);
    assert!(
        source
            .enqueue(BenchmarkFrame::new(104, None).into_box())
            .is_err()
    );
}

#[test]
fn stream_source_handle_finish_drains_queued_frames_before_completing() {
    let wake = Arc::new(CountingWake::default());
    let source = StreamSourceHandle::new(
        StreamToken::new(7, 2),
        NonZeroUsize::new(3).unwrap(),
        None,
        Some(wake.clone()),
    );
    // Enqueue 3 frames and mark producer finished BEFORE downstream attaches or demands!
    source
        .enqueue(BenchmarkFrame::new(201, None).into_box())
        .expect("slot 1");
    source
        .enqueue(BenchmarkFrame::new(202, None).into_box())
        .expect("slot 2");
    source
        .enqueue(BenchmarkFrame::new(203, None).into_box())
        .expect("slot 3");
    assert!(source.is_full());
    source.finish();
    assert!(source.is_finished());
    assert!(
        !source.is_complete(),
        "finish must not mark downstream complete while queued frames remain"
    );
    assert!(
        source
            .enqueue(BenchmarkFrame::new(204, None).into_box())
            .is_err(),
        "enqueue after finish must refuse untouched"
    );

    let receiver = RecordingReceiver::new(8);
    let mut rx_consumer = receiver.pushed.consumer();
    source.clone().add_downstream(receiver.clone());
    assert_eq!(receiver.completed.load(Ordering::Acquire), 0);

    // Demand 2 frames: delivers 201 and 202, still NOT complete because 203 remains.
    source.request(2);
    assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 201);
    assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 202);
    assert!(rx_consumer.poll().is_none());
    assert!(!source.is_complete());
    assert_eq!(receiver.completed.load(Ordering::Acquire), 0);

    // Demand final frame: delivers 203 and triggers on_complete exactly once!
    source.request(1);
    assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 203);
    assert!(rx_consumer.poll().is_none());
    assert!(source.is_complete());
    assert_eq!(receiver.completed.load(Ordering::Acquire), 1);
}

#[test]
fn stream_source_handle_enqueue_final_handles_full_queue_and_drains_cleanly() {
    let source = StreamSourceHandle::new(
        StreamToken::new(8, 3),
        NonZeroUsize::new(1).unwrap(),
        None,
        None,
    );
    source
        .enqueue(BenchmarkFrame::new(301, None).into_box())
        .expect("slot 1");
    // Full queue: enqueue_final returns frame untouched and leaves source unfinished.
    let refused = source
        .enqueue_final(BenchmarkFrame::new(302, None).into_box())
        .expect_err("queue full");
    assert_eq!(refused.header().id_hash(), 302);
    assert!(!source.is_finished());
    assert!(!source.is_complete());

    // Pull frees the slot; enqueue_final now succeeds and marks finished.
    let mut pulled = Vec::new();
    assert_eq!(
        source.pull(
            &mut |f| pulled.push(f.header().id_hash()),
            &mut |_| false,
            1
        ),
        1
    );
    assert_eq!(pulled, vec![301]);
    source.enqueue_final(refused).expect("final slot");
    assert!(source.is_finished());
    assert!(!source.is_complete());

    // Final pull drains 302 and transitions is_complete() to true.
    assert_eq!(
        source.pull(
            &mut |f| pulled.push(f.header().id_hash()),
            &mut |_| false,
            1
        ),
        1
    );
    assert_eq!(pulled, vec![301, 302]);
    assert!(source.is_complete());
}
