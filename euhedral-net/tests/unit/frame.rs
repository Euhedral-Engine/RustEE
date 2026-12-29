use std::hint;
use std::num::{NonZeroU32, NonZeroUsize};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_core::frames::{
    BenchmarkFrame, Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame,
};
use euhedral_core::generics::{
    AbstractExecutor, FrameSink, LatticeReceiver, LatticeSource, LatticeTerminal,
};
use euhedral_core::impls::{DefaultExecutor, FrameManager};
use euhedral_data_structures::queues::{MpscQueue, PointerMpscQueue};

use crate::conn_info::{ConnInfoError, ConnInfoLink};
use crate::error::{
    ProtocolError, RefuseReason, ServerErrorOrigin, StreamAbortReason, StreamClientError,
};
use crate::message::{HeaderList, HeaderValue, KnownHeader, Method, RequestHead, ResponseHead};
use crate::piece::{Piece, PieceChain};

use super::{
    CancelHandle, ClientStreamHandle, CommunicationMethod, ControlEvent, DetachedResponder,
    DrainHandle, FrameNotifySlot, HttpFrame, HttpFrameDispatch, HttpService, OutboundCmd,
    PeerEofHandle, PendingByteBudget, RESPONDER_DETACHED, RESPONDER_FAILED, RESPONDER_PENDING,
    RESPONDER_SENDING, ReserveOutcome, RouteDecision, ServerInbound, ServerResponder, ShardWake,
    StreamCredit, StreamSourceHandle, StreamToken, StreamTxBudget, checkout_http_frame,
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
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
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
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let (control, control_producer, mut ctrl_rx) =
        MpscQueue::<ControlEvent>::with_pool_and_handles(8, 2);
    let wake = Arc::new(CountingWake::default());
    let token = StreamToken::new(2, 7);
    let credit = Arc::new(StreamCredit::new(
        token,
        NonZeroU32::new(100).unwrap(),
        control_producer,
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
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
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
    let Some(mut ctrl_rx) = control.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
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
fn repeated_client_cancel_queues_one_reset() {
    let (_, outbound_producer, mut out_rx) = MpscQueue::<OutboundCmd>::with_pool_and_handles(8, 2);
    let token = StreamToken::new(3, 9);
    let cancel = CancelHandle::new(Arc::new(AtomicBool::new(false)));
    let handle = ClientStreamHandle::new(token, outbound_producer, cancel.clone(), None);

    handle.cancel();
    handle.cancel();
    handle.cancel();

    assert!(cancel.is_canceled());
    assert!(matches!(
        out_rx.poll(),
        Some(OutboundCmd::Reset {
            error: ProtocolError::Canceled,
            ..
        })
    ));
    assert!(
        out_rx.poll().is_none(),
        "a second cancel queued another reset"
    );
}

#[test]
fn client_on_writable_fires_when_the_connection_releases_bytes() {
    let outbound = MpscQueue::<OutboundCmd>::with_pool(8, 2);
    let sink = RecordingSink::new(8);
    let sink_dyn: Arc<dyn FrameSink> = sink.clone();
    let budget = Arc::new(PendingByteBudget::new(8, Some(sink_dyn)));
    let cancel = CancelHandle::new(Arc::new(AtomicBool::new(false)));
    let handle = ClientStreamHandle::with_byte_budget(
        StreamToken::new(4, 1),
        outbound.producer(),
        cancel,
        None,
        Arc::clone(&budget),
    );

    handle
        .send_pieces(PieceChain::single(Piece::from_static(b"12345678")))
        .expect("fills the budget");
    let refused = handle
        .send_pieces(PieceChain::single(Piece::from_static(b"9")))
        .expect_err("budget is full");
    assert_eq!(refused.reason, RefuseReason::QueueFull);

    handle
        .on_writable(4, BenchmarkFrame::new(1, None).into_box())
        .expect("parked while the budget is full");
    assert_eq!(sink.count.load(Ordering::Acquire), 0, "woke while full");

    budget.release(2);
    assert_eq!(
        sink.count.load(Ordering::Acquire),
        0,
        "woke below the threshold"
    );
    budget.release(2);
    assert_eq!(
        sink.count.load(Ordering::Acquire),
        1,
        "the connection's release never woke the sender"
    );
}

#[test]
fn conn_info_of_a_call_is_shared_by_every_connection_that_runs_it() {
    let outbound = MpscQueue::<OutboundCmd>::with_pool(8, 2);
    let wake: Arc<dyn ShardWake> = Arc::new(CountingWake::default());
    let link = ConnInfoLink::for_call();
    let handle = ClientStreamHandle::new(
        StreamToken::new(5, 1),
        outbound.producer(),
        CancelHandle::new(Arc::new(AtomicBool::new(false))),
        Some(wake),
    )
    .with_conn_info_link(Some(Arc::clone(&link)));
    let info = handle.conn_info().expect("a TCP-capable call has a handle");

    assert_eq!(info.request(), Err(ConnInfoError::NotConnected));
    link.place();
    assert_eq!(info.request(), Ok(()));
    assert!(link.cell().is_requested());
    // A retry places the call on a second connection: the same handle still reads the same cell.
    link.place();
    assert_eq!(info.request(), Ok(()));

    let h3_only = ClientStreamHandle::new(
        StreamToken::new(6, 1),
        outbound.producer(),
        CancelHandle::new(Arc::new(AtomicBool::new(false))),
        None,
    )
    .with_conn_info_link(None);
    assert!(h3_only.conn_info().is_none());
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
    let Some(mut sink_rx) = sink.frames.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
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
    let Some(mut rx_consumer) = receiver.pushed.try_consumer() else {
        panic!("expected the test consumer to be available");
    };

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
    let Some(mut rx_consumer) = receiver.pushed.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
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

#[test]
fn respond_marks_end_stream_true_across_all_communication_methods() {
    let outbound = MpscQueue::<OutboundCmd>::bounded(8);
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);

    for (idx, method) in [
        CommunicationMethod::SingleResponse,
        CommunicationMethod::ClientStream,
        CommunicationMethod::ServerStream,
        CommunicationMethod::Bidi,
    ]
    .into_iter()
    .enumerate()
    {
        let token = StreamToken::new(10, idx as u32);
        let mut responder = make_responder(
            token,
            method,
            &outbound,
            &control,
            None,
            Arc::new(AtomicBool::new(false)),
        );
        responder
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"unary")),
            )
            .expect("respond succeeds");

        match out_rx.poll() {
            Some(OutboundCmd::Respond {
                token: got_tok,
                head,
                body,
                end_stream,
            }) => {
                assert_eq!(got_tok, token);
                assert_eq!(head.status, 200);
                assert_eq!(body.len_bytes(), 5);
                assert!(
                    end_stream,
                    "respond must set end_stream = true for {method:?}"
                );
            }
            other => panic!("expected Respond for {method:?}, got {other:?}"),
        }

        let token_det = StreamToken::new(11, idx as u32);
        let mut r_det = make_responder(
            token_det,
            method,
            &outbound,
            &control,
            None,
            Arc::new(AtomicBool::new(false)),
        );
        let mut detached = r_det.take().expect("detach succeeds");
        detached
            .respond(
                ResponseHead::new(422),
                PieceChain::single(Piece::from_static(b"invalid")),
            )
            .expect("detached respond succeeds");

        match out_rx.poll() {
            Some(OutboundCmd::Respond {
                token: got_tok,
                head,
                body,
                end_stream,
            }) => {
                assert_eq!(got_tok, token_det);
                assert_eq!(head.status, 422);
                assert_eq!(body.len_bytes(), 7);
                assert!(
                    end_stream,
                    "detached respond must set end_stream = true for {method:?}"
                );
            }
            other => panic!("expected detached Respond for {method:?}, got {other:?}"),
        }
    }
}

#[derive(Clone)]
struct DetachingService {
    handoff: Arc<MpscQueue<DetachedResponder>>,
}

impl HttpService for DetachingService {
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
        let detached = responder.take().expect("first take succeeds");
        assert!(responder.take().is_none(), "second take must return None");
        assert!(responder.is_detached());
        assert!(!responder.has_responded());
        self.handoff
            .producer()
            .offer(detached)
            .expect("handoff queue has space");
        Ok(())
    }
}

struct AsyncReplyFrame {
    detached: DetachedResponder,
    action: AsyncReplyAction,
}

enum AsyncReplyAction {
    Respond(u16, &'static [u8]),
    OpenStream(u16, &'static [u8]),
    SendError(u16, &'static [u8]),
}

impl Frame for AsyncReplyFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        match self.action {
            AsyncReplyAction::Respond(status, body) => {
                self.detached
                    .respond(
                        ResponseHead::new(status),
                        PieceChain::single(Piece::from_static(body)),
                    )
                    .expect("async respond succeeds");
            }
            AsyncReplyAction::OpenStream(status, chunk) => {
                let sender = self
                    .detached
                    .open_stream(ResponseHead::new(status))
                    .expect("async open_stream succeeds");
                sender
                    .send_pieces(PieceChain::single(Piece::from_static(chunk)))
                    .expect("send_pieces succeeds");
                sender.complete().expect("complete succeeds");
            }
            AsyncReplyAction::SendError(status, body) => {
                self.detached
                    .send_error(
                        status,
                        ServerErrorOrigin::ServiceUnavailable,
                        HeaderList::new(),
                        PieceChain::single(Piece::from_static(body)),
                    )
                    .expect("async send_error succeeds");
            }
        }
        Ok(())
    }
}

#[test]
fn detached_responder_single_owner_refusal_retry_and_async_frame_completion() {
    let mut manager = FrameManager::<(), HttpFrame<DetachingService>>::with_capacity(4).unwrap();
    let outbound = MpscQueue::<OutboundCmd>::bounded(1);
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
    let Some(mut ctrl_rx) = control.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let wake = Arc::new(CountingWake::default());
    let handoff = Arc::new(MpscQueue::<DetachedResponder>::bounded(4));
    let Some(mut handoff_rx) = handoff.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let svc = DetachingService {
        handoff: Arc::clone(&handoff),
    };

    // 1. Terminal SingleResponse frame detaches responder: do_finally must NOT emit auto-500.
    let shared_state = ServerResponder::new_shared_state();
    let token = StreamToken::new(4, 1);
    let kill = Arc::new(AtomicBool::new(false));
    let cancel =
        CancelHandle::with_control(token, Arc::clone(&kill), None, Some(wake.clone()), None);
    let drain_h = DrainHandle::new(Arc::new(AtomicBool::new(false)), None);
    let r1 = ServerResponder::new(
        token,
        CommunicationMethod::SingleResponse,
        outbound.producer(),
        control.producer(),
        Some(wake.clone()),
        cancel.clone(),
        drain_h.clone(),
        Arc::clone(&shared_state),
    );
    let f1 = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: svc.clone(),
            method: CommunicationMethod::SingleResponse,
            stream_token: token,
            stream_id_hash: 0x41,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: Some(Arc::clone(&kill)),
            rng_seed: 1,
            inbound: ServerInbound::Empty,
            responder: r1,
            credit: None,
        },
    );
    DefaultExecutor::new().run(f1.into_box());
    assert!(
        ctrl_rx.poll().is_none() && out_rx.poll().is_none(),
        "detached terminal frame do_finally must not emit ResponderDropped"
    );

    // Another ServerResponder sharing the same stream state must refuse take/respond/send_error.
    let mut sibling = ServerResponder::new(
        token,
        CommunicationMethod::SingleResponse,
        outbound.producer(),
        control.producer(),
        Some(wake.clone()),
        cancel,
        drain_h,
        Arc::clone(&shared_state),
    );
    assert!(sibling.is_detached());
    assert!(!sibling.has_responded());
    assert!(sibling.take().is_none());
    let sib_err = sibling
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"x")),
        )
        .expect_err("detached state refuses ServerResponder::respond");
    assert_eq!(sib_err.reason, RefuseReason::InvalidState);
    assert_eq!(sib_err.into_payload().1.len_bytes(), 1);

    let detached = handoff_rx.poll().expect("detached responder handed off");
    assert_eq!(detached.token(), token);
    assert_eq!(detached.method(), CommunicationMethod::SingleResponse);
    assert!(!detached.has_responded());
    assert!(!detached.is_canceled());
    assert!(!detached.is_draining());

    // Run downstream TypedFrame calling DetachedResponder::respond after execute_frame returned.
    let reply_frame = TypedFrame::new(
        FrameHeader::new(0x42),
        AsyncReplyFrame {
            detached,
            action: AsyncReplyAction::Respond(201, b"async-ok"),
        },
    );
    DefaultExecutor::new().run(reply_frame.into_box());
    assert!(sibling.has_responded());
    assert!(ctrl_rx.poll().is_none());
    match out_rx.poll() {
        Some(OutboundCmd::Respond {
            token: got_tok,
            head,
            body,
            end_stream,
        }) => {
            assert_eq!(got_tok, token);
            assert_eq!(head.status, 201);
            assert_eq!(body, PieceChain::single(Piece::from_static(b"async-ok")));
            assert!(end_stream);
        }
        other => panic!("expected async Respond, got {other:?}"),
    }

    // 2. Async open_stream and send_error inside TypedFrame execution.
    let outbound_wide = MpscQueue::<OutboundCmd>::with_pool(8, 2);
    let Some(mut out_wide_rx) = outbound_wide.try_consumer() else {
        panic!("expected the test consumer to be available");
    };

    let mut r_open = make_responder(
        StreamToken::new(4, 3),
        CommunicationMethod::Bidi,
        &outbound_wide,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    let d_open = r_open.take().unwrap();
    DefaultExecutor::new().run(
        TypedFrame::new(
            FrameHeader::new(0x43),
            AsyncReplyFrame {
                detached: d_open,
                action: AsyncReplyAction::OpenStream(200, b"part"),
            },
        )
        .into_box(),
    );
    assert!(matches!(
        out_wide_rx.poll(),
        Some(OutboundCmd::OpenStream { .. })
    ));
    assert!(matches!(
        out_wide_rx.poll(),
        Some(OutboundCmd::SendPieces { .. })
    ));
    assert!(matches!(
        out_wide_rx.poll(),
        Some(OutboundCmd::Complete { .. })
    ));

    let mut r_err = make_responder(
        StreamToken::new(4, 4),
        CommunicationMethod::ServerStream,
        &outbound_wide,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    let d_err = r_err.take().unwrap();
    DefaultExecutor::new().run(
        TypedFrame::new(
            FrameHeader::new(0x44),
            AsyncReplyFrame {
                detached: d_err,
                action: AsyncReplyAction::SendError(503, b"overloaded"),
            },
        )
        .into_box(),
    );
    assert!(matches!(
        out_wide_rx.poll(),
        Some(OutboundCmd::SendError { status: 503, .. })
    ));

    // 3. Subsequent Bidi inbound frame failure transitions RESPONDER_DETACHED -> RESPONDER_FAILED,
    //    and DetachedResponder then refuses respond/open_stream with InvalidState and emits no
    //    second failure on Drop.
    let bidi_state = ServerResponder::new_shared_state();
    let bidi_tok = StreamToken::new(4, 5);
    let bidi_kill = Arc::new(AtomicBool::new(false));
    let mut r_frame1 = ServerResponder::new(
        bidi_tok,
        CommunicationMethod::Bidi,
        outbound_wide.producer(),
        control.producer(),
        None,
        CancelHandle::new(Arc::clone(&bidi_kill)),
        DrainHandle::new(Arc::new(AtomicBool::new(false)), None),
        Arc::clone(&bidi_state),
    );
    let mut d_bidi = r_frame1.take().expect("detach on frame 1");
    let mut r_frame2 = ServerResponder::new(
        bidi_tok,
        CommunicationMethod::Bidi,
        outbound_wide.producer(),
        control.producer(),
        None,
        CancelHandle::new(Arc::clone(&bidi_kill)),
        DrainHandle::new(Arc::new(AtomicBool::new(false)), None),
        Arc::clone(&bidi_state),
    );
    assert!(r_frame2.fail_from_frame(&FrameError::failed("stream data failed")));
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::FailFromFrame {
            token: bidi_tok,
            origin: ServerErrorOrigin::HandlerFailed,
        })
    );
    assert!(d_bidi.has_responded());
    assert_eq!(
        d_bidi
            .respond(ResponseHead::new(200), PieceChain::empty())
            .unwrap_err()
            .reason,
        RefuseReason::InvalidState
    );
    assert_eq!(
        d_bidi
            .open_stream(ResponseHead::new(200))
            .unwrap_err()
            .reason,
        RefuseReason::InvalidState
    );
    drop(d_bidi);
    assert!(ctrl_rx.poll().is_none());

    // 4. Canceled responder refuses take(), and already-responded responder refuses take().
    let canceled_kill = Arc::new(AtomicBool::new(true));
    let mut r_canceled = make_responder(
        StreamToken::new(4, 6),
        CommunicationMethod::SingleResponse,
        &outbound_wide,
        &control,
        None,
        canceled_kill,
    );
    assert!(r_canceled.take().is_none());

    let mut r_done = make_responder(
        StreamToken::new(4, 7),
        CommunicationMethod::SingleResponse,
        &outbound_wide,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    r_done
        .respond(ResponseHead::new(200), PieceChain::empty())
        .unwrap();
    assert!(r_done.take().is_none());
}

#[test]
fn dropping_unanswered_detached_responder_emits_responder_dropped_across_all_methods() {
    let outbound = MpscQueue::<OutboundCmd>::bounded(1);
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
    let Some(mut ctrl_rx) = control.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let wake = Arc::new(CountingWake::default());

    // Fill outbound queue to prove DetachedResponder::drop still delivers via non-refusable ControlInbox.
    let mut filler = make_responder(
        StreamToken::new(5, 99),
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    filler
        .respond(ResponseHead::new(200), PieceChain::empty())
        .expect("fill outbound");

    for (idx, method) in [
        CommunicationMethod::SingleResponse,
        CommunicationMethod::ClientStream,
        CommunicationMethod::ServerStream,
        CommunicationMethod::Bidi,
    ]
    .into_iter()
    .enumerate()
    {
        let token = StreamToken::new(5, idx as u32);
        let mut r = make_responder(
            token,
            method,
            &outbound,
            &control,
            Some(wake.clone()),
            Arc::new(AtomicBool::new(false)),
        );
        let detached = r.take().expect("detach succeeds");
        drop(detached);

        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::FailFromFrame {
                token,
                origin: ServerErrorOrigin::ResponderDropped,
            }),
            "dropping unanswered DetachedResponder must emit ResponderDropped for {method:?}"
        );
        assert_eq!(wake.wakes.load(Ordering::Acquire), idx + 1);
    }

    // Dropping an unanswered DetachedResponder after stream cancellation emits nothing.
    let cancel_kill = Arc::new(AtomicBool::new(false));
    let mut r_cancel = make_responder(
        StreamToken::new(5, 50),
        CommunicationMethod::ServerStream,
        &outbound,
        &control,
        Some(wake.clone()),
        Arc::clone(&cancel_kill),
    );
    let d_cancel = r_cancel.take().expect("detach before cancel");
    cancel_kill.store(true, Ordering::Release);
    drop(d_cancel);
    assert!(
        ctrl_rx.poll().is_none(),
        "dropping canceled DetachedResponder must not emit ResponderDropped"
    );
}

#[test]
fn fail_from_frame_wins_over_in_flight_sending_and_queue_full_rollback() {
    let outbound = MpscQueue::<OutboundCmd>::bounded(1);
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
    let Some(mut ctrl_rx) = control.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let wake = Arc::new(CountingWake::default());

    // Fill the 1-slot outbound queue so respond / send_error hit QueueFull.
    let mut filler = make_responder(
        StreamToken::new(6, 99),
        CommunicationMethod::SingleResponse,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    );
    filler
        .respond(ResponseHead::new(200), PieceChain::empty())
        .expect("fill outbound");

    // 1. Sequential QueueFull refusal on respond and send_error leaves state pending/detached so
    //    a subsequent fail_from_frame wins cleanly.
    let shared_seq = ServerResponder::new_shared_state();
    let tok_seq = StreamToken::new(6, 1);
    let kill_seq = Arc::new(AtomicBool::new(false));
    let mut r_seq = ServerResponder::new(
        tok_seq,
        CommunicationMethod::Bidi,
        outbound.producer(),
        control.producer(),
        Some(wake.clone()),
        CancelHandle::new(Arc::clone(&kill_seq)),
        DrainHandle::new(Arc::new(AtomicBool::new(false)), None),
        Arc::clone(&shared_seq),
    );
    let mut d_seq = r_seq.take().expect("detach");
    assert_eq!(
        d_seq
            .respond(ResponseHead::new(200), PieceChain::empty())
            .unwrap_err()
            .reason,
        RefuseReason::QueueFull
    );
    assert_eq!(
        d_seq
            .send_error(
                503,
                ServerErrorOrigin::HandlerFailed,
                HeaderList::new(),
                PieceChain::empty(),
            )
            .unwrap_err()
            .reason,
        RefuseReason::QueueFull
    );
    assert!(!d_seq.has_responded());
    assert!(r_seq.fail_from_frame(&FrameError::failed("concurrent bidi frame failed")));
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::FailFromFrame {
            token: tok_seq,
            origin: ServerErrorOrigin::HandlerFailed,
        })
    );

    // 2. Interleaved mid-flight case: while respond / send_error holds RESPONDER_SENDING (before
    //    its outbound.offer QueueFull rollback runs), fail_from_frame must NOT be suppressed and
    //    must preserve RESPONDER_FAILED across the rollback CAS.
    for (idx, initial_expected) in [(2u32, RESPONDER_PENDING), (3u32, RESPONDER_DETACHED)] {
        let shared = Arc::new(AtomicU8::new(initial_expected));
        let tok = StreamToken::new(6, idx);
        let kill = Arc::new(AtomicBool::new(false));
        let mut r_frame = ServerResponder::new(
            tok,
            CommunicationMethod::Bidi,
            outbound.producer(),
            control.producer(),
            Some(wake.clone()),
            CancelHandle::new(Arc::clone(&kill)),
            DrainHandle::new(Arc::new(AtomicBool::new(false)), None),
            Arc::clone(&shared),
        );
        // Step 1 of respond_from / send_error_from: expected_state -> RESPONDER_SENDING.
        shared
            .compare_exchange(
                initial_expected,
                RESPONDER_SENDING,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .expect("enter RESPONDER_SENDING");
        assert!(
            !r_frame.has_responded(),
            "in-flight RESPONDER_SENDING is not yet committed"
        );

        // Concurrent fail_from_frame arrives before offer() finishes / rolls back.
        assert!(
            r_frame.fail_from_frame(&FrameError::failed("inbound frame failed during send")),
            "fail_from_frame must win over in-flight RESPONDER_SENDING"
        );
        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::FailFromFrame {
                token: tok,
                origin: ServerErrorOrigin::HandlerFailed,
            })
        );

        // Step 2 of QueueFull rollback: compare_exchange(RESPONDER_SENDING, expected_state) fails
        // harmlessly and leaves RESPONDER_FAILED intact.
        assert_eq!(
            shared.compare_exchange(
                RESPONDER_SENDING,
                initial_expected,
                Ordering::AcqRel,
                Ordering::Acquire,
            ),
            Err(RESPONDER_FAILED)
        );
        assert!(r_frame.has_responded());
    }

    // Drain filler slot and ensure subsequent respond/send_error on failed responder refuses with InvalidState.
    let _ = out_rx.poll();
    assert_eq!(
        d_seq
            .respond(ResponseHead::new(200), PieceChain::empty())
            .unwrap_err()
            .reason,
        RefuseReason::InvalidState
    );
    assert_eq!(
        d_seq
            .send_error(
                503,
                ServerErrorOrigin::HandlerFailed,
                HeaderList::new(),
                PieceChain::empty(),
            )
            .unwrap_err()
            .reason,
        RefuseReason::InvalidState
    );
    drop(d_seq);
    assert!(ctrl_rx.poll().is_none());
}

#[test]
fn peer_eof_handle_one_shot_and_delegation_across_responders_and_sender() {
    let sink = RecordingSink::new(8);
    let peer_eof = PeerEofHandle::new(Some(sink.clone()));
    assert!(!peer_eof.is_peer_eof());

    // Register before mark_peer_eof; replacing keeps only the latest frame.
    peer_eof
        .on_peer_eof(BenchmarkFrame::new(100, None).into_box())
        .expect("register first");
    peer_eof
        .on_peer_eof(BenchmarkFrame::new(101, None).into_box())
        .expect("replace with second");
    assert_eq!(sink.count.load(Ordering::Acquire), 0);

    // Triggering fires once and returns true only on first transition.
    assert!(peer_eof.mark_peer_eof());
    assert!(!peer_eof.mark_peer_eof());
    assert!(peer_eof.is_peer_eof());
    assert_eq!(sink.count.load(Ordering::Acquire), 1);

    let Some(mut sink_rx) = sink.frames.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 101);
    assert!(sink_rx.poll().is_none());

    // Registering after peer EOF fires immediately.
    peer_eof
        .on_peer_eof(BenchmarkFrame::new(102, None).into_box())
        .expect("immediate dispatch after eof");
    assert_eq!(sink.count.load(Ordering::Acquire), 2);
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 102);

    // Refusal on full sink or absent sink returns FrameBox untouched.
    let no_sink_eof = PeerEofHandle::new(None);
    assert!(no_sink_eof.mark_peer_eof());
    let refused_no_sink = no_sink_eof
        .on_peer_eof(BenchmarkFrame::new(103, None).into_box())
        .expect_err("no sink must refuse");
    assert_eq!(refused_no_sink.header().id_hash(), 103);

    let full_sink = RecordingSink::new(1);
    full_sink
        .offer(BenchmarkFrame::new(999, None).into_box())
        .expect("fill sink");
    let full_eof = PeerEofHandle::new(Some(full_sink));
    assert!(full_eof.mark_peer_eof());
    let refused_full = full_eof
        .on_peer_eof(BenchmarkFrame::new(104, None).into_box())
        .expect_err("full sink must return frame untouched");
    assert_eq!(refused_full.header().id_hash(), 104);

    // Delegation through ServerResponder -> DetachedResponder -> ServerStreamSender.
    let outbound = MpscQueue::<OutboundCmd>::bounded(4);
    let control = MpscQueue::<ControlEvent>::with_pool(4, 1);
    let shared_eof = PeerEofHandle::new(Some(sink.clone()));
    let mut responder = ServerResponder::new(
        StreamToken::new(1, 7),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        CancelHandle::new(Arc::new(AtomicBool::new(false))),
        DrainHandle::new(Arc::new(AtomicBool::new(false)), None),
        ServerResponder::new_shared_state(),
    )
    .with_peer_eof(shared_eof.clone());
    assert!(!responder.is_peer_eof());

    let mut detached = responder.take().expect("detach");
    assert!(!detached.is_peer_eof());
    detached
        .on_peer_eof(BenchmarkFrame::new(105, None).into_box())
        .expect("register on detached");

    let sender = detached
        .open_stream(ResponseHead::new(200))
        .expect("open_stream");
    assert!(!sender.is_peer_eof());
    assert!(!sender.is_canceled());
    sender
        .on_peer_eof(BenchmarkFrame::new(106, None).into_box())
        .expect("replace on sender");

    assert!(shared_eof.mark_peer_eof());
    assert!(responder.is_peer_eof());
    assert!(detached.is_peer_eof());
    assert!(sender.is_peer_eof());
    assert!(sender.peer_eof_handle().is_peer_eof());
    assert!(!sender.is_canceled());
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 106);
}

#[test]
fn stream_tx_budget_reserve_rollback_and_rearmable_on_writable() {
    let sink = RecordingSink::new(16);
    let Some(mut sink_rx) = sink.frames.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let budget = Arc::new(StreamTxBudget::new(10, Some(sink.clone())));

    // Direct budget reservation and refusal at cap.
    assert_eq!(budget.cap(), 10);
    assert_eq!(budget.unsent_bytes(), 0);
    assert_eq!(budget.try_reserve(6), ReserveOutcome::Reserved);
    assert_eq!(budget.unsent_bytes(), 6);
    assert_eq!(budget.try_reserve(5), ReserveOutcome::Full);
    assert_eq!(budget.unsent_bytes(), 6);
    assert_eq!(budget.try_reserve(4), ReserveOutcome::Reserved);
    assert_eq!(budget.unsent_bytes(), 10);
    assert_eq!(budget.release(10), 0);

    // Wire into a ServerStreamSender.
    let outbound = MpscQueue::<OutboundCmd>::with_pool(8, 2);
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let control = MpscQueue::<ControlEvent>::with_pool(4, 1);
    let kill = Arc::new(AtomicBool::new(false));
    let cancel = CancelHandle::with_control(
        StreamToken::new(2, 1),
        Arc::clone(&kill),
        None,
        None,
        Some(sink.clone()),
    );
    let mut responder = ServerResponder::new(
        StreamToken::new(2, 1),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        cancel.clone(),
        DrainHandle::new(Arc::new(AtomicBool::new(false)), Some(sink.clone())),
        ServerResponder::new_shared_state(),
    )
    .with_tx_budget(Some(Arc::clone(&budget)));

    let sender = responder
        .open_stream(ResponseHead::new(200))
        .expect("open_stream");
    assert_eq!(sender.max_tx_bytes(), Some(10));
    assert_eq!(sender.unsent_bytes(), 0);
    // Drain OpenStream so 2 slots are free.
    assert!(matches!(
        out_rx.poll(),
        Some(OutboundCmd::OpenStream { .. })
    ));

    // Refuses min_free_bytes > cap untouched.
    let refused_big = sender
        .on_writable(11, BenchmarkFrame::new(200, None).into_box())
        .expect_err("min_free_bytes > cap must refuse");
    assert_eq!(refused_big.header().id_hash(), 200);
    assert!(sink_rx.poll().is_none());

    // Immediate dispatch when already writable (unsent=0, cap=10, min_free=10).
    sender
        .on_writable(10, BenchmarkFrame::new(201, None).into_box())
        .expect("immediately writable");
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 201);

    // Reserve 6 bytes, then attempt 5 bytes -> QueueFull, PieceChain returned untouched, unsent=6.
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"123456")))
        .expect("send 6 bytes");
    assert_eq!(sender.unsent_bytes(), 6);

    let err = sender
        .send_pieces(PieceChain::single(Piece::from_static(b"abcde")))
        .expect_err("6 + 5 > 10 must refuse");
    assert_eq!(err.reason, RefuseReason::QueueFull);
    assert_eq!(err.payload.len_bytes(), 5);
    assert_eq!(sender.unsent_bytes(), 6);

    // Reserve 2 more (unsent=8).
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"78")))
        .expect("send 2 bytes");
    assert_eq!(sender.unsent_bytes(), 8);

    // Drain outbound queue slots; unsent remains 8 until release().
    assert!(out_rx.poll().is_some());
    assert!(out_rx.poll().is_some());
    assert_eq!(sender.unsent_bytes(), 8);

    // Cycle 1: park waiter requiring 6 free bytes (target unsent <= 4).
    sender
        .on_writable(6, BenchmarkFrame::new(202, None).into_box())
        .expect("park cycle 1");
    assert!(sink_rx.poll().is_none());
    // Release 3 -> unsent=5 > 4: must NOT wake yet.
    assert_eq!(budget.release(3), 5);
    assert!(sink_rx.poll().is_none());
    // Release 1 -> unsent=4 <= 4: wakes frame 202!
    assert_eq!(budget.release(1), 4);
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 202);

    // Cycle 2 (re-arm on same stream): refill to 10, park waiter requiring 5 free (target <= 5).
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"abcdef")))
        .expect("send 6 bytes");
    assert_eq!(sender.unsent_bytes(), 10);
    sender
        .on_writable(5, BenchmarkFrame::new(203, None).into_box())
        .expect("park cycle 2");
    assert!(sink_rx.poll().is_none());
    assert_eq!(budget.release(5), 5);
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 203);

    // Cycle 3: park waiter requiring 8 free (target <= 2), then close budget -> wakes & zeros.
    sender
        .on_writable(8, BenchmarkFrame::new(204, None).into_box())
        .expect("park cycle 3");
    assert!(sink_rx.poll().is_none());
    budget.close();
    assert_eq!(sender.unsent_bytes(), 0);
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 204);

    // Further sends after close return Closed without mutating unsent_bytes.
    let closed_err = sender
        .send_pieces(PieceChain::single(Piece::from_static(b"x")))
        .expect_err("closed budget must refuse");
    assert_eq!(closed_err.reason, RefuseReason::Closed);
    assert_eq!(sender.unsent_bytes(), 0);

    // Cancel causes on_writable to dispatch immediately even on a full budget.
    let budget2 = Arc::new(StreamTxBudget::new(4, Some(sink.clone())));
    let cancel2 = CancelHandle::with_control(
        StreamToken::new(2, 2),
        Arc::new(AtomicBool::new(false)),
        None,
        None,
        Some(sink.clone()),
    );
    let mut r2 = ServerResponder::new(
        StreamToken::new(2, 2),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        cancel2.clone(),
        DrainHandle::new(Arc::new(AtomicBool::new(false)), Some(sink.clone())),
        ServerResponder::new_shared_state(),
    )
    .with_tx_budget(Some(Arc::clone(&budget2)));
    assert!(out_rx.poll().is_some());
    let sender2 = r2.open_stream(ResponseHead::new(200)).expect("open_stream");
    assert!(out_rx.poll().is_some());
    sender2
        .send_pieces(PieceChain::single(Piece::from_static(b"full")))
        .expect("fill budget2");
    assert_eq!(sender2.unsent_bytes(), 4);
    cancel2.cancel();
    assert_eq!(sender2.unsent_bytes(), 0);
    sender2
        .on_writable(4, BenchmarkFrame::new(205, None).into_box())
        .expect("canceled sender fires on_writable immediately");
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 205);

    // Uncapped sender (tx_budget = None) fires on_writable immediately via sink.
    let cancel3 = CancelHandle::with_control(
        StreamToken::new(2, 3),
        Arc::new(AtomicBool::new(false)),
        None,
        None,
        Some(sink.clone()),
    );
    let mut r3 = ServerResponder::new(
        StreamToken::new(2, 3),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        cancel3,
        DrainHandle::new(Arc::new(AtomicBool::new(false)), Some(sink)),
        ServerResponder::new_shared_state(),
    );
    let sender3 = r3.open_stream(ResponseHead::new(200)).expect("open_stream");
    assert_eq!(sender3.max_tx_bytes(), None);
    assert_eq!(sender3.unsent_bytes(), 0);
    sender3
        .on_writable(1024, BenchmarkFrame::new(206, None).into_box())
        .expect("uncapped sender fires immediately");
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 206);
}

#[test]
fn cancel_handle_closes_tx_budget_and_wakes_parked_on_writable_without_shard() {
    let sink = RecordingSink::new(8);
    let Some(mut sink_rx) = sink.frames.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let outbound = MpscQueue::<OutboundCmd>::bounded(4);
    let control = MpscQueue::<ControlEvent>::with_pool(4, 1);

    // Part 1: fill budget, park on_writable FIRST, then call cancel() with control_inbox: None.
    let budget = Arc::new(StreamTxBudget::new(8, Some(sink.clone())));
    let cancel = CancelHandle::with_control(
        StreamToken::new(3, 1),
        Arc::new(AtomicBool::new(false)),
        None,
        None,
        Some(sink.clone()),
    );
    let mut responder = ServerResponder::new(
        StreamToken::new(3, 1),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        cancel.clone(),
        DrainHandle::new(Arc::new(AtomicBool::new(false)), Some(sink.clone())),
        ServerResponder::new_shared_state(),
    )
    .with_tx_budget(Some(Arc::clone(&budget)));

    let sender = responder
        .open_stream(ResponseHead::new(200))
        .expect("open_stream");
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"12345678")))
        .expect("fill budget");
    assert_eq!(sender.unsent_bytes(), 8);

    sender
        .on_writable(4, BenchmarkFrame::new(301, None).into_box())
        .expect("park waiter before cancel");
    assert!(
        sink_rx.poll().is_none(),
        "waiter must stay parked until cancel()"
    );

    cancel.cancel();
    assert_eq!(sender.unsent_bytes(), 0);
    assert!(budget.is_closed());
    let woke = sink_rx
        .poll()
        .expect("cancel() must wake parked on_writable frame directly");
    assert_eq!(woke.header().id_hash(), 301);

    // Part 2: if cancel() already fired before with_tx_budget(), attaching closes the budget
    // immediately and wakes any already-parked waiter.
    let budget_pre = Arc::new(StreamTxBudget::new(8, Some(sink.clone())));
    assert_eq!(budget_pre.try_reserve(8), ReserveOutcome::Reserved);
    budget_pre
        .on_writable(4, || false, BenchmarkFrame::new(302, None).into_box())
        .expect("park directly on pre-reserved budget");
    assert!(sink_rx.poll().is_none());

    let cancel_pre = CancelHandle::with_control(
        StreamToken::new(3, 2),
        Arc::new(AtomicBool::new(false)),
        None,
        None,
        Some(sink.clone()),
    );
    cancel_pre.cancel();

    let _responder_pre = ServerResponder::new(
        StreamToken::new(3, 2),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        cancel_pre,
        DrainHandle::new(Arc::new(AtomicBool::new(false)), Some(sink)),
        ServerResponder::new_shared_state(),
    )
    .with_tx_budget(Some(Arc::clone(&budget_pre)));

    assert!(budget_pre.is_closed());
    assert_eq!(budget_pre.unsent_bytes(), 0);
    let woke_pre = sink_rx
        .poll()
        .expect("attaching budget to already-canceled handle must wake parked waiter");
    assert_eq!(woke_pre.header().id_hash(), 302);
}

#[test]
fn attach_tx_budget_reattaching_same_budget_succeeds() {
    let sink = RecordingSink::new(8);
    let Some(mut sink_rx) = sink.frames.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let outbound = MpscQueue::<OutboundCmd>::bounded(4);
    let control = MpscQueue::<ControlEvent>::with_pool(4, 1);

    let budget = Arc::new(StreamTxBudget::new(8, Some(sink.clone())));
    let cancel = CancelHandle::with_control(
        StreamToken::new(3, 9),
        Arc::new(AtomicBool::new(false)),
        None,
        None,
        Some(sink.clone()),
    );
    let drain = DrainHandle::new(Arc::new(AtomicBool::new(false)), Some(sink));
    let shared_state = ServerResponder::new_shared_state();

    let first = ServerResponder::new(
        StreamToken::new(3, 9),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        cancel.clone(),
        drain.clone(),
        Arc::clone(&shared_state),
    )
    .with_tx_budget(Some(Arc::clone(&budget)));

    // Re-attaching the same StreamTxBudget to the same CancelHandle (as happens across frames of
    // one stream) succeeds cleanly.
    let second = ServerResponder::new(
        StreamToken::new(3, 9),
        CommunicationMethod::ServerStream,
        outbound.producer(),
        control.producer(),
        None,
        cancel.clone(),
        drain,
        shared_state,
    )
    .with_tx_budget(Some(Arc::clone(&budget)));

    assert_eq!(budget.try_reserve(8), ReserveOutcome::Reserved);
    budget
        .on_writable(4, || false, BenchmarkFrame::new(309, None).into_box())
        .expect("park waiter");
    assert!(sink_rx.poll().is_none());

    cancel.cancel();
    assert!(budget.is_closed());
    let woke = sink_rx
        .poll()
        .expect("cancel must still close and wake re-attached budget");
    assert_eq!(woke.header().id_hash(), 309);
    drop((first, second));
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "CancelHandle already bound to a different StreamTxBudget")]
fn attach_tx_budget_distinct_budget_panics_in_debug() {
    let cancel = CancelHandle::new(Arc::new(AtomicBool::new(false)));
    let first = Arc::new(StreamTxBudget::new(8, None));
    let second = Arc::new(StreamTxBudget::new(8, None));

    cancel.attach_tx_budget(&first);
    cancel.attach_tx_budget(&second);
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "CancelHandle already bound to a different StreamTxBudget")]
fn attach_tx_budget_distinct_budget_after_first_dropped_panics_in_debug() {
    let cancel = CancelHandle::new(Arc::new(AtomicBool::new(false)));
    let first = Arc::new(StreamTxBudget::new(8, None));
    cancel.attach_tx_budget(&first);
    drop(first);

    // `CancelHandle` retains a `Weak<StreamTxBudget>` pointing at the dropped allocation's control
    // block, so a newly allocated second budget still has a distinct allocation identity.
    let second = Arc::new(StreamTxBudget::new(8, None));
    cancel.attach_tx_budget(&second);
}

fn test_patience() -> Duration {
    Duration::from_secs(if cfg!(miri) { 600 } else { 15 })
}

#[allow(
    clippy::disallowed_methods,
    reason = "test fixture gate coordinates peer threads under a deadline"
)]
fn test_pause() {
    if cfg!(miri) {
        thread::yield_now();
    } else {
        hint::spin_loop();
    }
}

struct StopGuard<'a>(&'a AtomicBool);

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

struct PanicStopGuard<'a>(&'a AtomicBool);

impl Drop for PanicStopGuard<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.store(true, Ordering::Release);
        }
    }
}

struct StartGate {
    expected: usize,
    ready: AtomicUsize,
    open: AtomicBool,
}

impl StartGate {
    const fn new(expected: usize) -> Self {
        Self {
            expected,
            ready: AtomicUsize::new(0),
            open: AtomicBool::new(false),
        }
    }

    fn arrive_and_wait(&self, stop: &AtomicBool, deadline: Instant) {
        self.ready.fetch_add(1, Ordering::AcqRel);
        while !self.open.load(Ordering::Acquire) && !stop.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "start gate never opened before deadline"
            );
            test_pause();
        }
    }

    fn wait_ready_and_open(&self, stop: &AtomicBool, deadline: Instant) {
        while self.ready.load(Ordering::Acquire) < self.expected && !stop.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "peer threads did not reach start gate before deadline"
            );
            test_pause();
        }
        self.open.store(true, Ordering::Release);
    }
}

#[test]
fn stream_tx_budget_atomic_target_frame_pairing_and_wake_on_release_and_close() {
    // Part 1: replacing a waiter with a tighter threshold never wakes early and never drops the
    // parked frame when intermediate releases do not satisfy the new threshold.
    let sink = RecordingSink::new(16);
    let Some(mut sink_rx) = sink.frames.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let budget = StreamTxBudget::new(10, Some(sink.clone()));
    assert_eq!(budget.try_reserve(8), ReserveOutcome::Reserved);

    budget
        .on_writable(4, || false, BenchmarkFrame::new(501, None).into_box())
        .expect("park initial waiter (target <= 6)");
    budget
        .on_writable(8, || false, BenchmarkFrame::new(502, None).into_box())
        .expect("replace with tighter waiter (target <= 2)");

    // Releasing 2 bytes reaches old target (6), NOT new target (2): 502 must stay parked.
    assert_eq!(budget.release(2), 6);
    assert!(
        sink_rx.poll().is_none(),
        "tighter waiter must not wake against stale target"
    );
    // Another partial release still leaves unsent=3 > 2: 502 must remain parked (never dropped).
    assert_eq!(budget.release(3), 3);
    assert!(sink_rx.poll().is_none());
    // Reaching target 2 wakes 502 cleanly.
    assert_eq!(budget.release(1), 2);
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 502);
    assert!(sink_rx.poll().is_none());

    // Part 2: concurrent tighter on_writable racing release(2) never pairs the newer frame with
    // the older waiter's target and never drops or strands a waiter across release/close.
    const ROUNDS: usize = if cfg!(miri) { 8 } else { 128 };
    let deadline = Instant::now() + test_patience();

    for round in 0..ROUNDS {
        let round_sink = RecordingSink::new(8);
        let Some(mut round_rx) = round_sink.frames.try_consumer() else {
            panic!("expected the test consumer to be available");
        };
        let round_budget = StreamTxBudget::new(10, Some(round_sink));
        assert_eq!(round_budget.try_reserve(8), ReserveOutcome::Reserved);

        let old_id = 1000 + round as u64;
        let new_id = 2000 + round as u64;
        round_budget
            .on_writable(4, || false, BenchmarkFrame::new(old_id, None).into_box())
            .expect("park old waiter");

        let gate = StartGate::new(2);
        let stop = AtomicBool::new(false);
        let mut register_result: Option<Result<(), FrameBox>> = None;

        thread::scope(|scope| {
            let _stop_guard = StopGuard(&stop);
            let h_reg = scope.spawn(|| {
                let _panic = PanicStopGuard(&stop);
                gate.arrive_and_wait(&stop, deadline);
                round_budget.on_writable(8, || false, BenchmarkFrame::new(new_id, None).into_box())
            });
            let h_rel = scope.spawn(|| {
                let _panic = PanicStopGuard(&stop);
                gate.arrive_and_wait(&stop, deadline);
                round_budget.release(2)
            });
            gate.wait_ready_and_open(&stop, deadline);
            register_result = Some(h_reg.join().expect("register thread panicked"));
            assert_eq!(h_rel.join().expect("release thread panicked"), 6);
        });

        // At unsent == 6, `new_id` (target <= 2) must NEVER have been woken early!
        let mut early = Vec::new();
        while let Some(frame) = round_rx.poll() {
            early.push(frame.header().id_hash());
        }
        assert!(
            !early.contains(&new_id),
            "round {round}: tighter waiter {new_id} woke early at unsent=6 (early={early:?})"
        );

        // Drain via release(4) on even rounds and close() on odd rounds.
        if round % 2 == 0 {
            assert_eq!(round_budget.release(4), 2);
        } else {
            round_budget.close();
        }

        let mut after = Vec::new();
        while let Some(frame) = round_rx.poll() {
            after.push(frame.header().id_hash());
        }

        match register_result.unwrap() {
            Ok(()) => {
                assert_eq!(
                    after,
                    vec![new_id],
                    "round {round}: parked tighter waiter {new_id} must wake once and never drop"
                );
            }
            Err(refused) => {
                assert_eq!(
                    refused.header().id_hash(),
                    new_id,
                    "round {round}: contended refusal must return frame untouched"
                );
                assert!(
                    early.contains(&old_id) || after.contains(&old_id),
                    "round {round}: old waiter {old_id} must wake when replacement was refused"
                );
            }
        }
    }
}

#[test]
fn frame_notify_slot_concurrent_register_and_trigger_never_strands_or_duplicates() {
    const ROUNDS: usize = if cfg!(miri) { 8 } else { 128 };
    let deadline = Instant::now() + test_patience();

    for round in 0..ROUNDS {
        let sink = RecordingSink::new(8);
        let Some(mut sink_rx) = sink.frames.try_consumer() else {
            panic!("expected the test consumer to be available");
        };
        let slot = FrameNotifySlot::new(Arc::new(AtomicBool::new(false)), Some(sink));
        let frame_id = 3000 + round as u64;

        let gate = StartGate::new(2);
        let stop = AtomicBool::new(false);
        let mut reg_res: Option<Result<(), FrameBox>> = None;

        thread::scope(|scope| {
            let _stop_guard = StopGuard(&stop);
            let h_reg = scope.spawn(|| {
                let _panic = PanicStopGuard(&stop);
                gate.arrive_and_wait(&stop, deadline);
                slot.register(BenchmarkFrame::new(frame_id, None).into_box())
            });
            let h_trig = scope.spawn(|| {
                let _panic = PanicStopGuard(&stop);
                gate.arrive_and_wait(&stop, deadline);
                slot.trigger()
            });
            gate.wait_ready_and_open(&stop, deadline);
            reg_res = Some(h_reg.join().expect("register thread panicked"));
            assert!(
                h_trig.join().expect("trigger thread panicked"),
                "round {round}: first trigger must report transition"
            );
        });

        let mut delivered = Vec::new();
        while let Some(frame) = sink_rx.poll() {
            delivered.push(frame.header().id_hash());
        }

        match reg_res.unwrap() {
            Ok(()) => {
                assert_eq!(
                    delivered,
                    vec![frame_id],
                    "round {round}: accepted registration must fire exactly once on trigger"
                );
            }
            Err(refused) => {
                assert_eq!(
                    refused.header().id_hash(),
                    frame_id,
                    "round {round}: refused registration must return frame untouched"
                );
                assert!(
                    delivered.is_empty(),
                    "round {round}: refused frame must not also be dispatched"
                );
                // Re-registering after trigger dispatches immediately.
                slot.register(refused)
                    .expect("post-trigger register dispatches immediately");
                assert_eq!(sink_rx.poll().unwrap().header().id_hash(), frame_id);
                assert!(sink_rx.poll().is_none());
            }
        }
    }
}

#[test]
fn frame_notify_slot_without_sink_refuses_before_and_after_trigger() {
    let slot = FrameNotifySlot::new(Arc::new(AtomicBool::new(false)), None);

    // Before trigger: must refuse upfront and return the frame untouched rather than parking and
    // silently dropping it on trigger.
    let refused_before = slot
        .register(BenchmarkFrame::new(3101, None).into_box())
        .expect_err("slot without sink must refuse before trigger");
    assert_eq!(refused_before.header().id_hash(), 3101);
    assert!(
        slot.slot.try_claim().expect("slot free").is_none(),
        "refused frame must not be stored in slot"
    );

    assert!(slot.trigger());

    // After trigger: also refuses and returns the frame untouched.
    let refused_after = slot
        .register(BenchmarkFrame::new(3102, None).into_box())
        .expect_err("slot without sink must refuse after trigger");
    assert_eq!(refused_after.header().id_hash(), 3102);
}

#[test]
fn frame_notify_slot_contended_claim_refuses_untriggered_and_dispatches_triggered() {
    let sink = RecordingSink::new(4);
    let Some(mut sink_rx) = sink.frames.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let flag = Arc::new(AtomicBool::new(false));
    let slot = FrameNotifySlot::new(Arc::clone(&flag), Some(sink));

    // Hold the underlying ClaimCell to deterministically exercise the contended try_claim() path.
    let held = slot.slot.try_claim().expect("claim notification slot");

    // Untriggered while contended: returns Err(frame) untouched without dispatching.
    let refused = slot
        .register(BenchmarkFrame::new(3201, None).into_box())
        .expect_err("contended untriggered slot must refuse");
    assert_eq!(refused.header().id_hash(), 3201);
    assert!(sink_rx.poll().is_none());

    // Triggered while contended: sees flag set and dispatches directly to sink.
    flag.store(true, Ordering::SeqCst);
    slot.register(BenchmarkFrame::new(3202, None).into_box())
        .expect("contended triggered slot must dispatch directly");
    assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 3202);
    assert!(sink_rx.poll().is_none());

    drop(held);
}

#[test]
fn stream_source_handle_request_drains_both_ordered_and_unordered_frames() {
    let source = StreamSourceHandle::new(
        StreamToken::new(9, 1),
        NonZeroUsize::new(4).unwrap(),
        None,
        None,
    );
    let receiver = RecordingReceiver::new(8);
    let Some(mut rx_consumer) = receiver.pushed.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    source.clone().add_downstream(receiver);

    let ordered = BenchmarkFrame::new(401, None).into_box();
    let mut unordered = BenchmarkFrame::new(402, None);
    unordered.header_mut().randomize_hash(5);
    let unordered = unordered.into_box();
    assert!(ordered.header().is_ordered());
    assert!(!unordered.header().is_ordered());

    source.enqueue(ordered).expect("ordered frame enqueued");
    source.enqueue(unordered).expect("unordered frame enqueued");

    source.request(2);
    let f1 = rx_consumer.poll().expect("first frame pushed");
    let f2 = rx_consumer.poll().expect("second frame pushed");
    assert!(rx_consumer.poll().is_none());
    assert_eq!(f1.header().id_hash(), 401);
    assert!(f1.header().is_ordered());
    assert_eq!(f2.header().id_hash(), 402);
    assert!(!f2.header().is_ordered());
}

#[test]
fn server_stream_send_pieces_refuses_a_chain_larger_than_the_cap_as_too_large() {
    let outbound = MpscQueue::<OutboundCmd>::with_pool(8, 2);
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let control = MpscQueue::<ControlEvent>::with_pool(4, 1);
    let budget = Arc::new(StreamTxBudget::new(10, None));
    let mut responder = make_responder(
        StreamToken::new(2, 1),
        CommunicationMethod::ServerStream,
        &outbound,
        &control,
        None,
        Arc::new(AtomicBool::new(false)),
    )
    .with_tx_budget(Some(Arc::clone(&budget)));
    let sender = responder
        .open_stream(ResponseHead::new(200))
        .expect("open_stream");
    assert!(matches!(
        out_rx.poll(),
        Some(OutboundCmd::OpenStream { .. })
    ));

    // 11 bytes can never fit a 10-byte cap: refused as TooLarge before any reservation.
    let refused = sender
        .send_pieces(PieceChain::single(Piece::from_static(b"12345678901")))
        .expect_err("a chain larger than the cap never fits");
    assert_eq!(refused.reason, RefuseReason::TooLarge);
    assert_eq!(refused.payload.len_bytes(), 11);
    assert_eq!(sender.unsent_bytes(), 0);
    assert!(out_rx.poll().is_none(), "nothing was enqueued");

    // Equal to the cap on an empty budget is accepted.
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"1234567890")))
        .expect("a chain equal to the cap fits an empty budget");
    assert_eq!(sender.unsent_bytes(), 10);

    // Fits the cap but not the free budget right now: still QueueFull, payload returned.
    let full = sender
        .send_pieces(PieceChain::single(Piece::from_static(b"x")))
        .expect_err("the budget is full for now");
    assert_eq!(full.reason, RefuseReason::QueueFull);
    assert_eq!(full.payload.len_bytes(), 1);
    assert_eq!(sender.unsent_bytes(), 10);

    // A closed budget says Closed, not TooLarge, even for a chain larger than the cap.
    budget.close();
    let closed = sender
        .send_pieces(PieceChain::single(Piece::from_static(b"12345678901")))
        .expect_err("a closed budget refuses");
    assert_eq!(closed.reason, RefuseReason::Closed);
    assert_eq!(closed.payload.len_bytes(), 11);
}

#[test]
fn client_send_pieces_refuses_a_chain_larger_than_the_limit_as_too_large() {
    let (_, outbound_producer, mut out_rx) = MpscQueue::<OutboundCmd>::with_pool_and_handles(8, 2);
    let budget = Arc::new(PendingByteBudget::new(8, None));
    let cancel = CancelHandle::new(Arc::new(AtomicBool::new(false)));
    let handle = ClientStreamHandle::with_byte_budget(
        StreamToken::new(4, 1),
        outbound_producer,
        cancel,
        None,
        Arc::clone(&budget),
    );

    let refused = handle
        .send_pieces(PieceChain::single(Piece::from_static(b"123456789")))
        .expect_err("a chain larger than the limit never fits");
    assert_eq!(refused.reason, RefuseReason::TooLarge);
    assert_eq!(refused.into_payload().len_bytes(), 9);
    assert_eq!(budget.pending(), 0);
    assert!(out_rx.poll().is_none(), "nothing was enqueued");

    handle
        .send_pieces(PieceChain::single(Piece::from_static(b"12345678")))
        .expect("a chain equal to the limit fits an empty budget");
    assert_eq!(budget.pending(), 8);

    // A closed budget says Closed, not TooLarge, even for a chain larger than the limit.
    budget.close();
    let closed = handle
        .send_pieces(PieceChain::single(Piece::from_static(b"123456789")))
        .expect_err("a closed budget refuses");
    assert_eq!(closed.reason, RefuseReason::Closed);
    assert_eq!(closed.into_payload().len_bytes(), 9);
}

#[test]
fn unanswered_server_stream_and_ordered_bidi_terminal_frames_emit_responder_dropped() {
    let mut manager = FrameManager::<(), HttpFrame<TestBehavior>>::with_capacity(8).unwrap();
    let outbound = MpscQueue::<OutboundCmd>::bounded(8);
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let control = MpscQueue::<ControlEvent>::with_pool(16, 2);
    let Some(mut ctrl_rx) = control.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let wake = Arc::new(CountingWake::default());

    // 1. Unanswered terminal ServerStream (ordered and unordered) emits ResponderDropped.
    for (idx, ordered) in [true, false].into_iter().enumerate() {
        let token = StreamToken::new(9, idx as u32 + 1);
        let responder = make_responder(
            token,
            CommunicationMethod::ServerStream,
            &outbound,
            &control,
            Some(wake.clone()),
            Arc::new(AtomicBool::new(false)),
        );
        let frame = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::NoResponse,
                method: CommunicationMethod::ServerStream,
                stream_token: token,
                stream_id_hash: 100 + idx as u64,
                ordered,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: None,
                rng_seed: 1,
                inbound: ServerInbound::Request {
                    head: RequestHead::new(Method::Get, Piece::from_static(b"/ss")),
                    body: PieceChain::empty(),
                    trailers: None,
                },
                responder,
                credit: None,
            },
        );
        DefaultExecutor::new().run(frame.into_box());
        assert!(out_rx.poll().is_none());
        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::FailFromFrame {
                token,
                origin: ServerErrorOrigin::ResponderDropped,
            }),
            "unanswered terminal ServerStream (ordered={ordered}) must emit ResponderDropped"
        );
    }

    // 2. Unanswered ordered Bidi: non-terminal frame does not emit, terminal frame emits ResponderDropped.
    let bidi_tok = StreamToken::new(9, 10);
    let bidi_state = ServerResponder::new_shared_state();
    let bidi_kill = Arc::new(AtomicBool::new(false));
    let bidi_cancel = CancelHandle::with_control(
        bidi_tok,
        Arc::clone(&bidi_kill),
        None,
        Some(wake.clone()),
        None,
    );
    let bidi_drain = DrainHandle::new(Arc::new(AtomicBool::new(false)), None);
    let r_open = ServerResponder::new(
        bidi_tok,
        CommunicationMethod::Bidi,
        outbound.producer(),
        control.producer(),
        Some(wake.clone()),
        bidi_cancel.clone(),
        bidi_drain.clone(),
        Arc::clone(&bidi_state),
    );
    let f_open = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::NoResponse,
            method: CommunicationMethod::Bidi,
            stream_token: bidi_tok,
            stream_id_hash: 110,
            ordered: true,
            end_of_stream: false,
            consumed_bytes: 0,
            kill_switch: Some(Arc::clone(&bidi_kill)),
            rng_seed: 2,
            inbound: ServerInbound::StreamOpen {
                head: RequestHead::new(Method::Post, Piece::from_static(b"/bidi")),
            },
            responder: r_open,
            credit: None,
        },
    );
    DefaultExecutor::new().run(f_open.into_box());
    assert!(
        ctrl_rx.poll().is_none(),
        "non-terminal ordered Bidi frame must not emit ResponderDropped"
    );

    let r_end = ServerResponder::new(
        bidi_tok,
        CommunicationMethod::Bidi,
        outbound.producer(),
        control.producer(),
        Some(wake.clone()),
        bidi_cancel,
        bidi_drain,
        Arc::clone(&bidi_state),
    );
    let f_end = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::NoResponse,
            method: CommunicationMethod::Bidi,
            stream_token: bidi_tok,
            stream_id_hash: 110,
            ordered: true,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: Some(bidi_kill),
            rng_seed: 3,
            inbound: ServerInbound::StreamData {
                pieces: PieceChain::empty(),
                end_stream: true,
            },
            responder: r_end,
            credit: None,
        },
    );
    DefaultExecutor::new().run(f_end.into_box());
    assert!(out_rx.poll().is_none());
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::FailFromFrame {
            token: bidi_tok,
            origin: ServerErrorOrigin::ResponderDropped,
        }),
        "unanswered terminal ordered Bidi frame must emit ResponderDropped"
    );

    // 3. Unanswered terminal unordered Bidi does not emit ResponderDropped (earlier frames may still run).
    let unordered_tok = StreamToken::new(9, 11);
    let r_unordered = make_responder(
        unordered_tok,
        CommunicationMethod::Bidi,
        &outbound,
        &control,
        Some(wake.clone()),
        Arc::new(AtomicBool::new(false)),
    );
    let f_unordered = checkout_http_frame(
        &mut manager,
        HttpFrameDispatch {
            context: TestBehavior::NoResponse,
            method: CommunicationMethod::Bidi,
            stream_token: unordered_tok,
            stream_id_hash: 111,
            ordered: false,
            end_of_stream: true,
            consumed_bytes: 0,
            kill_switch: None,
            rng_seed: 4,
            inbound: ServerInbound::StreamData {
                pieces: PieceChain::empty(),
                end_stream: true,
            },
            responder: r_unordered,
            credit: None,
        },
    );
    DefaultExecutor::new().run(f_unordered.into_box());
    assert!(
        ctrl_rx.poll().is_none(),
        "unordered Bidi terminal frame must not emit ResponderDropped"
    );

    // 4. Dead terminal ServerStream and ordered Bidi frames do not emit ResponderDropped.
    for (idx, method) in [CommunicationMethod::ServerStream, CommunicationMethod::Bidi]
        .into_iter()
        .enumerate()
    {
        let dead_kill = Arc::new(AtomicBool::new(true));
        let token = StreamToken::new(9, 20 + idx as u32);
        let responder = make_responder(
            token,
            method,
            &outbound,
            &control,
            Some(wake.clone()),
            Arc::clone(&dead_kill),
        );
        let frame = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::NoResponse,
                method,
                stream_token: token,
                stream_id_hash: 120 + idx as u64,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: Some(dead_kill),
                rng_seed: 5,
                inbound: ServerInbound::Empty,
                responder,
                credit: None,
            },
        );
        DefaultExecutor::new().run(frame.into_box());
        assert!(
            ctrl_rx.poll().is_none(),
            "dead terminal {method:?} frame must not emit ResponderDropped"
        );
    }
}

#[test]
fn answered_opened_or_detached_server_stream_and_ordered_bidi_do_not_emit_responder_dropped() {
    #[derive(Clone)]
    enum ReplyAction {
        OpenStream(Arc<MpscQueue<super::ServerStreamSender>>),
        Respond,
        SendError,
        Detach(Arc<MpscQueue<DetachedResponder>>),
        Noop,
    }

    impl HttpService for ReplyAction {
        fn classify(&self, _head: &RequestHead) -> RouteDecision {
            RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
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
                Self::OpenStream(q) => {
                    let sender = responder
                        .open_stream(ResponseHead::new(200))
                        .expect("open_stream");
                    let _ = q.producer().offer(sender);
                }
                Self::Respond => {
                    responder
                        .respond(
                            ResponseHead::new(200),
                            PieceChain::single(Piece::from_static(b"ok")),
                        )
                        .expect("respond");
                }
                Self::SendError => {
                    responder
                        .send_error(
                            422,
                            ServerErrorOrigin::HandlerFailed,
                            HeaderList::new(),
                            PieceChain::empty(),
                        )
                        .expect("send_error");
                }
                Self::Detach(q) => {
                    let detached = responder.take().expect("detach");
                    let _ = q.producer().offer(detached);
                }
                Self::Noop => {}
            }
            Ok(())
        }
    }

    let mut manager = FrameManager::<(), HttpFrame<ReplyAction>>::with_capacity(8).unwrap();
    let outbound = MpscQueue::<OutboundCmd>::with_pool(16, 2);
    let Some(mut out_rx) = outbound.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let control = MpscQueue::<ControlEvent>::with_pool(16, 2);
    let Some(mut ctrl_rx) = control.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let senders = Arc::new(MpscQueue::<super::ServerStreamSender>::with_pool(8, 1));
    let Some(mut senders_rx) = senders.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::with_pool(8, 1));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };

    let actions = [
        ReplyAction::OpenStream(Arc::clone(&senders)),
        ReplyAction::Respond,
        ReplyAction::SendError,
        ReplyAction::Detach(Arc::clone(&detached_q)),
    ];

    for (m_idx, method) in [CommunicationMethod::ServerStream, CommunicationMethod::Bidi]
        .into_iter()
        .enumerate()
    {
        for (a_idx, action) in actions.iter().cloned().enumerate() {
            let token = StreamToken::new(10 + m_idx as u32, a_idx as u32 + 1);
            let responder = make_responder(
                token,
                method,
                &outbound,
                &control,
                None,
                Arc::new(AtomicBool::new(false)),
            );
            let frame = checkout_http_frame(
                &mut manager,
                HttpFrameDispatch {
                    context: action,
                    method,
                    stream_token: token,
                    stream_id_hash: 200 + (m_idx * 10 + a_idx) as u64,
                    ordered: true,
                    end_of_stream: true,
                    consumed_bytes: 0,
                    kill_switch: None,
                    rng_seed: 1,
                    inbound: ServerInbound::Empty,
                    responder,
                    credit: None,
                },
            );
            DefaultExecutor::new().run(frame.into_box());
            assert!(
                ctrl_rx.poll().is_none(),
                "terminal {method:?} frame that handled response (action {a_idx}) must not emit ResponderDropped"
            );
            while out_rx.poll().is_some() {}
        }
    }

    // Ordered Bidi where StreamOpen opened the stream (or detached) and terminal StreamData is a noop.
    for (idx, open_action) in [
        ReplyAction::OpenStream(Arc::clone(&senders)),
        ReplyAction::Detach(Arc::clone(&detached_q)),
    ]
    .into_iter()
    .enumerate()
    {
        let token = StreamToken::new(12, idx as u32 + 1);
        let shared = ServerResponder::new_shared_state();
        let kill = Arc::new(AtomicBool::new(false));
        let cancel = CancelHandle::new(Arc::clone(&kill));
        let drain = DrainHandle::new(Arc::new(AtomicBool::new(false)), None);
        let r_open = ServerResponder::new(
            token,
            CommunicationMethod::Bidi,
            outbound.producer(),
            control.producer(),
            None,
            cancel.clone(),
            drain.clone(),
            Arc::clone(&shared),
        );
        let f_open = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: open_action,
                method: CommunicationMethod::Bidi,
                stream_token: token,
                stream_id_hash: 300 + idx as u64,
                ordered: true,
                end_of_stream: false,
                consumed_bytes: 0,
                kill_switch: Some(Arc::clone(&kill)),
                rng_seed: 1,
                inbound: ServerInbound::Empty,
                responder: r_open,
                credit: None,
            },
        );
        DefaultExecutor::new().run(f_open.into_box());

        let r_end = ServerResponder::new(
            token,
            CommunicationMethod::Bidi,
            outbound.producer(),
            control.producer(),
            None,
            cancel,
            drain,
            Arc::clone(&shared),
        );
        let f_end = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: ReplyAction::Noop,
                method: CommunicationMethod::Bidi,
                stream_token: token,
                stream_id_hash: 300 + idx as u64,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: Some(kill),
                rng_seed: 2,
                inbound: ServerInbound::Empty,
                responder: r_end,
                credit: None,
            },
        );
        DefaultExecutor::new().run(f_end.into_box());
        assert!(
            ctrl_rx.poll().is_none(),
            "ordered Bidi terminal noop after earlier open/detach must not emit ResponderDropped"
        );
    }

    // Complete held senders and respond on held detached responders so drops stay clean.
    while let Some(sender) = senders_rx.poll() {
        let _ = sender.complete();
    }
    while let Some(mut detached) = detached_rx.poll() {
        let _ = detached.respond(ResponseHead::new(200), PieceChain::empty());
    }
    assert!(ctrl_rx.poll().is_none());
}

#[test]
fn canceled_responder_alive_terminal_stream_aborted_does_not_emit_responder_dropped() {
    #[derive(Clone)]
    struct ObserveStreamAborted {
        executed: Arc<AtomicUsize>,
    }

    impl HttpService for ObserveStreamAborted {
        fn classify(&self, _head: &RequestHead) -> RouteDecision {
            RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
                ordered: true,
                max_body_bytes: None,
            }
        }

        fn execute_frame(
            &self,
            header: &mut FrameHeader,
            _method: CommunicationMethod,
            inbound: &mut ServerInbound,
            responder: &mut ServerResponder,
        ) -> Result<(), FrameError> {
            assert!(
                header.is_alive(),
                "StreamAborted frame must run with an alive header"
            );
            assert!(matches!(
                inbound,
                ServerInbound::StreamAborted {
                    reason: StreamAbortReason::PeerClosed
                }
            ));
            assert!(
                responder.is_canceled(),
                "responder must observe cancellation before do_finally"
            );
            assert!(
                responder.is_pending(),
                "responder must still be pending before do_finally"
            );
            self.executed.fetch_add(1, Ordering::AcqRel);
            Ok(())
        }
    }

    let mut manager =
        FrameManager::<(), HttpFrame<ObserveStreamAborted>>::with_capacity(4).unwrap();
    let (_, outbound_producer, mut out_rx) = MpscQueue::<OutboundCmd>::bounded_with_handles(8);
    let (_, control_producer, mut ctrl_rx) =
        MpscQueue::<ControlEvent>::with_pool_and_handles(16, 2);
    let wake = Arc::new(CountingWake::default());

    for (idx, (method, ordered)) in [
        (CommunicationMethod::ServerStream, true),
        (CommunicationMethod::ServerStream, false),
        (CommunicationMethod::Bidi, true),
    ]
    .into_iter()
    .enumerate()
    {
        let token = StreamToken::new(13, idx as u32 + 1);
        let shared = ServerResponder::new_shared_state();
        let cancel_kill = Arc::new(AtomicBool::new(false));
        let cancel = CancelHandle::with_control(token, cancel_kill, None, None, None);
        cancel.cancel();
        let drain = DrainHandle::new(Arc::new(AtomicBool::new(false)), None);
        let responder = ServerResponder::new(
            token,
            method,
            outbound_producer.clone(),
            control_producer.clone(),
            Some(wake.clone()),
            cancel,
            drain,
            Arc::clone(&shared),
        );
        let executed = Arc::new(AtomicUsize::new(0));
        let frame = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: ObserveStreamAborted {
                    executed: Arc::clone(&executed),
                },
                method,
                stream_token: token,
                stream_id_hash: 400 + idx as u64,
                ordered,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: Some(Arc::new(AtomicBool::new(false))),
                rng_seed: 1,
                inbound: ServerInbound::StreamAborted {
                    reason: StreamAbortReason::PeerClosed,
                },
                responder,
                credit: None,
            },
        );
        DefaultExecutor::new().run(frame.into_box());
        assert_eq!(
            executed.load(Ordering::Acquire),
            1,
            "alive terminal {method:?} (ordered={ordered}) StreamAborted frame must execute"
        );
        assert_eq!(
            shared.load(Ordering::Acquire),
            RESPONDER_PENDING,
            "canceled {method:?} (ordered={ordered}) responder must not transition to failed"
        );
        assert!(out_rx.poll().is_none());
        assert!(
            ctrl_rx.poll().is_none(),
            "canceled alive terminal {method:?} (ordered={ordered}) frame must not emit ResponderDropped"
        );
        assert_eq!(wake.wakes.load(Ordering::Acquire), 0);
    }
}
