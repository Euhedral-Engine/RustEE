#![allow(
    clippy::disallowed_types,
    reason = "test fixtures record pushed frames and lock outcomes"
)]

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_media::fake::{FakeVideoEncoder, FakeVideoEncoderConfig};
use euhedral_media::lock_runner::FailedLockDisposition;
use euhedral_media::{
    BitstreamLockRunner, BitstreamLocker, ColorInfo, CompletionClock, CompletionClockConfig,
    EncodeConfig, EncodeInput, EncodeMeta, EncodePreset, EncodeSession, EncodeStatus, EncodeTuning,
    IntraRefreshConfig, KeyFrameLockRunner, LockOutcome, LockRequest, LockedFrame, MediaBuf,
    MediaBufPool, MediaError, MultiPassMode, PixelFormat, RateControl, Rational, SplitFrameMode,
    Timestamp, VideoCodec, VideoEncoder,
};

fn test_encode_config(buffers: usize) -> EncodeConfig {
    EncodeConfig {
        codec: VideoCodec::H264,
        width: 1920,
        height: 1080,
        pixel_format: PixelFormat::Nv12,
        rate: Rational::new(60, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::LowLatency,
        rate_control: RateControl::Cbr {
            bitrate_kbps: 8_000,
        },
        vbv_seconds: 0.5,
        gop_length: 60,
        b_frames: 0,
        repeat_headers_on_idr: true,
        split_frame: SplitFrameMode::Auto,
        multipass: MultiPassMode::Disabled,
        bitstream_buffers: buffers,
        lookahead_depth: 0,
        extra_output_delay: 0,
        intra_refresh: None,
    }
}

fn host_input(tag: u8) -> EncodeInput {
    EncodeInput::Host {
        width: 16,
        height: 16,
        stride: 16,
        pixel_format: PixelFormat::Nv12,
        data: MediaBuf::from_vec(vec![tag; 16]),
    }
}

/// Minimal inline test runner that accepts one request at a time and runs it on demand.
struct RecordingRunner {
    accept: AtomicBool,
    pending: Mutex<Option<LockRequest>>,
}

impl RecordingRunner {
    fn new(accept: bool) -> Self {
        Self {
            accept: AtomicBool::new(accept),
            pending: Mutex::new(None),
        }
    }

    fn set_accept(&self, accept: bool) {
        self.accept.store(accept, Ordering::Release);
    }

    fn run_pending(&self) -> bool {
        let req = self.pending.lock().expect("lock").take();
        let Some(req) = req else {
            return false;
        };
        let mut buf = req.buf_pool.acquire();
        let (result, lock_wait, pts, idr) = match req
            .locker
            .lock_bitstream(req.buffer_index, buf.as_mut_vec())
        {
            Ok(locked) => (
                Ok(euhedral_media::AccessUnit {
                    pts: locked.pts,
                    key: locked.idr,
                    data: buf,
                }),
                locked.wait,
                locked.pts,
                locked.idr,
            ),
            Err(err) => (Err(err), Duration::ZERO, req.pts, req.idr),
        };
        (req.on_done)(LockOutcome {
            tag: req.tag,
            pts,
            buffer_index: req.buffer_index,
            idr,
            result,
            lock_wait,
        });
        true
    }
}

impl BitstreamLockRunner for RecordingRunner {
    fn try_submit(&self, req: LockRequest) -> Result<(), LockRequest> {
        if !self.accept.load(Ordering::Acquire) {
            return Err(req);
        }
        let mut slot = self.pending.lock().expect("lock");
        if slot.is_some() {
            return Err(req);
        }
        *slot = Some(req);
        Ok(())
    }

    fn is_idle(&self) -> bool {
        self.pending.lock().expect("lock").is_none()
    }
}

/// Captures frames pushed by a `LatticeSource` for deterministic execution through `DefaultExecutor`.
struct CaptureReceiver {
    pushed: Mutex<Vec<FrameBox>>,
    completed: AtomicBool,
    errors: AtomicUsize,
}

impl CaptureReceiver {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            pushed: Mutex::new(Vec::new()),
            completed: AtomicBool::new(false),
            errors: AtomicUsize::new(0),
        })
    }

    fn pop_frame(&self) -> Option<FrameBox> {
        let mut list = self.pushed.lock().expect("lock");
        if list.is_empty() {
            None
        } else {
            Some(list.remove(0))
        }
    }

    fn pushed_len(&self) -> usize {
        self.pushed.lock().expect("lock").len()
    }
}

impl LatticeTerminal for CaptureReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for CaptureReceiver {
    fn push(&self, frame: FrameBox) {
        self.pushed.lock().expect("lock").push(frame);
    }

    fn on_complete(&self) {
        self.completed.store(true, Ordering::Release);
    }

    fn on_error(&self, _error: Failure) {
        self.errors.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn encode_config_validation_refuses_invalid_values() {
    let base = test_encode_config(2);
    assert!(base.validate().is_ok());

    let mut bad = base.clone();
    bad.width = 0;
    assert!(matches!(bad.validate(), Err(MediaError::InvalidConfig(_))));

    let mut bad = base.clone();
    bad.rate = Rational::new(0, 1);
    assert!(matches!(bad.validate(), Err(MediaError::InvalidConfig(_))));

    let mut bad = base.clone();
    bad.rate_control = RateControl::Cbr { bitrate_kbps: 0 };
    assert!(matches!(bad.validate(), Err(MediaError::InvalidConfig(_))));

    let mut bad = base.clone();
    bad.rate_control = RateControl::Vbr {
        average_kbps: 5000,
        max_kbps: 4000,
        target_quality: 20,
        max_qp: 40,
    };
    assert!(matches!(bad.validate(), Err(MediaError::InvalidConfig(_))));

    let mut bad = base.clone();
    bad.vbv_seconds = f32::NAN;
    assert!(matches!(bad.validate(), Err(MediaError::InvalidConfig(_))));

    let mut bad = base.clone();
    bad.bitstream_buffers = 0;
    assert!(matches!(bad.validate(), Err(MediaError::InvalidConfig(_))));
}

#[test]
fn encode_session_two_key_discipline_avoids_deadlock_when_buffers_fill() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let buf_pool = Arc::new(MediaBufPool::new(8, 256).expect("pool"));

    let idr_clock = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(6),
        margin: Duration::from_millis(1),
        floor: Duration::from_millis(1),
        slow_threshold: Duration::from_micros(300),
        fall_alpha: 0.25,
        interval: None,
    })
    .expect("idr clock");
    let p_clock = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(2),
        margin: Duration::from_micros(500),
        floor: Duration::from_micros(500),
        slow_threshold: Duration::from_micros(300),
        fall_alpha: 0.25,
        interval: None,
    })
    .expect("p clock");

    let encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig {
        idr_lock_wait: Duration::from_millis(1),
        p_lock_wait: Duration::from_micros(50),
        headers: vec![0, 0, 0, 1, 0x67, 0x64],
    });
    let mut session = EncodeSession::new(encoder, buf_pool, idr_clock, p_clock);
    let headers = session
        .configure(&test_encode_config(2))
        .expect("configure")
        .to_vec();
    assert_eq!(headers, vec![0, 0, 0, 1, 0x67, 0x64]);
    assert_eq!(session.free_buffer_count(), 2);

    let t0 = clock.now();
    // Fill all 2 bitstream buffers: frame 0 (IDR) and frame 1 (P).
    assert_eq!(
        session
            .submit(
                host_input(1),
                EncodeMeta {
                    tag: 1,
                    pts: Timestamp(0),
                    force_idr: false,
                },
                t0,
            )
            .expect("submit 0"),
        EncodeStatus::Queued
    );
    assert_eq!(
        session
            .submit(
                host_input(2),
                EncodeMeta {
                    tag: 2,
                    pts: Timestamp(1),
                    force_idr: false,
                },
                t0,
            )
            .expect("submit 1"),
        EncodeStatus::Queued
    );
    assert_eq!(session.free_buffer_count(), 0);
    assert_eq!(session.pending_lock_count(), 2);

    // 3rd submit refuses with Busy and returns EncodeInput untouched.
    let (returned, err) = session
        .submit(
            host_input(3),
            EncodeMeta {
                tag: 3,
                pts: Timestamp(2),
                force_idr: false,
            },
            t0,
        )
        .unwrap_err();
    assert_eq!(err, MediaError::Busy);
    match returned {
        EncodeInput::Host { ref data, .. } => assert_eq!(data.as_slice(), &[3u8; 16]),
        _ => panic!("expected Host input returned untouched"),
    }

    // Locks still proceed independently via pump_locks!
    let runner = RecordingRunner::new(false);
    // Before due_at (t0 + 7ms), pump_locks does not dispatch.
    assert!(!session.pump_locks(t0 + Duration::from_millis(5), &runner, |_| {}));

    // At due_at, a refusing custom runner leaves the head pending.
    let idr_due = session.next_lock_due().expect("idr due");
    assert_eq!(idr_due.duration_since(t0), Duration::from_millis(7));
    assert!(!session.pump_locks(idr_due, &runner, |_| {}));
    assert_eq!(session.pending_lock_count(), 2);

    // Allow runner to accept: dispatches IDR lock, completes it, frees buffer, and unblocks submit!
    runner.set_accept(true);
    let outcomes = Arc::new(Mutex::new(Vec::<LockOutcome>::new()));
    let sink = Arc::clone(&outcomes);
    assert!(session.pump_locks(idr_due, &runner, move |outcome| {
        sink.lock().expect("lock").push(outcome);
    }));
    assert!(runner.run_pending());

    let done0 = outcomes.lock().expect("lock").remove(0);
    assert!(done0.idr);
    assert_eq!(done0.tag, 1);
    assert_eq!(done0.lock_wait, Duration::from_millis(1));
    let done0 = session.on_lock_done(done0);
    assert!(done0.result.is_ok());
    assert_eq!(session.free_buffer_count(), 1);
    // IDR overshoot (1ms >= 300us) raised idr_clock from 6ms to 7ms.
    assert_eq!(session.idr_clock().estimate(), Duration::from_millis(7));
    // P clock stayed untouched at 2ms.
    assert_eq!(session.p_clock().estimate(), Duration::from_millis(2));

    // Submit 3 now succeeds using the freed buffer!
    assert_eq!(
        session
            .submit(
                returned,
                EncodeMeta {
                    tag: 3,
                    pts: Timestamp(2),
                    force_idr: false,
                },
                idr_due,
            )
            .expect("submit 3 unblocked"),
        EncodeStatus::Queued
    );

    // P frame chained behind IDR (t0 + 6ms + 2ms + 0.5ms = t0 + 8.5ms).
    let p_due = session.next_lock_due().expect("p due");
    assert_eq!(
        p_due.duration_since(t0),
        Duration::from_millis(8) + Duration::from_micros(500)
    );
    let sink = Arc::clone(&outcomes);
    assert!(session.pump_locks(p_due, &runner, move |outcome| {
        sink.lock().expect("lock").push(outcome);
    }));
    assert!(runner.run_pending());
    let done1 = session.on_lock_done(outcomes.lock().expect("lock").remove(0));
    assert!(!done1.idr);
    assert_eq!(done1.tag, 2);
    // Fast P lock (50us < 300us) decayed p_clock below 2ms toward 500us floor.
    assert!(session.p_clock().estimate() < Duration::from_millis(2));

    // Dynamic bitrate reconfiguration is validated and forwarded.
    let new_rc = RateControl::Vbr {
        average_kbps: 10_000,
        max_kbps: 15_000,
        target_quality: 22,
        max_qp: 36,
    };
    session.reconfigure_bitrate(new_rc).expect("reconfigure ok");
    assert_eq!(session.encoder().reconfigured_rate_controls(), &[new_rc]);
}

#[test]
fn key_frame_lock_runner_lattice_source_pull_request_recycle_and_graceful_complete() {
    let key_id: u64 = 0x5EED_CAFE_1234_5678;
    let runner = KeyFrameLockRunner::new(key_id);
    assert_eq!(runner.key_frame_id(), key_id);
    assert!(runner.is_idle());

    let receiver = CaptureReceiver::new();
    Arc::clone(&runner).add_downstream(receiver.clone());

    let buf_pool = Arc::new(MediaBufPool::new(4, 128).expect("pool"));
    let mut encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig::default());
    encoder
        .configure(&test_encode_config(2))
        .expect("configure");
    let locker = encoder.locker();

    // Submit two frames to the fake encoder so buffers 0 and 1 hold payloads.
    encoder
        .submit(
            host_input(0xAA),
            EncodeMeta {
                tag: 101,
                pts: Timestamp(1000),
                force_idr: true,
            },
            0,
        )
        .expect("enc 0");
    encoder
        .submit(
            host_input(0xBB),
            EncodeMeta {
                tag: 102,
                pts: Timestamp(2000),
                force_idr: false,
            },
            1,
        )
        .expect("enc 1");

    let step = StepClock::new();
    let now = Clock::stepped(step).now();
    let outcomes = Arc::new(Mutex::new(Vec::<LockOutcome>::new()));

    // First try_submit takes the key frame from KeySlot and stages it.
    let sink = Arc::clone(&outcomes);
    let req0 = LockRequest {
        tag: 101,
        pts: Timestamp(1000),
        buffer_index: 0,
        idr: true,
        due_at: now,
        locker: Arc::clone(&locker),
        buf_pool: Arc::clone(&buf_pool),
        on_done: Box::new(move |o| sink.lock().expect("lock").push(o)),
    };
    runner.try_submit(req0).expect("first submit accepted");
    assert!(!runner.is_idle());

    // While key is away, a second try_submit is refused untouched.
    let req1 = LockRequest {
        tag: 102,
        pts: Timestamp(2000),
        buffer_index: 1,
        idr: false,
        due_at: now,
        locker: Arc::clone(&locker),
        buf_pool: Arc::clone(&buf_pool),
        on_done: Box::new(|_| {}),
    };
    let returned = runner.try_submit(req1).unwrap_err();
    assert_eq!(returned.tag, 102);
    assert_eq!(returned.buffer_index, 1);

    // LatticeSource::pull stops at the ordered key frame and hands out 0 frames.
    let mut pulled = Vec::new();
    let count = runner.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(count, 0);
    assert!(pulled.is_empty());

    // LatticeSource::request pushes the ordered key frame to downstream.
    runner.request(1);
    assert_eq!(receiver.pushed_len(), 1);
    let frame0 = receiver.pop_frame().expect("pushed key frame");
    assert!(frame0.header().is_ordered(), "key frame must stay ordered");
    assert_eq!(frame0.header().id_hash(), key_id);
    assert_eq!(frame0.header().routing_hash(), key_id);

    // DefaultExecutor runs execute + do_finally and recycles the frame back into KeySlot.
    let executor = DefaultExecutor::new();
    executor.run(frame0);
    assert!(runner.is_idle(), "key frame must recycle back to KeySlot");
    {
        let mut done = outcomes.lock().expect("lock");
        assert_eq!(done.len(), 1);
        let o = done.remove(0);
        assert_eq!(o.tag, 101);
        assert!(o.idr);
        let au = o.result.expect("access unit");
        assert_eq!(au.pts, Timestamp(1000));
        assert!(au.key);
        assert!(!au.data.is_empty());
    }

    // Register on_complete and test complete_gracefully while a second request is in flight.
    let events = Arc::new(Mutex::new(Vec::<&'static str>::new()));
    let ev_complete = Arc::clone(&events);
    assert!(
        runner
            .on_complete(Box::new(move || {
                ev_complete.lock().expect("lock").push("complete");
            }))
            .is_ok(),
        "on_complete registered"
    );
    // Second on_complete registration is refused untouched.
    assert!(runner.on_complete(Box::new(|| {})).is_err());

    let ev_done = Arc::clone(&events);
    let sink = Arc::clone(&outcomes);
    let req2 = LockRequest {
        tag: 102,
        pts: Timestamp(2000),
        buffer_index: 1,
        idr: false,
        due_at: now,
        locker: Arc::clone(&locker),
        buf_pool: Arc::clone(&buf_pool),
        on_done: Box::new(move |o| {
            ev_done.lock().expect("lock").push("on_done");
            sink.lock().expect("lock").push(o);
        }),
    };
    runner.try_submit(req2).expect("recycled key accepts req2");

    // Graceful completion waits for the in-flight lock to finish, while refusing new submits.
    runner.complete_gracefully();
    assert!(!runner.is_complete());
    assert!(!receiver.completed.load(Ordering::Acquire));

    let refused_after_drain = LockRequest {
        tag: 103,
        pts: Timestamp(3000),
        buffer_index: 0,
        idr: false,
        due_at: now,
        locker,
        buf_pool,
        on_done: Box::new(|_| {}),
    };
    assert!(runner.try_submit(refused_after_drain).is_err());

    // Push and execute the in-flight frame; on_done fires before source completion.
    runner.request(1);
    let frame1 = receiver.pop_frame().expect("in-flight frame pushed");
    assert!(frame1.header().is_ordered());
    assert_eq!(frame1.header().routing_hash(), key_id);
    executor.run(frame1);

    assert!(runner.is_complete());
    assert!(receiver.completed.load(Ordering::Acquire));
    assert_eq!(*events.lock().expect("lock"), vec!["on_done", "complete"]);
    assert_eq!(outcomes.lock().expect("lock").len(), 1);
}

#[test]
fn key_frame_lock_runner_handles_killed_and_dropped_frames_without_losing_slot() {
    let key_id: u64 = 0x1122_3344_5566_7788;
    let runner = KeyFrameLockRunner::new(key_id);
    let receiver = CaptureReceiver::new();
    Arc::clone(&runner).add_downstream(receiver.clone());

    let buf_pool = Arc::new(MediaBufPool::new(4, 128).expect("pool"));
    let mut encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig::default());
    encoder
        .configure(&test_encode_config(2))
        .expect("configure");
    let locker = encoder.locker();
    let now = Clock::stepped(StepClock::new()).now();

    // 1. Frame whose kill_switch fires before execute delivers an error outcome and recycles.
    let killed_outcome = Arc::new(Mutex::new(None));
    let sink = Arc::clone(&killed_outcome);
    runner
        .try_submit(LockRequest {
            tag: 201,
            pts: Timestamp(10),
            buffer_index: 0,
            idr: true,
            due_at: now,
            locker: Arc::clone(&locker),
            buf_pool: Arc::clone(&buf_pool),
            on_done: Box::new(move |o| *sink.lock().expect("lock") = Some(o)),
        })
        .expect("submit killed");
    runner.request(1);
    let mut frame = receiver.pop_frame().expect("frame pushed");
    let ks = Arc::new(AtomicBool::new(true));
    assert!(frame.header_mut().lend_kill_switch(ks));
    DefaultExecutor::new().run(frame);

    assert!(runner.is_idle(), "killed frame must recycle key");
    let outcome = killed_outcome
        .lock()
        .expect("lock")
        .take()
        .expect("on_done called for killed frame");
    assert_eq!(outcome.tag, 201);
    assert!(matches!(outcome.result, Err(MediaError::DeviceLost(_))));

    // 2. Frame dropped without executing replaces the key via KeySlot::home_replacement.
    runner
        .try_submit(LockRequest {
            tag: 202,
            pts: Timestamp(20),
            buffer_index: 0,
            idr: false,
            due_at: now,
            locker: Arc::clone(&locker),
            buf_pool: Arc::clone(&buf_pool),
            on_done: Box::new(|_| {}),
        })
        .expect("submit dropped");
    runner.request(1);
    let dropped_frame = receiver.pop_frame().expect("frame pushed");
    drop(dropped_frame);

    assert!(
        runner.is_idle(),
        "dropped frame must replace key in KeySlot"
    );
    // A follow-up submit succeeds using the replacement key.
    encoder
        .submit(
            host_input(0xCC),
            EncodeMeta {
                tag: 203,
                pts: Timestamp(30),
                force_idr: true,
            },
            0,
        )
        .expect("enc");
    let recovered = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&recovered);
    runner
        .try_submit(LockRequest {
            tag: 203,
            pts: Timestamp(30),
            buffer_index: 0,
            idr: true,
            due_at: now,
            locker,
            buf_pool,
            on_done: Box::new(move |o| {
                assert!(o.result.is_ok());
                flag.store(true, Ordering::Release);
            }),
        })
        .expect("replacement key accepts submit");
    runner.request(1);
    DefaultExecutor::new().run(receiver.pop_frame().expect("recovered frame"));
    assert!(recovered.load(Ordering::Acquire));
}

#[test]
fn encode_session_mark_input_consumed_reanchors_due_at() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let buf_pool = Arc::new(MediaBufPool::new(4, 128).expect("pool"));
    let idr_clock = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(5),
        margin: Duration::from_millis(1),
        floor: Duration::from_millis(1),
        slow_threshold: Duration::from_millis(1),
        fall_alpha: 0.25,
        interval: None,
    })
    .expect("idr");
    let p_clock = CompletionClock::new(CompletionClockConfig::default()).expect("p");
    let mut session = EncodeSession::new(
        FakeVideoEncoder::new(FakeVideoEncoderConfig::default()),
        buf_pool,
        idr_clock,
        p_clock,
    );
    session
        .configure(&test_encode_config(2))
        .expect("configure");

    let t0 = clock.now();
    session
        .submit(
            host_input(7),
            EncodeMeta {
                tag: 55,
                pts: Timestamp(0),
                force_idr: true,
            },
            t0,
        )
        .expect("submit");
    let initial_due = session.next_lock_due().expect("initial due");
    assert_eq!(initial_due.duration_since(t0), Duration::from_millis(6));

    // Input consumed 10ms later -> due_at shifts forward to t0 + 10ms + 5ms + 1ms = t0 + 16ms.
    assert!(session.mark_input_consumed(55, t0 + Duration::from_millis(10)));
    assert!(!session.mark_input_consumed(999, t0 + Duration::from_millis(10)));
    let updated_due = session.next_lock_due().expect("updated due");
    assert_eq!(updated_due.duration_since(t0), Duration::from_millis(16));
}

#[test]
fn encode_session_mark_input_consumed_is_idempotent_and_preserves_fifo() {
    let step = StepClock::new();
    let clock = Clock::stepped(step);
    let buf_pool = Arc::new(MediaBufPool::new(4, 128).expect("pool"));
    let idr_clock = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(6),
        margin: Duration::from_millis(1),
        floor: Duration::from_millis(1),
        slow_threshold: Duration::from_millis(1),
        fall_alpha: 0.25,
        interval: None,
    })
    .expect("idr");
    let p_clock = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(2),
        margin: Duration::from_micros(500),
        floor: Duration::from_micros(500),
        slow_threshold: Duration::from_millis(1),
        fall_alpha: 0.25,
        interval: None,
    })
    .expect("p");
    let mut session = EncodeSession::new(
        FakeVideoEncoder::new(FakeVideoEncoderConfig::default()),
        buf_pool,
        idr_clock,
        p_clock,
    );
    session
        .configure(&test_encode_config(3))
        .expect("configure");

    let t0 = clock.now();
    // Submit Frame 1 (IDR: finish t0+6ms, due t0+7ms) and Frame 2 (P: finish t0+8ms, due t0+8.5ms).
    session
        .submit(
            host_input(1),
            EncodeMeta {
                tag: 1,
                pts: Timestamp(0),
                force_idr: true,
            },
            t0,
        )
        .expect("submit 1");
    session
        .submit(
            host_input(2),
            EncodeMeta {
                tag: 2,
                pts: Timestamp(1),
                force_idr: false,
            },
            t0,
        )
        .expect("submit 2");

    // Calling mark_input_consumed(1, t0) when t0 < device_free must NOT double-count Frame 1.
    assert!(session.mark_input_consumed(1, t0));
    assert_eq!(
        session.next_lock_due().expect("due 1").duration_since(t0),
        Duration::from_millis(7)
    );
    // Repeated call with same (tag, now) is idempotent.
    assert!(session.mark_input_consumed(1, t0));
    assert_eq!(
        session
            .next_lock_due()
            .expect("due 1 repeat")
            .duration_since(t0),
        Duration::from_millis(7)
    );

    // Shifting Frame 1 forward to t0 + 10ms re-chains Frame 2 behind it (FIFO preserved).
    assert!(session.mark_input_consumed(1, t0 + Duration::from_millis(10)));
    let due1 = session.next_lock_due().expect("due 1 shifted");
    assert_eq!(due1.duration_since(t0), Duration::from_millis(17));

    // Dispatch Frame 1 at due1 and check Frame 2's due_at is >= due1 (t0 + 18.5ms).
    let runner = RecordingRunner::new(true);
    assert!(session.pump_locks(due1, &runner, |_| {}));
    let due2 = session.next_lock_due().expect("due 2 rechained");
    assert!(due2 >= due1, "FIFO order violated: {due2:?} < {due1:?}");
    assert_eq!(
        due2.duration_since(t0),
        Duration::from_millis(18) + Duration::from_micros(500)
    );
}

#[test]
fn encode_session_flush_and_duplicate_on_lock_done_preserve_buffer_ownership() {
    let step = StepClock::new();
    let clock = Clock::stepped(step);
    let buf_pool = Arc::new(MediaBufPool::new(8, 128).expect("pool"));
    let idr_clock = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(4),
        margin: Duration::from_millis(1),
        floor: Duration::from_millis(1),
        slow_threshold: Duration::from_micros(200),
        fall_alpha: 0.25,
        interval: None,
    })
    .expect("idr");
    let p_clock = CompletionClock::new(CompletionClockConfig::default()).expect("p");
    let encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig {
        idr_lock_wait: Duration::from_millis(10),
        p_lock_wait: Duration::from_micros(50),
        headers: vec![0, 0, 0, 1, 0x67],
    });
    let mut session = EncodeSession::new(encoder, buf_pool, idr_clock, p_clock);
    session
        .configure(&test_encode_config(2))
        .expect("configure");

    let t0 = clock.now();
    // Submit tag 1 (buf 0) and tag 2 (buf 1).
    session
        .submit(
            host_input(1),
            EncodeMeta {
                tag: 1,
                pts: Timestamp(0),
                force_idr: true,
            },
            t0,
        )
        .expect("submit 1");
    session
        .submit(
            host_input(2),
            EncodeMeta {
                tag: 2,
                pts: Timestamp(1),
                force_idr: false,
            },
            t0,
        )
        .expect("submit 2");
    assert_eq!(session.free_buffer_count(), 0);

    // Dispatch tag 1 (buf 0) to runner while tag 2 (buf 1) stays queued.
    let runner = RecordingRunner::new(true);
    let outcomes = Arc::new(Mutex::new(Vec::<LockOutcome>::new()));
    let sink = Arc::clone(&outcomes);
    let due1 = session.next_lock_due().expect("due 1");
    assert!(session.pump_locks(due1, &runner, move |o| {
        sink.lock().expect("lock").push(o);
    }));
    // Run the worker lock now so the stale outcome is ready, BEFORE calling on_lock_done.
    assert!(runner.run_pending());
    let stale_outcome = outcomes.lock().expect("lock").remove(0);
    assert_eq!(stale_outcome.buffer_index, 0);
    assert_eq!(stale_outcome.tag, 1);

    // Flush while buf 0 is still Dispatched: only Queued buf 1 returns to free_buffers!
    session.flush().expect("flush");
    assert_eq!(session.free_buffer_count(), 1);
    assert_eq!(session.pending_lock_count(), 0);

    // Post-flush submit takes buf 1 (never overwriting dispatched buf 0).
    session
        .submit(
            host_input(3),
            EncodeMeta {
                tag: 3,
                pts: Timestamp(10),
                force_idr: true,
            },
            t0 + Duration::from_millis(20),
        )
        .expect("post-flush submit");
    assert_eq!(session.free_buffer_count(), 0);

    // Delivering stale_outcome returns buf 0 cleanly WITHOUT perturbing reset idr_clock (4ms).
    let stale_buf = stale_outcome.buffer_index;
    let stale_tag = stale_outcome.tag;
    let _ = session.on_lock_done(stale_outcome);
    assert_eq!(session.free_buffer_count(), 1);
    assert_eq!(
        session.idr_clock().estimate(),
        Duration::from_millis(4),
        "stale post-flush outcome must not perturb reset completion clock"
    );

    // Duplicate on_lock_done for (buf 0, tag 1) is ignored and must not duplicate free_buffers.
    let dup = LockOutcome {
        tag: stale_tag,
        pts: Timestamp(0),
        buffer_index: stale_buf,
        idr: true,
        result: Ok(euhedral_media::AccessUnit {
            pts: Timestamp(0),
            key: true,
            data: MediaBuf::from_slice(&[1, 2]),
        }),
        lock_wait: Duration::from_millis(50),
    };
    let _ = session.on_lock_done(dup);
    assert_eq!(session.free_buffer_count(), 1);
    assert_eq!(session.idr_clock().estimate(), Duration::from_millis(4));
}

#[test]
fn key_frame_lock_runner_complete_cancels_staged_and_unwind_completes_gracefully() {
    let key_id: u64 = 0xAABB_CCDD_EEFF_0011;
    let runner = KeyFrameLockRunner::new(key_id);
    let receiver = CaptureReceiver::new();
    Arc::clone(&runner).add_downstream(receiver.clone());

    let buf_pool = Arc::new(MediaBufPool::new(4, 128).expect("pool"));
    let mut encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig::default());
    encoder
        .configure(&test_encode_config(2))
        .expect("configure");
    let locker = encoder.locker();
    let now = Clock::stepped(StepClock::new()).now();

    // 1. Calling complete() with a staged request must invoke on_done(Err(DeviceLost)) and return key.
    let canceled = Arc::new(Mutex::new(None));
    let sink = Arc::clone(&canceled);
    runner
        .try_submit(LockRequest {
            tag: 301,
            pts: Timestamp(100),
            buffer_index: 0,
            idr: true,
            due_at: now,
            locker: Arc::clone(&locker),
            buf_pool: Arc::clone(&buf_pool),
            on_done: Box::new(move |o| *sink.lock().expect("lock") = Some(o)),
        })
        .expect("staged");
    assert!(!runner.is_idle());

    runner.complete();
    assert!(runner.is_complete());
    assert!(runner.is_idle());
    let outcome = canceled
        .lock()
        .expect("lock")
        .take()
        .expect("staged request must receive on_done on complete()");
    assert_eq!(outcome.tag, 301);
    assert!(matches!(outcome.result, Err(MediaError::DeviceLost(_))));

    // 2. If on_done panics during graceful completion, FinishGuard still completes the runner.
    let runner2 = KeyFrameLockRunner::new(key_id + 1);
    let receiver2 = CaptureReceiver::new();
    Arc::clone(&runner2).add_downstream(receiver2.clone());
    let completed = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&completed);
    assert!(
        runner2
            .on_complete(Box::new(move || {
                flag.store(true, Ordering::Release);
            }))
            .is_ok()
    );
    encoder
        .submit(
            host_input(0x55),
            EncodeMeta {
                tag: 302,
                pts: Timestamp(200),
                force_idr: true,
            },
            0,
        )
        .expect("enc");
    let on_done_called = Arc::new(AtomicBool::new(false));
    let called_flag = Arc::clone(&on_done_called);
    runner2
        .try_submit(LockRequest {
            tag: 302,
            pts: Timestamp(200),
            buffer_index: 0,
            idr: true,
            due_at: now,
            locker,
            buf_pool,
            on_done: Box::new(move |_| {
                called_flag.store(true, Ordering::Release);
                panic!("simulated callback panic");
            }),
        })
        .expect("submit 302");
    runner2.complete_gracefully();
    assert!(!runner2.is_complete());
    runner2.request(1);
    let frame = receiver2.pop_frame().expect("frame pushed");
    // DefaultExecutor contains the panic from `do_finally`; `FinishGuard` runs during unwinding
    // so graceful shutdown still completes and the key stays homed.
    DefaultExecutor::new().run(frame);
    assert!(on_done_called.load(Ordering::Acquire));
    assert!(runner2.is_idle(), "key must be homed before on_done panics");
    assert!(
        runner2.is_complete(),
        "graceful shutdown must complete even if on_done unwinds"
    );
    assert!(completed.load(Ordering::Acquire));
    assert!(receiver2.completed.load(Ordering::Acquire));
}

#[test]
fn encode_config_validates_intra_refresh_bounds_and_b_frames() {
    let ir = IntraRefreshConfig::new(20, 4);
    assert_eq!(ir.period, 20);
    assert_eq!(ir.count, 4);
    assert!(ir.recovery_point_sei);
    assert_eq!(ir.validate(), Ok(()));

    let ir_no_sei = ir.with_recovery_point_sei(false);
    assert!(!ir_no_sei.recovery_point_sei);
    assert_eq!(ir_no_sei.validate(), Ok(()));

    let valid = test_encode_config(2).with_intra_refresh(ir);
    assert_eq!(valid.intra_refresh, Some(ir));
    assert_eq!(valid.validate(), Ok(()));

    // count == 0 is refused.
    let zero_count = test_encode_config(2).with_intra_refresh(IntraRefreshConfig::new(20, 0));
    assert!(matches!(
        zero_count.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    // period <= count is refused (equal and smaller).
    for period in [0, 2, 4] {
        let bad = test_encode_config(2).with_intra_refresh(IntraRefreshConfig::new(period, 4));
        assert!(
            matches!(bad.validate(), Err(MediaError::InvalidConfig(_))),
            "expected InvalidConfig for period={period}, count=4"
        );
    }

    // b_frames > 0 is refused when intra_refresh is set.
    let mut with_b_frames = test_encode_config(2).with_intra_refresh(ir);
    with_b_frames.b_frames = 2;
    assert!(matches!(
        with_b_frames.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('2')
    ));
}

/// Submits through `session` and returns the status; `pts` doubles as the tag's identity.
fn submit_frame<E: VideoEncoder>(
    session: &mut EncodeSession<E>,
    tag: u64,
    pts: i64,
    idr: bool,
    now: std::time::Instant,
) -> Result<EncodeStatus, MediaError> {
    session
        .submit(
            host_input(tag as u8),
            EncodeMeta {
                tag,
                pts: Timestamp(pts),
                force_idr: idr,
            },
            now,
        )
        .map_err(|(_, err)| err)
}

/// Locks every queued frame in order and returns the outcomes after `on_lock_done`.
fn lock_all<E: VideoEncoder>(
    session: &mut EncodeSession<E>,
    now: std::time::Instant,
) -> Vec<LockOutcome> {
    lock_all_with(session, now, |_| {})
}

/// Like `lock_all`, letting `tamper` alter each outcome before the session sees it.
fn lock_all_with<E: VideoEncoder>(
    session: &mut EncodeSession<E>,
    now: std::time::Instant,
    mut tamper: impl FnMut(&mut LockOutcome),
) -> Vec<LockOutcome> {
    let runner = RecordingRunner::new(true);
    let outcomes = Arc::new(Mutex::new(Vec::<LockOutcome>::new()));
    let mut done = Vec::new();
    // Far enough ahead that every predicted lock is due.
    let due = now + Duration::from_secs(10);
    loop {
        let sink = Arc::clone(&outcomes);
        let dispatched = session.pump_locks(due, &runner, move |o| {
            sink.lock().expect("lock").push(o);
        });
        if !dispatched {
            break;
        }
        assert!(runner.run_pending(), "dispatched lock never ran");
        let mut outcome = outcomes.lock().expect("lock").remove(0);
        tamper(&mut outcome);
        done.push(session.on_lock_done(outcome));
    }
    done
}

fn reorder_session(
    b_frames: u8,
    lookahead_depth: u8,
    buffers: usize,
) -> (EncodeSession<FakeVideoEncoder>, std::time::Instant) {
    let step = StepClock::new();
    let clock = Clock::stepped(step);
    let buf_pool = Arc::new(MediaBufPool::new(8, 128).expect("pool"));
    let mut session = EncodeSession::new(
        FakeVideoEncoder::new(FakeVideoEncoderConfig::default()),
        buf_pool,
        CompletionClock::new(CompletionClockConfig::default()).expect("idr"),
        CompletionClock::new(CompletionClockConfig::default()).expect("p"),
    );
    session
        .configure(&EncodeConfig {
            b_frames,
            lookahead_depth,
            ..test_encode_config(buffers)
        })
        .expect("configure");
    (session, clock.now())
}

#[test]
fn reordering_encoder_releases_retained_buffers_in_submission_order_with_real_identity() {
    let (mut session, now) = reorder_session(2, 0, 4);
    // The IDR is output at once; the next three frames come out last-first.
    assert_eq!(
        submit_frame(&mut session, 1, 10, true, now),
        Ok(EncodeStatus::Queued)
    );
    let first = lock_all(&mut session, now);
    assert_eq!(first.len(), 1);
    assert_eq!(
        (first[0].tag, first[0].pts, first[0].idr),
        (1, Timestamp(10), true)
    );

    assert_eq!(
        submit_frame(&mut session, 2, 20, false, now),
        Ok(EncodeStatus::Busy)
    );
    assert_eq!(
        submit_frame(&mut session, 3, 30, false, now),
        Ok(EncodeStatus::Busy)
    );
    assert_eq!(session.retained_buffer_count(), 2);
    assert_eq!(session.pending_lock_count(), 0);
    assert_eq!(session.free_buffer_count(), 2);
    assert_eq!(
        submit_frame(&mut session, 4, 40, false, now),
        Ok(EncodeStatus::Queued)
    );
    assert_eq!(session.retained_buffer_count(), 0);
    assert_eq!(session.pending_lock_count(), 3);

    let outcomes = lock_all(&mut session, now);
    let frames: Vec<(u64, i64)> = outcomes.iter().map(|o| (o.tag, o.pts.0)).collect();
    assert_eq!(frames, vec![(4, 40), (2, 20), (3, 30)]);
    let mut buffers: Vec<usize> = outcomes.iter().map(|o| o.buffer_index).collect();
    buffers.sort_unstable();
    buffers.dedup();
    assert_eq!(buffers.len(), 3, "a retained buffer was handed out twice");
    assert_eq!(session.free_buffer_count(), 4);
    let locked: Vec<i64> = session.encoder().locked_pts().iter().map(|p| p.0).collect();
    assert_eq!(locked, vec![10, 40, 20, 30]);
}

#[test]
fn drain_outputs_every_retained_frame_and_ends_the_stream() {
    let (mut session, now) = reorder_session(2, 0, 4);
    assert_eq!(
        submit_frame(&mut session, 1, 0, true, now),
        Ok(EncodeStatus::Queued)
    );
    assert_eq!(lock_all(&mut session, now).len(), 1);
    for (tag, pts) in [(2, 20), (3, 30)] {
        assert_eq!(
            submit_frame(&mut session, tag, pts, false, now),
            Ok(EncodeStatus::Busy)
        );
    }
    session.drain(now).expect("drain");
    session.drain(now).expect("drain is idempotent");
    assert_eq!(session.retained_buffer_count(), 0);
    assert_eq!(
        submit_frame(&mut session, 9, 90, false, now),
        Err(MediaError::EndOfStream)
    );

    let outcomes = lock_all(&mut session, now);
    let mut pts: Vec<i64> = outcomes.iter().map(|o| o.pts.0).collect();
    pts.sort_unstable();
    assert_eq!(pts, vec![20, 30]);
    assert!(outcomes.iter().all(|o| o.result.is_ok()));
    assert_eq!(session.free_buffer_count(), 4);
    assert_eq!(session.encoder().held_count(), 0);

    // A flush starts a new stream.
    session.flush().expect("flush");
    assert_eq!(
        submit_frame(&mut session, 10, 100, true, now),
        Ok(EncodeStatus::Queued)
    );
}

#[test]
fn lookahead_delays_each_lock_until_the_encoder_is_that_many_frames_past_it() {
    let (mut session, now) = reorder_session(0, 2, 4);
    for (tag, pts) in [(1, 10), (2, 20)] {
        assert_eq!(
            submit_frame(&mut session, tag, pts, tag == 1, now),
            Ok(EncodeStatus::Busy)
        );
    }
    assert_eq!(
        submit_frame(&mut session, 3, 30, false, now),
        Ok(EncodeStatus::Queued)
    );
    // The encoder reports output after this submit, yet only frame 1 is two frames behind.
    assert_eq!(session.pending_lock_count(), 1);
    assert_eq!(session.retained_buffer_count(), 2);
    assert_eq!(
        submit_frame(&mut session, 4, 40, false, now),
        Ok(EncodeStatus::Queued)
    );
    assert_eq!(session.pending_lock_count(), 2);
    let outcomes = lock_all(&mut session, now);
    let frames: Vec<(u64, i64)> = outcomes.iter().map(|o| (o.tag, o.pts.0)).collect();
    assert_eq!(frames, vec![(1, 10), (2, 20)]);
    session.drain(now).expect("drain");
    assert_eq!(session.retained_buffer_count(), 0);
    assert_eq!(lock_all(&mut session, now).len(), 2);
}

/// Submits an IDR and three more frames so that frames 2 to 4 are in flight, three buffers held.
fn reorder_session_with_group(
    buffers: usize,
) -> (EncodeSession<FakeVideoEncoder>, std::time::Instant) {
    let (mut session, now) = reorder_session(2, 0, buffers);
    assert_eq!(
        submit_frame(&mut session, 1, 10, true, now),
        Ok(EncodeStatus::Queued)
    );
    assert_eq!(lock_all(&mut session, now).len(), 1);
    for (tag, pts) in [(2, 20), (3, 30)] {
        assert_eq!(
            submit_frame(&mut session, tag, pts, false, now),
            Ok(EncodeStatus::Busy)
        );
    }
    (session, now)
}

#[test]
fn reordered_output_waits_for_an_explicit_retry_of_its_first_lock() {
    let (mut session, now) = reorder_session_with_group(6);
    let failure = MediaError::Corrupt("injected lock failure".into());
    session.encoder_mut().set_next_lock_error(failure.clone());
    assert_eq!(
        submit_frame(&mut session, 4, 40, false, now),
        Ok(EncodeStatus::Queued)
    );
    let mut outcomes = lock_all(&mut session, now);
    assert_eq!(outcomes.len(), 1);
    let failed = outcomes.remove(0);
    assert!(matches!(failed.result, Err(ref error) if *error == failure));
    assert_eq!(session.free_buffer_count(), 3);
    assert!(session.next_lock_due().is_none());
    assert!(lock_all(&mut session, now).is_empty());

    assert!(session.retry_lock(failed.buffer_index));
    assert!(!session.retry_lock(failed.buffer_index));
    let outcomes = lock_all(&mut session, now);
    assert_eq!(outcomes.len(), 3);
    assert_eq!(
        session.encoder().locked_pts(),
        &[Timestamp(10), Timestamp(40), Timestamp(20), Timestamp(30)]
    );
    for outcome in outcomes {
        assert!(outcome.result.is_ok());
        assert_eq!(outcome.tag * 10, outcome.pts.0 as u64);
    }
    assert_eq!(session.free_buffer_count(), 6);
}

#[test]
fn pts_the_encoder_never_took_is_an_error_not_a_borrowed_tag() {
    let (mut session, now) = reorder_session_with_group(6);
    assert_eq!(
        submit_frame(&mut session, 4, 40, false, now),
        Ok(EncodeStatus::Queued)
    );
    let mut first = true;
    let outcomes = lock_all_with(&mut session, now, |o| {
        if std::mem::take(&mut first) {
            o.pts = Timestamp(999);
        }
    });
    assert!(outcomes[0].result.is_err(), "unknown pts must not succeed");
    assert!(matches!(
        submit_frame(&mut session, 5, 50, false, now),
        Err(MediaError::Corrupt(_))
    ));
    session.flush().expect("flush");
    assert_eq!(session.free_buffer_count(), 6);
}

#[test]
fn failed_flush_changes_nothing_and_refuses_submits() {
    let (mut session, now) = reorder_session_with_group(6);
    let retained = session.retained_buffer_count();
    let free = session.free_buffer_count();
    session.encoder_mut().fail_next_flush();
    assert!(session.flush().is_err());
    assert_eq!(session.retained_buffer_count(), retained);
    assert_eq!(session.free_buffer_count(), free);
    assert!(matches!(
        submit_frame(&mut session, 4, 40, false, now),
        Err(MediaError::Corrupt(_))
    ));
    session.flush().expect("second flush");
    assert_eq!(session.free_buffer_count(), 6);
    assert_eq!(
        submit_frame(&mut session, 5, 50, true, now),
        Ok(EncodeStatus::Queued)
    );
}

#[test]
fn encoder_is_told_each_locked_frame_by_pts_when_tags_repeat() {
    let (mut session, now) = reorder_session(2, 0, 4);
    for (pts, idr) in [(10, true), (20, false), (30, false), (40, false)] {
        submit_frame(&mut session, 0, pts, idr, now).expect("submit");
    }
    let outcomes = lock_all(&mut session, now);
    assert!(outcomes.iter().all(|o| o.tag == 0 && o.result.is_ok()));
    let locked: Vec<i64> = session.encoder().locked_pts().iter().map(|p| p.0).collect();
    assert_eq!(locked, vec![10, 40, 20, 30]);
}

#[test]
fn extra_output_delay_holds_locks_back_and_raises_the_buffer_minimum() {
    let base = EncodeConfig {
        b_frames: 0,
        lookahead_depth: 0,
        extra_output_delay: 2,
        ..test_encode_config(3)
    };
    assert!(base.validate().is_ok());
    let few = EncodeConfig {
        bitstream_buffers: 2,
        ..base
    };
    assert!(matches!(few.validate(), Err(MediaError::InvalidConfig(m)) if m.contains("= 3")));
    let huge = EncodeConfig {
        extra_output_delay: 9,
        bitstream_buffers: 16,
        ..base
    };
    assert!(huge.validate().is_err());

    let (mut session, now) = reorder_session(0, 0, 4);
    session
        .configure(&EncodeConfig {
            bitstream_buffers: 4,
            ..base
        })
        .expect("configure");
    for (tag, pts) in [(1, 10), (2, 20)] {
        assert_eq!(
            submit_frame(&mut session, tag, pts, tag == 1, now),
            Ok(EncodeStatus::Queued)
        );
    }
    assert_eq!(session.pending_lock_count(), 0, "locks wait for the delay");
    assert_eq!(
        submit_frame(&mut session, 3, 30, false, now),
        Ok(EncodeStatus::Queued)
    );
    assert_eq!(session.pending_lock_count(), 1);
}

#[test]
fn flush_during_retention_frees_only_what_the_encoder_gave_up() {
    let (mut session, now) = reorder_session(2, 0, 4);
    assert_eq!(
        submit_frame(&mut session, 1, 10, true, now),
        Ok(EncodeStatus::Queued)
    );
    assert_eq!(lock_all(&mut session, now).len(), 1);
    for (tag, pts) in [(2, 20), (3, 30)] {
        submit_frame(&mut session, tag, pts, false, now).expect("retain");
    }
    assert_eq!(session.free_buffer_count(), 2);

    // One buffer is dispatched to a worker while the others are queued; flush keeps it checked out.
    submit_frame(&mut session, 4, 40, false, now).expect("release group");
    let runner = RecordingRunner::new(true);
    let outcomes = Arc::new(Mutex::new(Vec::<LockOutcome>::new()));
    let sink = Arc::clone(&outcomes);
    assert!(
        session.pump_locks(now + Duration::from_secs(10), &runner, move |o| {
            sink.lock().expect("lock").push(o);
        })
    );
    session.flush().expect("flush");
    assert_eq!(session.free_buffer_count(), 3);
    assert!(runner.run_pending());
    let stale = outcomes.lock().expect("lock").remove(0);
    session.on_lock_done(stale);
    assert_eq!(session.free_buffer_count(), 4);

    // Retained buffers return to the pool once the encoder confirmed the reset.
    submit_frame(&mut session, 5, 50, true, now).expect("idr");
    assert_eq!(lock_all(&mut session, now).len(), 1);
    for (tag, pts) in [(6, 60), (7, 70)] {
        submit_frame(&mut session, tag, pts, false, now).expect("retain");
    }
    session.flush().expect("flush");
    assert_eq!(session.free_buffer_count(), 4);
    assert_eq!(session.retained_buffer_count(), 0);

    // When the encoder cannot confirm the reset, it may still own them: they stay out of the pool.
    submit_frame(&mut session, 8, 80, true, now).expect("idr");
    assert_eq!(lock_all(&mut session, now).len(), 1);
    for (tag, pts) in [(9, 90), (10, 100)] {
        submit_frame(&mut session, tag, pts, false, now).expect("retain");
    }
    session.encoder_mut().fail_next_flush();
    assert!(matches!(session.flush(), Err(MediaError::DeviceLost(_))));
    assert_eq!(session.free_buffer_count(), 2);
}

#[test]
fn reordering_session_refuses_a_pts_already_in_flight() {
    let (mut session, now) = reorder_session(2, 0, 4);
    submit_frame(&mut session, 1, 10, true, now).expect("idr");
    assert_eq!(lock_all(&mut session, now).len(), 1);
    submit_frame(&mut session, 2, 20, false, now).expect("retain");
    let free = session.free_buffer_count();
    let (returned, err) = session
        .submit(
            host_input(3),
            EncodeMeta {
                tag: 3,
                pts: Timestamp(20),
                force_idr: false,
            },
            now,
        )
        .expect_err("duplicate pts");
    assert!(matches!(err, MediaError::InvalidConfig(_)));
    assert!(matches!(returned, EncodeInput::Host { .. }));
    assert_eq!(session.free_buffer_count(), free);
}

#[test]
fn encode_config_refuses_too_few_buffers_for_reordering() {
    let few = EncodeConfig {
        b_frames: 2,
        ..test_encode_config(2)
    };
    assert!(matches!(
        few.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains("= 3")
    ));
    let few_lookahead = EncodeConfig {
        b_frames: 2,
        lookahead_depth: 4,
        ..test_encode_config(6)
    };
    assert!(matches!(
        few_lookahead.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains("= 7")
    ));
    let enough = EncodeConfig {
        b_frames: 2,
        lookahead_depth: 4,
        ..test_encode_config(7)
    };
    assert_eq!(enough.validate(), Ok(()));
}

#[test]
fn borrowed_bitstream_copies_into_caller_owned_storage() {
    let mut encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig::default());
    encoder.configure(&test_encode_config(1)).unwrap();
    let meta = EncodeMeta {
        tag: 7,
        pts: Timestamp(19),
        force_idr: true,
    };
    encoder.submit(host_input(7), meta, 0).unwrap();

    let mut destination = [0xff; 32];
    let mut received = 0;
    let frame = encoder
        .locker()
        .with_locked_bitstream(0, &mut |bytes| {
            received = bytes.len();
            destination[..received].copy_from_slice(bytes);
        })
        .unwrap();

    assert_eq!(frame.pts, meta.pts);
    assert!(frame.idr);
    assert_eq!(received, 29);
    assert_eq!(&destination[..5], &[0, 0, 0, 1, 0x65]);
    assert_eq!(&destination[5..13], &meta.tag.to_le_bytes());
    assert_eq!(&destination[13..21], &meta.pts.0.to_le_bytes());
    assert_eq!(&destination[21..29], &[7; 8]);
    assert_eq!(&destination[29..], &[0xff; 3]);
}

#[test]
fn borrowed_bitstream_releases_frame_when_destination_is_too_small() {
    let mut encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig::default());
    encoder.configure(&test_encode_config(1)).unwrap();
    let meta = EncodeMeta {
        tag: 7,
        pts: Timestamp(19),
        force_idr: true,
    };
    encoder.submit(host_input(7), meta, 0).unwrap();

    let mut destination = [0xff; 4];
    let mut required = 0;
    let locker = encoder.locker();
    locker
        .with_locked_bitstream(0, &mut |bytes| {
            required = bytes.len();
            if let Some(space) = destination.get_mut(..required) {
                space.copy_from_slice(bytes);
            }
        })
        .unwrap();

    assert!(required > destination.len());
    assert_eq!(destination, [0xff; 4]);
    assert!(
        locker
            .with_locked_bitstream(0, &mut |_| panic!("the frame has been consumed"))
            .is_err()
    );

    let error = MediaError::DeviceLost("injected bitstream lock failure".into());
    encoder.set_next_lock_error(error.clone());
    encoder.submit(host_input(7), meta, 0).unwrap();
    assert_eq!(
        locker.with_locked_bitstream(0, &mut |_| panic!("the frame failed to lock")),
        Err(error),
    );
}

#[test]
fn borrowed_bitstream_is_optional_for_legacy_lockers() {
    struct LegacyLocker;

    impl BitstreamLocker for LegacyLocker {
        fn lock_bitstream(
            &self,
            _buffer_index: usize,
            _out: &mut Vec<u8>,
        ) -> Result<LockedFrame, MediaError> {
            panic!("the default must not lock the buffer")
        }
    }

    let locker: &dyn BitstreamLocker = &LegacyLocker;
    assert!(matches!(
        locker.with_locked_bitstream(0, &mut |_| panic!("the default must not call the receiver")),
        Err(MediaError::Unsupported(_)),
    ));
}

#[test]
fn failed_bitstream_lock_keeps_frame_available_for_retry() {
    let mut encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig::default());
    encoder.configure(&test_encode_config(1)).unwrap();
    let meta = EncodeMeta {
        tag: 7,
        pts: Timestamp(19),
        force_idr: true,
    };
    let locker = encoder.locker();
    let error = MediaError::DeviceLost("injected bitstream lock failure".into());
    let mut output = vec![0xff];

    encoder.set_next_lock_error(error.clone());
    encoder.submit(host_input(7), meta, 0).unwrap();
    assert_eq!(locker.lock_bitstream(0, &mut output), Err(error.clone()));
    assert_eq!(output, [0xff]);
    let frame = locker
        .with_locked_bitstream(0, &mut |bytes| {
            assert_eq!(&bytes[21..], &[7; 8]);
        })
        .unwrap();
    assert_eq!(frame.pts, meta.pts);

    encoder.set_next_lock_error(error.clone());
    encoder.submit(host_input(8), meta, 0).unwrap();
    assert_eq!(
        locker.with_locked_bitstream(0, &mut |_| panic!("a failed lock delivers no bytes")),
        Err(error),
    );
    assert_eq!(locker.lock_bitstream(0, &mut output).unwrap().pts, meta.pts);
    assert_eq!(&output[21..], &[8; 8]);
}

#[test]
fn flushing_discards_pending_frames_and_their_lock_errors() {
    let mut encoder = FakeVideoEncoder::new(FakeVideoEncoderConfig::default());
    encoder.configure(&test_encode_config(1)).unwrap();
    let locker = encoder.locker();
    let meta = EncodeMeta {
        tag: 7,
        pts: Timestamp(19),
        force_idr: true,
    };
    let error = MediaError::DeviceLost("injected bitstream lock failure".into());
    let mut output = Vec::new();

    for fail_before_flush in [true, false] {
        assert!(matches!(
            locker.lock_bitstream(0, &mut output),
            Err(MediaError::InvalidConfig(_)),
        ));
        encoder.set_next_lock_error(error.clone());
        encoder.submit(host_input(7), meta, 0).unwrap();
        if fail_before_flush {
            assert_eq!(locker.lock_bitstream(0, &mut output), Err(error.clone()));
        }

        encoder.flush().unwrap();
        assert!(matches!(
            locker.lock_bitstream(0, &mut output),
            Err(MediaError::InvalidConfig(_)),
        ));
        encoder.submit(host_input(8), meta, 0).unwrap();
        locker.lock_bitstream(0, &mut output).unwrap();
        assert_eq!(&output[21..], &[8; 8]);
    }
}

#[test]
fn a_retryable_lock_keeps_the_only_buffer_until_retry_or_flush() {
    let (mut session, now) = reorder_session(0, 0, 1);
    let failure = MediaError::Corrupt("injected lock failure".into());

    for tag in [1, 2] {
        session.encoder_mut().set_next_lock_error(failure.clone());
        submit_frame(&mut session, tag, 19, true, now).unwrap();
        let failed = lock_all(&mut session, now).remove(0);
        assert!(matches!(failed.result, Err(ref error) if *error == failure));
        assert_eq!(session.free_buffer_count(), 0);
        assert_eq!(
            submit_frame(&mut session, 3, 20, true, now),
            Err(MediaError::Busy)
        );
        assert!(lock_all(&mut session, now).is_empty());
        assert!(session.next_lock_due().is_none());

        if tag == 1 {
            assert!(session.retry_lock(failed.buffer_index));
            assert!(!session.retry_lock(failed.buffer_index));
            session.on_lock_done(failed);
            assert_eq!(session.free_buffer_count(), 0);
            let retried = lock_all(&mut session, now).remove(0);
            assert_eq!(retried.tag, tag);
            assert!(retried.result.is_ok());
        } else {
            session.flush().unwrap();
            session.on_lock_done(failed);
            assert!(!session.retry_lock(0));
            assert!(lock_all(&mut session, now).is_empty());
        }
        assert_eq!(session.free_buffer_count(), 1);
    }
}

struct UnavailableLocker(Arc<dyn BitstreamLocker>, Arc<AtomicBool>);

fn unavailable_test_error() -> MediaError {
    MediaError::Driver {
        call: "unlock test buffer",
        code: 7,
        message: "index is unavailable".into(),
    }
}

impl BitstreamLocker for UnavailableLocker {
    fn lock_bitstream(
        &self,
        buffer_index: usize,
        out: &mut Vec<u8>,
    ) -> Result<LockedFrame, MediaError> {
        let locked = self.0.lock_bitstream(buffer_index, out)?;
        if buffer_index == 0 {
            self.1.store(true, Ordering::Release);
            return Err(unavailable_test_error());
        }
        Ok(locked)
    }

    fn unavailable_error(&self, buffer_index: usize) -> Option<MediaError> {
        (buffer_index == 0 && self.1.load(Ordering::Acquire)).then(unavailable_test_error)
    }

    fn failed_lock_disposition(
        &self,
        buffer_index: usize,
        error: &MediaError,
    ) -> FailedLockDisposition {
        if matches!(
            error,
            MediaError::Driver {
                call: "unlock test buffer",
                ..
            }
        ) {
            return FailedLockDisposition::Unavailable;
        }
        self.0.failed_lock_disposition(buffer_index, error)
    }
}

struct UnavailableEncoder(FakeVideoEncoder, Arc<AtomicBool>);

impl UnavailableEncoder {
    fn new() -> Self {
        Self(
            FakeVideoEncoder::new(FakeVideoEncoderConfig::default()),
            Arc::new(AtomicBool::new(false)),
        )
    }
}

impl VideoEncoder for UnavailableEncoder {
    fn configure(&mut self, config: &EncodeConfig) -> Result<Vec<u8>, MediaError> {
        let headers = self.0.configure(config)?;
        self.1.store(false, Ordering::Release);
        Ok(headers)
    }

    fn bitstream_buffer_count(&self) -> usize {
        self.0.bitstream_buffer_count()
    }

    fn locker(&self) -> Arc<dyn BitstreamLocker> {
        Arc::new(UnavailableLocker(self.0.locker(), Arc::clone(&self.1)))
    }

    fn submit(
        &mut self,
        input: EncodeInput,
        meta: EncodeMeta,
        buffer_index: usize,
    ) -> Result<EncodeStatus, (EncodeInput, MediaError)> {
        self.0.submit(input, meta, buffer_index)
    }

    fn reconfigure_bitrate(&mut self, rate_control: RateControl) -> Result<(), MediaError> {
        self.0.reconfigure_bitrate(rate_control)
    }

    fn drain(&mut self) -> Result<(), MediaError> {
        self.0.drain()
    }

    fn flush(&mut self) -> Result<(), MediaError> {
        self.0.flush()
    }

    fn frame_locked(&mut self, pts: Timestamp) {
        self.0.frame_locked(pts);
    }
}

#[test]
fn a_failed_unlock_excludes_only_its_index_until_encoder_replacement() {
    let now = Clock::stepped(StepClock::new()).now();
    let mut session = EncodeSession::new(
        UnavailableEncoder::new(),
        Arc::new(MediaBufPool::new(2, 128).unwrap()),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
    );

    for buffers in [2, 1] {
        let config = test_encode_config(buffers);
        session.configure(&config).unwrap();
        submit_frame(&mut session, 1, 10, true, now).unwrap();
        let failed = lock_all(&mut session, now).remove(0);
        let error = failed.result.unwrap_err();
        assert!(matches!(error, MediaError::Driver { .. }));
        assert_eq!(session.free_buffer_count(), buffers - 1);
        assert!(!session.retry_lock(0));
        session.flush().unwrap();
        assert_eq!(session.free_buffer_count(), buffers - 1);
        if buffers == 2 {
            submit_frame(&mut session, 2, 20, true, now).unwrap();
            assert_eq!(
                submit_frame(&mut session, 3, 30, false, now),
                Err(MediaError::Busy)
            );
            let outcome = lock_all(&mut session, now).remove(0);
            assert_eq!(outcome.buffer_index, 1);
            assert!(outcome.result.is_ok());
        } else {
            assert_eq!(submit_frame(&mut session, 2, 20, true, now), Err(error));
        }
    }
    session.configure(&test_encode_config(1)).unwrap();
    assert_eq!(session.free_buffer_count(), 1);
}

#[test]
fn configure_waits_for_an_outstanding_completion_even_after_flush() {
    let (mut session, now) = reorder_session(0, 0, 1);
    let replacement = test_encode_config(2);

    for flush_first in [false, true] {
        submit_frame(&mut session, 7, 20, true, now).unwrap();
        let original_locker = session.encoder().locker();
        let runner = RecordingRunner::new(true);
        let outcomes = Arc::new(Mutex::new(Vec::new()));
        let sink = Arc::clone(&outcomes);
        assert!(
            session.pump_locks(session.next_lock_due().unwrap(), &runner, move |outcome| {
                sink.lock().unwrap().push(outcome);
            })
        );
        assert!(runner.run_pending());
        let outcome = outcomes.lock().unwrap().remove(0);
        assert_eq!((outcome.buffer_index, outcome.tag), (0, 7));

        if flush_first {
            session.flush().unwrap();
        }
        assert_eq!(session.configure(&replacement), Err(MediaError::Busy));
        assert!(Arc::ptr_eq(&original_locker, &session.encoder().locker()));
        assert_eq!(session.free_buffer_count(), 0);
        assert!(session.on_lock_done(outcome).result.is_ok());
        assert_eq!(session.free_buffer_count(), 1);
    }

    session.configure(&replacement).unwrap();
    assert_eq!(session.free_buffer_count(), 2);
    submit_frame(&mut session, 7, 20, true, now).unwrap();
    let outcome = lock_all(&mut session, now).remove(0);
    assert_eq!((outcome.buffer_index, outcome.tag), (0, 7));
    assert!(outcome.result.is_ok());
}

#[test]
fn canceling_a_staged_lock_keeps_its_frame_available_for_retry() {
    let (mut session, now) = reorder_session(0, 0, 1);
    submit_frame(&mut session, 1, 10, true, now).unwrap();
    let runner = KeyFrameLockRunner::new(7);
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&outcomes);
    assert!(
        session.pump_locks(session.next_lock_due().unwrap(), &*runner, move |outcome| {
            sink.lock().unwrap().push(outcome);
        })
    );
    runner.complete();

    let canceled = session.on_lock_done(outcomes.lock().unwrap().remove(0));
    assert!(matches!(canceled.result, Err(MediaError::DeviceLost(_))));
    assert_eq!(session.free_buffer_count(), 0);
    assert!(session.retry_lock(canceled.buffer_index));
    let retried = lock_all(&mut session, now).remove(0);
    assert!(retried.result.is_ok());
    assert_eq!(session.free_buffer_count(), 1);
}

#[test]
fn insufficient_surviving_capacity_refuses_submits_but_allows_drain() {
    let now = Clock::stepped(StepClock::new()).now();
    let mut session = EncodeSession::new(
        UnavailableEncoder::new(),
        Arc::new(MediaBufPool::new(2, 128).unwrap()),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
    );

    for (b_frames, extra_output_delay) in [(0, 1), (1, 0)] {
        session
            .configure(&EncodeConfig {
                b_frames,
                extra_output_delay,
                ..test_encode_config(2)
            })
            .unwrap();
        submit_frame(&mut session, 1, 10, true, now).unwrap();
        submit_frame(&mut session, 2, 20, false, now).unwrap();
        let failure = lock_all(&mut session, now).remove(0);
        assert_eq!(failure.buffer_index, 0);
        let terminal = failure.result.unwrap_err();
        assert!(matches!(terminal, MediaError::Driver { .. }));

        assert_eq!(session.free_buffer_count(), 0);
        assert!(session.next_lock_due().is_none());
        assert_eq!(
            submit_frame(&mut session, 3, 30, true, now),
            Err(terminal.clone())
        );

        session.drain(now).unwrap();
        let residual = lock_all(&mut session, now).remove(0);
        assert_eq!(
            (residual.buffer_index, residual.tag, residual.pts),
            (1, 2, Timestamp(20))
        );
        assert!(residual.result.is_ok());

        session.flush().unwrap();
        assert_eq!(session.free_buffer_count(), 1);
        assert_eq!(submit_frame(&mut session, 3, 30, true, now), Err(terminal));
    }
    session.configure(&test_encode_config(2)).unwrap();
    assert_eq!(session.free_buffer_count(), 2);
    assert!(submit_frame(&mut session, 3, 30, true, now).is_ok());
}

#[test]
fn flushing_or_reconfiguring_recovers_a_discarded_lock_without_delivering_it() {
    let (mut session, now) = reorder_session(0, 0, 1);
    let config = test_encode_config(1);
    let receiver = CaptureReceiver::new();
    let runner = KeyFrameLockRunner::new(7);
    Arc::clone(&runner).add_downstream(receiver.clone());

    for flush_first in [false, true] {
        submit_frame(&mut session, 7, 20, true, now).unwrap();
        let due = session.next_lock_due().unwrap();
        let refusing = RecordingRunner::new(false);
        assert!(!session.pump_locks(due, &refusing, |_| panic!("refused callback ran")));
        assert_eq!(session.pending_lock_count(), 1);
        assert!(session.pump_locks(due, &*runner, |_| panic!("discarded callback ran")));
        runner.request(1);
        let frame = receiver.pop_frame().unwrap();
        assert_eq!(session.configure(&config), Err(MediaError::Busy));
        drop(frame);
        assert!(runner.is_idle());
        assert_eq!(session.free_buffer_count(), 0);

        if flush_first {
            session.flush().unwrap();
        } else {
            session.configure(&config).unwrap();
        }
        assert_eq!(session.free_buffer_count(), 1);
        submit_frame(&mut session, 7, 20, true, now).unwrap();
        let outcome = lock_all(&mut session, now).remove(0);
        assert_eq!((outcome.buffer_index, outcome.tag), (0, 7));
        assert!(outcome.result.is_ok());
    }
}

#[test]
fn a_panicking_locker_delivers_an_error_through_core_finalization() {
    struct PanickingLocker;

    impl BitstreamLocker for PanickingLocker {
        fn lock_bitstream(
            &self,
            _buffer_index: usize,
            _out: &mut Vec<u8>,
        ) -> Result<LockedFrame, MediaError> {
            panic!("testing a third-party locker panic")
        }
    }

    let now = Clock::stepped(StepClock::new()).now();
    let receiver = CaptureReceiver::new();
    let runner = KeyFrameLockRunner::new(7);
    Arc::clone(&runner).add_downstream(receiver.clone());
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&outcomes);
    runner
        .try_submit(LockRequest {
            tag: 17,
            pts: Timestamp(19),
            buffer_index: 0,
            idr: true,
            due_at: now,
            locker: Arc::new(PanickingLocker),
            buf_pool: Arc::new(MediaBufPool::new(1, 128).unwrap()),
            on_done: Box::new(move |outcome| sink.lock().unwrap().push(outcome)),
        })
        .unwrap();
    runner.request(1);
    DefaultExecutor::new().run(receiver.pop_frame().unwrap());

    assert!(runner.is_idle());
    let outcomes = outcomes.lock().unwrap();
    assert_eq!(outcomes.len(), 1);
    assert_eq!((outcomes[0].buffer_index, outcomes[0].tag), (0, 17));
    assert!(matches!(outcomes[0].result, Err(MediaError::DeviceLost(_))));
}

#[test]
fn flushing_an_abandoned_failed_unlock_keeps_its_index_unavailable() {
    let now = Clock::stepped(StepClock::new()).now();
    let mut session = EncodeSession::new(
        UnavailableEncoder::new(),
        Arc::new(MediaBufPool::new(1, 128).unwrap()),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
    );
    session.configure(&test_encode_config(1)).unwrap();
    submit_frame(&mut session, 7, 20, true, now).unwrap();
    let runner = RecordingRunner::new(true);
    assert!(
        session.pump_locks(session.next_lock_due().unwrap(), &runner, |_| {
            panic!("abandoned error callback ran")
        })
    );

    let request = runner.pending.lock().unwrap().take().unwrap();
    assert_eq!(
        request
            .locker
            .lock_bitstream(request.buffer_index, &mut Vec::new()),
        Err(unavailable_test_error()),
    );
    drop(request);

    session.flush().unwrap();
    assert_eq!(session.free_buffer_count(), 0);
    assert_eq!(
        submit_frame(&mut session, 7, 20, true, now),
        Err(unavailable_test_error())
    );
    session.configure(&test_encode_config(1)).unwrap();
    assert_eq!(session.free_buffer_count(), 1);
}

#[test]
fn a_late_unlock_failure_keeps_drain_refused_after_an_unconfirmed_flush() {
    let now = Clock::stepped(StepClock::new()).now();
    let mut session = EncodeSession::new(
        UnavailableEncoder::new(),
        Arc::new(MediaBufPool::new(2, 128).unwrap()),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
        CompletionClock::new(CompletionClockConfig::default()).unwrap(),
    );
    session
        .configure(&EncodeConfig {
            b_frames: 1,
            ..test_encode_config(2)
        })
        .unwrap();
    submit_frame(&mut session, 1, 10, true, now).unwrap();
    submit_frame(&mut session, 2, 20, false, now).unwrap();

    let runner = RecordingRunner::new(true);
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&outcomes);
    assert!(
        session.pump_locks(session.next_lock_due().unwrap(), &runner, move |outcome| {
            sink.lock().unwrap().push(outcome);
        })
    );
    assert!(runner.run_pending());
    let outcome = outcomes.lock().unwrap().remove(0);
    assert_eq!(outcome.buffer_index, 0);
    assert_eq!(
        outcome.result.as_ref().unwrap_err(),
        &unavailable_test_error()
    );

    session.encoder_mut().0.fail_next_flush();
    assert!(session.flush().is_err());
    session.on_lock_done(outcome);
    assert!(matches!(session.drain(now), Err(MediaError::Corrupt(_))));
    assert_eq!(session.retained_buffer_count(), 1);
    assert!(session.next_lock_due().is_none());

    session.flush().unwrap();
    assert_eq!(session.retained_buffer_count(), 0);
    assert!(session.drain(now).is_ok());
}
