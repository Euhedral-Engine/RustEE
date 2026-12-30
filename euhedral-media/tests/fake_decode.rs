use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_media::fake::{FakeSurfacePool, FakeVideoDecoder, FakeVideoDecoderConfig};
use euhedral_media::surface::{PresentationBuffer, PresentationRelease, PresentationReleaseSink};
use euhedral_media::{
    ColorInfo, DecodeOutput, DecodeProbe, DecodeSession, DecodeWaits, DecodedPicture,
    EncodedPacket, MediaBuf, MediaError, PixelFormat, Rational, SurfaceGuard, SurfaceLayout,
    SurfaceMemory, SurfacePool, SurfacePoolSpec, Timestamp, VideoCodec, VideoDecoder, VideoFormat,
    VideoSurface, WakeDoorbell,
};

fn test_video_format() -> VideoFormat {
    VideoFormat {
        codec: VideoCodec::H264,
        width: 64,
        height: 64,
        rate: Rational::new(60, 1),
        color: ColorInfo::BT709,
        pixel_format: PixelFormat::Nv12,
        codec_config: Vec::new(),
    }
}

fn packet(pts: i64, key: bool, tag: u8) -> EncodedPacket {
    EncodedPacket {
        pts: Timestamp(pts),
        dts: Timestamp(pts),
        key,
        data: MediaBuf::from_vec(vec![tag, (pts & 0xFF) as u8]),
    }
}

#[test]
fn fake_surface_pool_acquire_release_availability_and_doorbell_wake() {
    let spec = SurfacePoolSpec {
        width: 32,
        height: 32,
        pixel_format: PixelFormat::Nv12,
        slots: 2,
    };
    let pool = FakeSurfacePool::new(spec).expect("valid spec");
    assert_eq!(pool.spec(), spec);
    assert_eq!(pool.capacity(), 2);
    assert_eq!(pool.available(), 2);
    assert!(pool.has_free_slot());

    // Install wake doorbell once at setup; arming while slots are free returns false.
    let wakes = Arc::new(AtomicUsize::new(0));
    let waker_count = Arc::clone(&wakes);
    assert!(
        pool.set_wake_doorbell(Some(Arc::new(move || {
            waker_count.fetch_add(1, Ordering::Relaxed);
        })))
        .is_ok()
    );
    assert!(!pool.arm_wake());
    assert_eq!(wakes.load(Ordering::Relaxed), 0);

    // Acquire all slots.
    let s0 = pool.try_acquire().expect("slot 0");
    let s1 = pool.try_acquire().expect("slot 1");
    assert_ne!(s0.slot, s1.slot);
    assert!(pool.try_acquire().is_none());
    assert_eq!(pool.available(), 0);
    assert!(!pool.has_free_slot());

    // Arm while exhausted -> returns true and fires doorbell exactly once on next release.
    assert!(pool.arm_wake());
    assert_eq!(wakes.load(Ordering::Relaxed), 0);

    drop(s0);
    assert_eq!(wakes.load(Ordering::Relaxed), 1);
    assert_eq!(pool.available(), 1);
    assert!(pool.has_free_slot());

    // Second release does not re-fire because wake arm is one-shot.
    let slot1_idx = s1.slot;
    drop(s1);
    assert_eq!(wakes.load(Ordering::Relaxed), 1);
    assert_eq!(pool.available(), 2);

    // Re-arming without replacing the doorbell fires again after exhausting the pool.
    let a = pool.try_acquire().expect("reacquire 0");
    let b = pool.try_acquire().expect("reacquire 1");
    assert!(pool.arm_wake());
    drop(a);
    assert_eq!(wakes.load(Ordering::Relaxed), 2);
    drop(b);

    // Clearing the doorbell with None stops notifications even when armed.
    assert!(pool.set_wake_doorbell(None).is_ok());
    let a = pool.try_acquire().expect("reacquire 2");
    let b = pool.try_acquire().expect("reacquire 3");
    assert!(pool.arm_wake());
    drop(a);
    drop(b);
    assert_eq!(wakes.load(Ordering::Relaxed), 2);

    // Duplicate manual release does not corrupt free count.
    pool.release(slot1_idx);
    assert_eq!(pool.available(), 2);

    // Installing a doorbell while armed and exhausted does not fire prematurely, fires once on
    // release, allows re-entrant `set_wake_doorbell` inside the callback (proving the ClaimCell
    // guard was released before invoking), and does not double-fire on a subsequent install.
    let a = pool.try_acquire().expect("reacquire 4");
    let b = pool.try_acquire().expect("reacquire 5");
    assert!(pool.arm_wake());
    let reentrant_ok = Arc::new(AtomicUsize::new(0));
    let pool_clone = Arc::clone(&pool);
    let reentrant_flag = Arc::clone(&reentrant_ok);
    let wakes_clone = Arc::clone(&wakes);
    assert!(
        pool.set_wake_doorbell(Some(Arc::new(move || {
            wakes_clone.fetch_add(1, Ordering::Relaxed);
            if pool_clone.set_wake_doorbell(None).is_ok() {
                reentrant_flag.fetch_add(1, Ordering::Relaxed);
            }
        })))
        .is_ok()
    );
    assert_eq!(wakes.load(Ordering::Relaxed), 2);
    drop(a);
    assert_eq!(wakes.load(Ordering::Relaxed), 3);
    assert_eq!(reentrant_ok.load(Ordering::Relaxed), 1);
    drop(b);
    // Installing another doorbell while slots are free and unarmed must not spuriously fire.
    let wakes_clone = Arc::clone(&wakes);
    assert!(
        pool.set_wake_doorbell(Some(Arc::new(move || {
            wakes_clone.fetch_add(1, Ordering::Relaxed);
        })))
        .is_ok()
    );
    assert_eq!(wakes.load(Ordering::Relaxed), 3);
}

#[test]
fn decode_session_reorders_b_frames_and_filters_open_gop() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let pool = FakeSurfacePool::new(SurfacePoolSpec {
        width: 64,
        height: 64,
        pixel_format: PixelFormat::Nv12,
        slots: 8,
    })
    .expect("pool");

    let decoder = FakeVideoDecoder::new(
        FakeVideoDecoderConfig {
            queue_depth: 8,
            reorder_depth: 2,
            decode_latency: Duration::from_millis(2),
        },
        pool,
        clock.clone(),
    )
    .expect("decoder");

    let mut session = DecodeSession::new(decoder, clock);
    session.configure(&test_video_format()).expect("configure");

    let mut out = Vec::new();
    // Open-GOP CRA at PTS 100, leading B at PTS 90 (must be dropped), then decode order 130, 110, 120.
    session
        .feed(packet(100, true, 1), &mut out)
        .expect("key 100");
    session
        .feed(packet(90, false, 2), &mut out)
        .expect("leading 90 dropped");
    session
        .feed(packet(130, false, 3), &mut out)
        .expect("P 130");
    session
        .feed(packet(110, false, 4), &mut out)
        .expect("B 110");
    session
        .feed(packet(120, false, 5), &mut out)
        .expect("B 120");
    assert!(out.is_empty(), "hardware decode latency not yet elapsed");
    assert!(!session.probe().hardware_ready);

    // Advance virtual clock past decode latency -> pictures emit in display PTS order.
    step.advance_by(Duration::from_millis(2));
    assert!(session.probe().hardware_ready);
    session.advance(&mut out).expect("advance");

    // 4 accepted pictures with reorder_depth=2 -> 2 pictures emitted now (100, 110).
    let pts_so_far: Vec<i64> = out
        .iter()
        .filter_map(|o| match o {
            DecodeOutput::Picture(p) => Some(p.pts.0),
            _ => None,
        })
        .collect();
    assert_eq!(pts_so_far, vec![100, 110]);

    // End of stream flushes remaining reordered pictures (120, 130) then EndOfStream.
    out.clear();
    session.end_of_stream(&mut out).expect("eos");
    let mut final_pts = Vec::new();
    let mut saw_eos = false;
    for item in out {
        match item {
            DecodeOutput::Picture(p) => final_pts.push(p.pts.0),
            DecodeOutput::EndOfStream => saw_eos = true,
            other => panic!("unexpected output: {other:?}"),
        }
    }
    assert_eq!(final_pts, vec![120, 130]);
    assert!(saw_eos);
}

#[test]
fn decode_session_busy_returns_packet_untouched_without_mutating_open_gop() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let pool = FakeSurfacePool::new(SurfacePoolSpec {
        width: 32,
        height: 32,
        pixel_format: PixelFormat::Nv12,
        slots: 4,
    })
    .expect("pool");

    let decoder = FakeVideoDecoder::new(
        FakeVideoDecoderConfig {
            queue_depth: 1,
            reorder_depth: 0,
            decode_latency: Duration::from_millis(5),
        },
        pool,
        clock.clone(),
    )
    .expect("decoder");

    let mut session = DecodeSession::new(decoder, clock);
    session.configure(&test_video_format()).expect("configure");

    // Force Busy on the very first key packet -> packet must come back untouched AND open_gop
    // must still expect the first key afterward.
    session.decoder_mut().set_busy(true);
    let mut out = Vec::new();
    let first_key = packet(100, true, 0x7A);
    let (returned, err) = session.feed(first_key, &mut out).unwrap_err();
    assert_eq!(err, MediaError::Busy);
    assert_eq!(returned.pts, Timestamp(100));
    assert!(returned.key);
    assert_eq!(returned.data.as_slice(), &[0x7A, 100]);

    // Clear Busy and feed the exact returned packet; leading frame PTS 90 must still be dropped.
    session.decoder_mut().set_busy(false);
    session
        .feed(returned, &mut out)
        .expect("first key accepted");
    session
        .feed(packet(90, false, 0x11), &mut out)
        .expect("leading 90 dropped");

    // Queue depth is 1, so feeding PTS 110 while PTS 100 is in flight refuses with Busy.
    let (held, err) = session
        .feed(packet(110, false, 0x22), &mut out)
        .unwrap_err();
    assert_eq!(err, MediaError::Busy);
    assert_eq!(held.pts, Timestamp(110));

    // Park held packet and advance clock: first picture retires, then held packet enters decoder.
    session.hold_packet(held).expect("hold ok");
    assert!(session.has_held());
    step.advance_by(Duration::from_millis(5));
    session.advance(&mut out).expect("advance 1");
    assert!(!session.has_held());
    assert_eq!(out.len(), 1);
    match &out[0] {
        DecodeOutput::Picture(pic) => {
            assert_eq!(pic.pts, Timestamp(100));
            if let SurfaceMemory::Host(ref buf) = pic.surface.memory {
                assert_eq!(&buf.as_slice()[..2], &[0x7A, 100]);
            } else {
                panic!("expected host surface");
            }
        }
        other => panic!("expected Picture, got {other:?}"),
    }

    // Advance again to retire the previously held packet (PTS 110).
    out.clear();
    step.advance_by(Duration::from_millis(5));
    session.advance(&mut out).expect("advance 2");
    assert!(matches!(&out[0], DecodeOutput::Picture(p) if p.pts == Timestamp(110)));
}

#[test]
fn decode_session_handles_corrupt_slot_wait_and_flush() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let pool = FakeSurfacePool::new(SurfacePoolSpec {
        width: 32,
        height: 32,
        pixel_format: PixelFormat::Nv12,
        slots: 1,
    })
    .expect("pool");
    let woke = Arc::new(AtomicUsize::new(0));
    let w = Arc::clone(&woke);
    assert!(
        pool.set_wake_doorbell(Some(Arc::new(move || {
            w.fetch_add(1, Ordering::Relaxed);
        })))
        .is_ok()
    );

    let decoder = FakeVideoDecoder::new(
        FakeVideoDecoderConfig {
            queue_depth: 4,
            reorder_depth: 0,
            decode_latency: Duration::from_millis(1),
        },
        pool,
        clock.clone(),
    )
    .expect("decoder");

    let mut session = DecodeSession::new(decoder, clock);
    assert_eq!(session.available_surface_slots(), 1);
    assert!(session.has_free_surface_slot());
    assert_eq!(session.decoder().available_surface_slots(), 1);
    assert!(session.decoder().has_free_surface_slot());
    session.configure(&test_video_format()).expect("configure");
    session.decoder_mut().inject_corrupt_pts(Timestamp(20));

    let mut out = Vec::new();
    session.feed(packet(10, true, 1), &mut out).expect("p10");
    session.feed(packet(20, false, 2), &mut out).expect("p20");
    session.feed(packet(30, false, 3), &mut out).expect("p30");

    step.advance_by(Duration::from_millis(1));
    session.advance(&mut out).expect("advance");

    // Pool has only 1 slot: PTS 10 takes it, PTS 20 emits Corrupt (no slot needed), PTS 30 waits for slot.
    assert_eq!(out.len(), 2);
    assert!(matches!(&out[0], DecodeOutput::Picture(p) if p.pts == Timestamp(10)));
    assert!(matches!(&out[1], DecodeOutput::Corrupt(Timestamp(20))));
    assert!(session.waits().waiting_for_surface_slot);
    assert_eq!(session.available_surface_slots(), 0);
    assert!(!session.has_free_surface_slot());

    assert!(session.arm_slot_wake());

    // Dropping PTS 10's surface frees the slot and fires the doorbell.
    out.clear();
    assert_eq!(woke.load(Ordering::Relaxed), 1);
    assert_eq!(session.available_surface_slots(), 1);
    assert!(session.has_free_surface_slot());

    session.advance(&mut out).expect("advance after slot free");
    assert!(!session.waits().waiting_for_surface_slot);
    assert!(matches!(&out[0], DecodeOutput::Picture(p) if p.pts == Timestamp(30)));

    // Flush resets session state and open-GOP filter.
    session.flush();
    assert!(!session.waits().copies_in_flight);
    out.clear();
    session
        .feed(packet(500, true, 9), &mut out)
        .expect("post-flush key");
    session
        .feed(packet(490, false, 8), &mut out)
        .expect("post-flush leading dropped");
    step.advance_by(Duration::from_millis(1));
    session.advance(&mut out).expect("advance post-flush");
    assert_eq!(out.len(), 1);
    assert!(matches!(&out[0], DecodeOutput::Picture(p) if p.pts == Timestamp(500)));
}

struct FailingDecoder {
    fail_configure: bool,
    feed_error: Option<MediaError>,
}

impl VideoDecoder for FailingDecoder {
    fn configure(&mut self, _format: &VideoFormat) -> Result<(), MediaError> {
        if self.fail_configure {
            return Err(MediaError::Unsupported("bad profile".into()));
        }
        Ok(())
    }

    fn probe(&mut self) -> DecodeProbe {
        DecodeProbe::default()
    }

    fn feed(
        &mut self,
        packet: EncodedPacket,
        _out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        if let Some(err) = self.feed_error.clone() {
            return Err((packet, err));
        }
        Ok(())
    }

    fn end_of_stream(&mut self, _out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        Ok(())
    }

    fn advance(&mut self, _out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        Ok(())
    }

    fn waits(&self) -> DecodeWaits {
        DecodeWaits::default()
    }

    fn available_surface_slots(&self) -> usize {
        1
    }

    fn flush(&mut self) {}
}

#[test]
fn decode_session_propagates_non_busy_held_error_and_preserves_state_on_failed_configure() {
    let clock = Clock::stepped(StepClock::new());
    let dec = FailingDecoder {
        fail_configure: false,
        feed_error: None,
    };
    let mut session = DecodeSession::new(dec, clock);
    session
        .configure(&test_video_format())
        .expect("initial configure");

    let mut out = Vec::new();
    // Advance OpenGopFilter past first key (PTS 100) and park a held packet.
    session
        .feed(packet(100, true, 1), &mut out)
        .expect("key 100");
    session
        .hold_packet(packet(110, false, 2))
        .expect("hold 110");

    // A failed reconfigure must preserve both `held` and `open_gop` state.
    session.decoder_mut().fail_configure = true;
    let err = session.configure(&test_video_format()).unwrap_err();
    assert!(matches!(err, MediaError::Unsupported(_)));
    assert!(
        session.has_held(),
        "failed configure must not drop held packet"
    );
    assert!(
        session.open_gop_filter().would_drop(false, Timestamp(90)),
        "failed configure must not reset OpenGopFilter"
    );

    // When the held packet hits a non-Busy error during `feed`, propagate that error instead of
    // masking it as `MediaError::Busy`, and return the new packet untouched.
    session.decoder_mut().feed_error = Some(MediaError::DeviceLost("gpu reset".into()));
    let (returned, err) = session.feed(packet(120, false, 3), &mut out).unwrap_err();
    assert!(
        matches!(err, MediaError::DeviceLost(_)),
        "expected DeviceLost, got {err:?}"
    );
    assert_eq!(returned.pts, Timestamp(120));
    assert_eq!(returned.data.as_slice(), &[3, 120]);
    assert!(session.has_held(), "failed held packet stays held");
}

#[test]
fn decode_session_and_fake_decoder_stamp_flush_generation_across_flushes() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let pool = FakeSurfacePool::new(SurfacePoolSpec {
        width: 32,
        height: 32,
        pixel_format: PixelFormat::Nv12,
        slots: 4,
    })
    .expect("pool");

    // Direct FakeVideoDecoder usage tracks flush_generation independently of DecodeSession.
    let mut direct = FakeVideoDecoder::new(
        FakeVideoDecoderConfig {
            queue_depth: 4,
            reorder_depth: 0,
            decode_latency: Duration::from_millis(1),
        },
        Arc::clone(&pool) as Arc<dyn SurfacePool>,
        clock.clone(),
    )
    .expect("direct decoder");
    assert_eq!(direct.flush_generation(), 0);
    direct.configure(&test_video_format()).expect("configure");
    assert_eq!(
        direct.flush_generation(),
        0,
        "initial configure must keep flush_generation at 0"
    );

    let mut out = Vec::new();
    direct.feed(packet(10, true, 1), &mut out).expect("feed 10");
    step.advance_by(Duration::from_millis(1));
    direct.advance(&mut out).expect("advance 10");
    let pic_gen0 = match out.pop().expect("pic 10") {
        DecodeOutput::Picture(p) => p,
        other => panic!("expected Picture, got {other:?}"),
    };
    assert_eq!(pic_gen0.flush_generation, 0);

    direct.flush();
    assert_eq!(direct.flush_generation(), 1);
    direct.feed(packet(20, true, 2), &mut out).expect("feed 20");
    step.advance_by(Duration::from_millis(1));
    direct.advance(&mut out).expect("advance 20");
    let pic_gen1 = match out.pop().expect("pic 20") {
        DecodeOutput::Picture(p) => p,
        other => panic!("expected Picture, got {other:?}"),
    };
    assert_eq!(pic_gen1.flush_generation, 1);
    assert_eq!(pic_gen0.flush_generation, 0, "old picture retains gen 0");
    drop((pic_gen0, pic_gen1));

    // DecodeSession tracks and stamps flush_generation across flushes.
    let decoder = FakeVideoDecoder::new(
        FakeVideoDecoderConfig {
            queue_depth: 4,
            reorder_depth: 0,
            decode_latency: Duration::from_millis(1),
        },
        pool,
        clock.clone(),
    )
    .expect("session decoder");
    let mut session = DecodeSession::new(decoder, clock);
    assert_eq!(session.flush_generation(), 0);
    session.configure(&test_video_format()).expect("configure");
    assert_eq!(session.flush_generation(), 0);

    session.feed(packet(100, true, 3), &mut out).expect("f100");
    step.advance_by(Duration::from_millis(1));
    session.advance(&mut out).expect("a100");
    let s_pic0 = match out.pop().expect("s_pic0") {
        DecodeOutput::Picture(p) => p,
        other => panic!("expected Picture, got {other:?}"),
    };
    assert_eq!(s_pic0.flush_generation, 0);

    session.flush();
    assert_eq!(session.flush_generation(), 1);
    assert_eq!(session.decoder().flush_generation(), 1);

    session.feed(packet(200, true, 4), &mut out).expect("f200");
    step.advance_by(Duration::from_millis(1));
    session.advance(&mut out).expect("a200");
    let s_pic1 = match out.pop().expect("s_pic1") {
        DecodeOutput::Picture(p) => p,
        other => panic!("expected Picture, got {other:?}"),
    };
    assert_eq!(s_pic1.flush_generation, 1);
    assert_eq!(s_pic0.flush_generation, 0, "old picture retains gen 0");
}

struct EmitThenBusyDecoder {
    pool: Arc<FakeSurfacePool>,
    feed_calls: usize,
    fail_after_emit_on_eos: bool,
}

impl EmitThenBusyDecoder {
    fn make_picture(&self, pts: Timestamp) -> euhedral_media::DecodedPicture {
        euhedral_media::DecodedPicture {
            pts,
            surface: self.pool.try_acquire().expect("surface slot"),
            ready: None,
            // Deliberately wrong sentinel to prove DecodeSession stamps every emitted picture.
            flush_generation: 999,
        }
    }
}

impl VideoDecoder for EmitThenBusyDecoder {
    fn configure(&mut self, _format: &VideoFormat) -> Result<(), MediaError> {
        Ok(())
    }

    fn probe(&mut self) -> DecodeProbe {
        DecodeProbe::default()
    }

    fn feed(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        self.feed_calls += 1;
        if self.feed_calls == 1 {
            // First call (draining the held packet): emit a picture and accept it.
            out.push(DecodeOutput::Picture(self.make_picture(packet.pts)));
            return Ok(());
        }
        // Second call (the new packet): refuse with Busy (still emitting a picture on a
        // later call if tested on an error path).
        Err((packet, MediaError::Busy))
    }

    fn end_of_stream(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        out.push(DecodeOutput::Picture(self.make_picture(Timestamp(500))));
        if self.fail_after_emit_on_eos {
            return Err(MediaError::DeviceLost("device fault during eos".into()));
        }
        out.push(DecodeOutput::EndOfStream);
        Ok(())
    }

    fn advance(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        out.push(DecodeOutput::Picture(self.make_picture(Timestamp(400))));
        Err(MediaError::DeviceLost("device fault during advance".into()))
    }

    fn waits(&self) -> DecodeWaits {
        DecodeWaits::default()
    }

    fn available_surface_slots(&self) -> usize {
        self.pool.available()
    }

    fn flush(&mut self) {}
}

#[test]
fn decode_session_stamps_flush_generation_on_busy_and_error_return_paths() {
    let clock = Clock::stepped(StepClock::new());
    let pool = FakeSurfacePool::new(SurfacePoolSpec {
        width: 32,
        height: 32,
        pixel_format: PixelFormat::Nv12,
        slots: 8,
    })
    .expect("pool");

    let dec = EmitThenBusyDecoder {
        pool: Arc::clone(&pool),
        feed_calls: 0,
        fail_after_emit_on_eos: true,
    };
    let mut session = DecodeSession::new(dec, clock);
    session.configure(&test_video_format()).expect("configure");
    session.flush();
    session.flush();
    assert_eq!(session.flush_generation(), 2);

    // Pre-populate `out` with an older picture from generation 0 to ensure we never overwrite
    // entries that were already in `out` before the call.
    let mut out = vec![DecodeOutput::Picture(euhedral_media::DecodedPicture {
        pts: Timestamp(1),
        surface: pool.try_acquire().expect("old slot"),
        ready: None,
        flush_generation: 0,
    })];

    // Park a held packet, then call `feed` with a new packet: `try_feed_held` drains the held
    // packet (emitting a picture with sentinel 999), and the new packet is refused with `Busy`.
    session
        .hold_packet(packet(100, true, 1))
        .expect("hold packet");
    let (refused, err) = session
        .feed(packet(200, false, 2), &mut out)
        .expect_err("new packet must be refused with Busy");
    assert_eq!(err, MediaError::Busy);
    assert_eq!(refused.pts, Timestamp(200));
    assert_eq!(out.len(), 2);
    match (&out[0], &out[1]) {
        (DecodeOutput::Picture(old), DecodeOutput::Picture(emitted)) => {
            assert_eq!(
                old.flush_generation, 0,
                "prior out entry must stay untouched"
            );
            assert_eq!(emitted.pts, Timestamp(100));
            assert_eq!(
                emitted.flush_generation, 2,
                "picture emitted before Busy refusal must be stamped with current generation"
            );
        }
        other => panic!("unexpected outputs: {other:?}"),
    }

    // Error paths on `advance` and `end_of_stream` must also stamp any emitted pictures.
    assert!(matches!(
        session.advance(&mut out),
        Err(MediaError::DeviceLost(_))
    ));
    match out.last().expect("advance picture") {
        DecodeOutput::Picture(p) => {
            assert_eq!(p.pts, Timestamp(400));
            assert_eq!(p.flush_generation, 2);
        }
        other => panic!("expected Picture, got {other:?}"),
    }

    assert!(matches!(
        session.end_of_stream(&mut out),
        Err(MediaError::DeviceLost(_))
    ));
    match out.last().expect("eos picture") {
        DecodeOutput::Picture(p) => {
            assert_eq!(p.pts, Timestamp(500));
            assert_eq!(p.flush_generation, 2);
        }
        other => panic!("expected Picture, got {other:?}"),
    }
}

#[test]
fn pending_decodes_rises_with_feeds_falls_with_pictures_and_resets_on_flush_and_end_of_stream() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let pool = FakeSurfacePool::new(SurfacePoolSpec {
        width: 64,
        height: 64,
        pixel_format: PixelFormat::Nv12,
        slots: 8,
    })
    .expect("pool");
    let decoder = FakeVideoDecoder::new(
        FakeVideoDecoderConfig {
            queue_depth: 8,
            reorder_depth: 2,
            decode_latency: Duration::from_millis(2),
        },
        pool,
        clock.clone(),
    )
    .expect("decoder");
    let mut session = DecodeSession::new(decoder, clock);
    session.configure(&test_video_format()).expect("configure");
    session.decoder_mut().inject_corrupt_pts(Timestamp(3));

    let mut out = Vec::new();
    assert_eq!(session.waits().pending_decodes, 0);
    for (i, pts) in [1, 2, 3, 4, 5].into_iter().enumerate() {
        session
            .feed(packet(pts, i == 0, 1), &mut out)
            .expect("feed");
        assert_eq!(
            session.waits().pending_decodes,
            i + 1,
            "after feeding {pts}"
        );
    }

    // All five decode: the corrupt one comes out at once and reorder_depth 2 keeps two of the
    // four pictures held, so 5 - 1 corrupt - 2 pictures = 2 pending.
    step.advance_by(Duration::from_millis(2));
    session.advance(&mut out).expect("advance");
    assert_eq!(out.len(), 3, "one Corrupt and two Pictures emitted");
    assert!(
        out.iter()
            .any(|o| matches!(o, DecodeOutput::Corrupt(t) if *t == Timestamp(3)))
    );
    assert_eq!(session.waits().pending_decodes, 2);
    assert_eq!(session.decoder().waits().pending_decodes, 2);

    // A flush drops everything still open.
    session.flush();
    assert_eq!(session.waits().pending_decodes, 0);

    session.feed(packet(10, true, 1), &mut out).expect("feed");
    session.feed(packet(11, false, 1), &mut out).expect("feed");
    assert_eq!(session.waits().pending_decodes, 2);
    out.clear();
    session.end_of_stream(&mut out).expect("eos");
    step.advance_by(Duration::from_millis(2));
    session.advance(&mut out).expect("advance");
    assert!(matches!(out.last(), Some(DecodeOutput::EndOfStream)));
    assert_eq!(session.waits().pending_decodes, 0);
}

/// The fake keeps the `Busy` promise: `feed` refuses only while `pending_decodes > 0`, and a
/// caller that calls `advance` only while `pending_decodes > 0` gets `EndOfStream`. Runs a full
/// queue, B-frame reordering, a corrupt packet and an output pool no larger than the reorder
/// depth.
#[test]
fn fake_decoder_refuses_with_busy_only_while_decodes_are_pending() {
    const STEPS: usize = 1000;
    for queue_depth in [1, 2] {
        let step = StepClock::new();
        let clock = Clock::stepped(step.clone());
        let pool = FakeSurfacePool::new(SurfacePoolSpec {
            width: 64,
            height: 64,
            pixel_format: PixelFormat::Nv12,
            // No more slots than the reorder depth: held pictures take no output slot.
            slots: 2,
        })
        .expect("pool");
        let decoder = FakeVideoDecoder::new(
            FakeVideoDecoderConfig {
                queue_depth,
                reorder_depth: 2,
                decode_latency: Duration::from_millis(2),
            },
            pool,
            clock.clone(),
        )
        .expect("decoder");
        let mut session = DecodeSession::new(decoder, clock);
        session.configure(&test_video_format()).expect("configure");
        session.decoder_mut().inject_corrupt_pts(Timestamp(4));

        let mut out = Vec::new();
        let mut refusals = 0;
        for pts in 1..=12 {
            let mut pending = Some(packet(pts, pts == 1, 1));
            let taken = (0..STEPS).any(|_| {
                match session.feed(pending.take().expect("pending packet"), &mut out) {
                    Ok(()) => true,
                    Err((returned, MediaError::Busy)) => {
                        refusals += 1;
                        assert!(
                            session.waits().pending_decodes > 0,
                            "feed refused packet {pts} with Busy while nothing is pending"
                        );
                        pending = Some(returned);
                        step.advance_by(Duration::from_millis(1));
                        session.advance(&mut out).expect("advance");
                        out.clear();
                        false
                    }
                    Err((_, err)) => panic!("feed packet {pts}: {err}"),
                }
            });
            assert!(
                taken,
                "the fake never took packet {pts} while advancing on Busy"
            );
        }
        assert!(refusals > 0, "queue depth {queue_depth} refused a packet");

        session.end_of_stream(&mut out).expect("end of stream");
        let mut ended = false;
        let drained = (0..STEPS).any(|_| {
            ended |= out
                .drain(..)
                .any(|o| matches!(o, DecodeOutput::EndOfStream));
            if session.waits().pending_decodes == 0 {
                return true;
            }
            step.advance_by(Duration::from_millis(1));
            session.advance(&mut out).expect("advance");
            false
        });
        assert!(drained, "pending_decodes never read 0 after end of stream");
        assert!(ended, "EndOfStream came out before pending_decodes read 0");
    }
}

struct ReleaseLog(ClaimCell<Vec<(u32, PresentationRelease)>>);

impl PresentationReleaseSink for ReleaseLog {
    fn release(&self, index: u32, action: PresentationRelease) {
        self.0
            .try_claim()
            .expect("release log")
            .push((index, action));
    }
}

#[test]
fn each_presentation_buffer_releases_once_with_its_selected_action() {
    let releases = Arc::new(ReleaseLog(ClaimCell::new(Vec::new())));
    let timed = PresentationBuffer::new(releases.clone(), 2, Some(17));
    let picture = DecodedPicture {
        pts: Timestamp(7),
        surface: VideoSurface {
            slot: 2,
            layout: SurfaceLayout::tight(32, 32, PixelFormat::Nv12).expect("surface layout"),
            memory: SurfaceMemory::Presentation(timed),
            guard: SurfaceGuard::None,
        },
        ready: None,
        flush_generation: 3,
    };
    assert_eq!(picture.tag(), Some(17));
    let SurfaceMemory::Presentation(buffer) = picture.surface.memory else {
        panic!("expected presentation buffer");
    };
    buffer.present_at(1_234_567_891);
    PresentationBuffer::new(releases.clone(), 4, None).discard();
    drop(PresentationBuffer::new(releases.clone(), 1, None));

    assert_eq!(
        *releases.0.try_claim().expect("release log"),
        [
            (2, PresentationRelease::PresentAt(1_234_567_891)),
            (4, PresentationRelease::Discard),
            (1, PresentationRelease::Discard),
        ],
    );
}

#[test]
fn decoder_without_async_extensions_returns_inputs_untouched() {
    let pool = FakeSurfacePool::new(SurfacePoolSpec {
        width: 32,
        height: 32,
        pixel_format: PixelFormat::Nv12,
        slots: 1,
    })
    .expect("pool");
    let mut decoder = FakeVideoDecoder::new(
        FakeVideoDecoderConfig {
            queue_depth: 1,
            reorder_depth: 0,
            decode_latency: Duration::ZERO,
        },
        pool,
        Clock::stepped(StepClock::new()),
    )
    .expect("decoder");
    decoder.configure(&test_video_format()).expect("configure");

    let input = packet(-901, true, 3);
    let address = input.data.as_slice().as_ptr();
    let mut out = Vec::new();
    let (returned, error) = decoder
        .feed_tagged(input, 56, &mut out)
        .expect_err("decoder must preserve the tag or refuse");
    assert!(matches!(error, MediaError::Unsupported(_)));
    assert_eq!(returned.data.as_slice().as_ptr(), address);
    assert_eq!(returned.pts, Timestamp(-901));
    assert_eq!(returned.dts, Timestamp(-901));
    assert!(returned.key);
    assert!(out.is_empty());
    assert_eq!(decoder.waits().pending_decodes, 0);

    let rings = Arc::new(AtomicUsize::new(0));
    let observed = rings.clone();
    let doorbell: WakeDoorbell = Arc::new(move || {
        observed.fetch_add(1, Ordering::Relaxed);
    });
    let returned_doorbell = decoder
        .set_event_doorbell(Some(doorbell.clone()))
        .expect_err("synchronous decoder should refuse the doorbell")
        .expect("return the original doorbell");
    assert!(Arc::ptr_eq(&returned_doorbell, &doorbell));

    decoder
        .feed(returned, &mut out)
        .expect("feed untagged packet");
    decoder.advance(&mut out).expect("advance");
    let Some(DecodeOutput::Picture(picture)) = out.pop() else {
        panic!("expected host picture from untagged packet");
    };
    assert!(matches!(picture.surface.memory, SurfaceMemory::Host(_)));
    assert_eq!(picture.tag(), None);
    assert_eq!(rings.load(Ordering::Relaxed), 0);
}
