use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_graph::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_media::fake::{FakeSurfacePool, FakeVideoDecoder, FakeVideoDecoderConfig};
use euhedral_media::{
    ColorInfo, DecodeOutput, DecodeProbe, DecodeSession, DecodeWaits, EncodedPacket, MediaBuf,
    MediaError, PixelFormat, Rational, SurfaceMemory, SurfacePool, SurfacePoolSpec, Timestamp,
    VideoCodec, VideoDecoder, VideoFormat,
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
