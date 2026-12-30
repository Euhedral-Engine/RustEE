#![allow(
    clippy::disallowed_types,
    reason = "Host fake uses channels as deterministic test gates."
)]

use std::os::unix::net::UnixDatagram;
use std::sync::mpsc::{self, Receiver, Sender};
use std::time::Duration;

use super::super::*;
use super::*;
use crate::surface::{PresentationRelease, SurfaceMemory};
use crate::{ColorInfo, DecodedPicture, MediaBuf, MediaBufPool, PixelFormat, Rational, Timestamp};

enum Trace {
    Started(Arc<CallbackSink>),
    Submitted(i64),
    Released(u32, PresentationRelease),
    Unregistered,
}

struct FakeFactory {
    trace: Sender<Trace>,
    fail_open: Option<Receiver<()>>,
}

impl CodecFactory for FakeFactory {
    type Codec = FakeCodec;

    fn open(
        &mut self,
        _format: &Format,
        callback: Arc<CallbackSink>,
    ) -> Result<FakeCodec, MediaError> {
        self.trace
            .send(Trace::Started(callback))
            .expect("start trace");
        if let Some(gate) = self.fail_open.take() {
            gate.recv_timeout(Duration::from_secs(5))
                .expect("missing fake open failure command");
            return Err(MediaError::DeviceLost("fake open failure".into()));
        }
        Ok(FakeCodec(self.trace.clone()))
    }
}

struct FakeCodec(Sender<Trace>);

impl Codec for FakeCodec {
    fn name(&self) -> &str {
        "fake-android"
    }

    fn queue(
        &mut self,
        _index: u32,
        _data: &[u8],
        token: i64,
        _eos: bool,
    ) -> Result<(), MediaError> {
        self.0.send(Trace::Submitted(token)).expect("submit trace");
        Ok(())
    }

    fn release(&mut self, index: u32, action: PresentationRelease) -> Result<(), MediaError> {
        self.0
            .send(Trace::Released(index, action))
            .expect("release trace");
        Ok(())
    }

    fn unregister(&mut self) {
        self.0.send(Trace::Unregistered).expect("unregister trace");
    }
}

struct Harness {
    decoder: AndroidVideoDecoder,
    trace: Receiver<Trace>,
    wake: UnixDatagram,
    outputs: VecDeque<DecodeOutput>,
}

impl Harness {
    fn new() -> Self {
        Self::with_config(
            AndroidDecoderConfig {
                queue_depth: 4,
                event_capacity: 8,
                ..AndroidDecoderConfig::default()
            },
            None,
        )
    }

    fn with_config(config: AndroidDecoderConfig, fail_open: Option<Receiver<()>>) -> Self {
        let (trace, read_trace) = mpsc::channel();
        let mut decoder =
            AndroidVideoDecoder::with_factory(FakeFactory { trace, fail_open }, config)
                .expect("test decoder");
        let (wake, signal) = UnixDatagram::pair().expect("wake pipe");
        signal.set_nonblocking(true).expect("nonblocking doorbell");
        decoder
            .set_event_doorbell(Some(Arc::new(move || {
                let _ = signal.send(&[1]);
            })))
            .map_err(|_| "doorbell install refused")
            .unwrap();
        decoder.configure(&test_format()).expect("configure");
        Self {
            decoder,
            trace: read_trace,
            wake,
            outputs: VecDeque::new(),
        }
    }

    fn trace(&self, waiting_for: &str) -> Trace {
        self.trace
            .recv_timeout(Duration::from_secs(5))
            .unwrap_or_else(|error| panic!("missing {waiting_for}: {error}"))
    }

    fn started(&self) -> Arc<CallbackSink> {
        let Trace::Started(callback) = self.trace("fresh callback registration") else {
            panic!("expected callback registration");
        };
        callback
    }

    fn submit(&mut self, callback: &CallbackSink, index: u32, tag: u64) -> i64 {
        self.submit_at(callback, index, tag, Instant::now())
    }

    fn submit_at(&mut self, callback: &CallbackSink, index: u32, tag: u64, at: Instant) -> i64 {
        callback.push(CodecEvent::Input(index));
        let mut out = Vec::new();
        self.decoder
            .submit(test_packet(), Some(tag), at, &mut out)
            .expect("feed packet");
        assert!(out.is_empty());
        let Trace::Submitted(token) = self.trace("native packet submission") else {
            panic!("expected native packet submission");
        };
        token
    }

    fn output(&mut self) -> DecodeOutput {
        let mut out = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            if let Some(event) = self.outputs.pop_front() {
                return event;
            }
            let result = self.decoder.advance(&mut out);
            self.outputs.extend(out.drain(..));
            if let Some(event) = self.outputs.pop_front() {
                return event;
            }
            result.expect("error must publish a failed output");
            let remaining = deadline.saturating_duration_since(Instant::now());
            assert!(!remaining.is_zero(), "missing decoder event");
            self.wake
                .set_read_timeout(Some(remaining))
                .expect("hang guard");
            self.wake
                .recv(&mut [0])
                .expect("missing decoder event wake");
        }
    }

    fn picture(&mut self) -> DecodedPicture {
        let DecodeOutput::Picture(picture) = self.output() else {
            panic!("expected decoded picture");
        };
        picture
    }

    fn release(&self, expected_index: u32, expected_action: PresentationRelease) {
        let Trace::Released(index, action) = self.trace("native output release") else {
            panic!("expected output release");
        };
        assert_eq!((index, action), (expected_index, expected_action));
    }
}

fn test_format() -> VideoFormat {
    VideoFormat {
        codec: VideoCodec::H264,
        width: 64,
        height: 64,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        pixel_format: PixelFormat::Nv12,
        codec_config: Vec::new(),
    }
}

fn test_packet() -> EncodedPacket {
    EncodedPacket {
        pts: Timestamp(-77_123),
        dts: Timestamp(-90_217),
        key: true,
        data: MediaBuf::from_vec(vec![0, 0, 1, 0x65]),
    }
}

fn output(callback: &CallbackSink, index: u32, token: i64) {
    callback.push(CodecEvent::Output {
        index,
        token,
        picture: true,
        eos: false,
    });
}

#[test]
fn repeated_pts_keep_distinct_tags_when_callbacks_reorder() {
    let mut harness = Harness::new();
    let callback = harness.started();
    let a = harness.submit(&callback, 0, 21);
    let b = harness.submit(&callback, 1, 22);
    assert_ne!(a, b);
    callback.push(CodecEvent::Format {
        width: 48,
        height: 40,
        color: OutputColor::Yuv420,
    });

    output(&callback, 4, b);
    let b = harness.picture();
    assert_eq!(b.pts, Timestamp(-77_123));
    assert_eq!(b.tag(), Some(22));
    assert_eq!((b.surface.layout.width, b.surface.layout.height), (48, 40));
    let SurfaceMemory::Presentation(buffer) = b.surface.memory else {
        panic!("expected presentation lease");
    };
    buffer.present_at(7_777_771);
    harness.release(4, PresentationRelease::PresentAt(7_777_771));

    output(&callback, 4, a);
    let a = harness.picture();
    assert_eq!(a.pts, Timestamp(-77_123));
    assert_eq!(a.tag(), Some(21));
    drop(a);
    harness.release(4, PresentationRelease::Discard);
    harness.decoder.shutdown();
    assert!(matches!(harness.trace.recv().unwrap(), Trace::Unregistered));
    assert!(harness.trace.try_recv().is_err());
}

#[test]
fn flush_discards_old_buffers_and_ignores_callbacks_and_leases_from_the_old_codec() {
    let mut harness = Harness::with_config(
        AndroidDecoderConfig {
            identity_history: 1,
            ..AndroidDecoderConfig::default()
        },
        None,
    );
    let old_callback = harness.started();
    let old_token = harness.submit(&old_callback, 0, 31);
    output(&old_callback, 4, old_token);
    let old = harness.picture();

    harness.decoder.flush();
    assert!(matches!(
        harness.trace("old callback unregister"),
        Trace::Unregistered
    ));
    harness.release(4, PresentationRelease::Discard);
    let fresh_callback = harness.started();

    output(&old_callback, 4, old_token);
    old_callback.push(CodecEvent::Input(1));
    old_callback.push(CodecEvent::Error {
        status: -8,
        action: 0,
    });
    let new_token = harness.submit(&fresh_callback, 0, 32);
    assert_eq!(old_token, new_token, "the test must reuse a native token");
    output(&fresh_callback, 4, new_token);
    let fresh = harness.picture();
    assert!(fresh.flush_generation > old.flush_generation);
    assert_eq!(fresh.tag(), Some(32));

    let SurfaceMemory::Presentation(old_buffer) = old.surface.memory else {
        panic!("expected presentation lease");
    };
    old_buffer.present_at(99);
    drop(fresh);
    harness.release(4, PresentationRelease::Discard);
    harness.decoder.shutdown();
    assert!(matches!(harness.trace.recv().unwrap(), Trace::Unregistered));
    assert!(harness.trace.try_recv().is_err());
}

#[test]
fn async_error_wakes_readers_and_a_new_configuration_recovers() {
    let mut harness = Harness::new();
    let callback = harness.started();
    callback.push(CodecEvent::Error {
        status: -123,
        action: 0,
    });
    assert!(matches!(
        harness.output(),
        DecodeOutput::Failed(MediaError::Driver { code: -123, .. })
    ));
    assert_eq!(harness.decoder.waits().pending_decodes, 0);
    assert!(matches!(
        harness.trace("failed callback unregister"),
        Trace::Unregistered
    ));

    harness.decoder.flush();
    let callback = harness.started();
    let token = harness.submit(&callback, 0, 71);
    output(&callback, 4, token);
    assert_eq!(harness.picture().tag(), Some(71));
    harness.decoder.shutdown();
}

#[test]
fn rejected_explicit_color_configuration_retries_without_color_keys() {
    use super::configure_with_color_fallback;

    let mut attempts = Vec::new();
    let format = configure_with_color_fallback(|explicit| {
        attempts.push(explicit);
        if explicit {
            return Err(MediaError::Driver {
                call: "AMediaCodec_configure",
                code: -22,
                message: "reject explicit color keys".into(),
            });
        }
        Ok(7)
    })
    .expect("fallback without explicit colors");
    assert_eq!(format, 7);
    assert_eq!(attempts, [true, false]);
}

#[test]
fn depth_one_accepts_the_next_packet_before_the_first_picture() {
    let (mut decoder, mut owner, trace) = stepped_decoder(
        AndroidDecoderConfig {
            queue_depth: 1,
            ..AndroidDecoderConfig::default()
        },
        &test_format(),
    );
    let callback = opened_callback(&trace);
    let mut out = Vec::new();
    decoder
        .feed_tagged(test_packet(), 1, &mut out)
        .expect("accept first packet");
    assert!(
        !owner.step(),
        "the owner stages input while no codec slot is available"
    );
    assert!(!decoder.probe().room);
    let (second, error) = decoder
        .feed_tagged(test_packet(), 2, &mut out)
        .expect_err("the staged packet still occupies input capacity");
    assert_eq!(error, MediaError::Busy);
    callback.push(CodecEvent::Input(0));
    assert!(owner.step(), "receive input index");
    assert!(owner.step(), "native codec accepts the first packet");
    assert!(matches!(trace.try_recv().unwrap(), Trace::Submitted(1)));
    assert!(decoder.probe().room);
    decoder
        .feed_tagged(second, 2, &mut out)
        .expect("accept the next packet before any picture");
    assert!(out.is_empty());
    drop(owner);
}

#[test]
fn extra_pictures_are_discarded_without_retiring_another_packet() {
    let mut harness = Harness::new();
    let callback = harness.started();
    let first = harness.submit(&callback, 0, 1);
    let second = harness.submit(&callback, 1, 2);
    output(&callback, 3, first);
    let picture = harness.picture();
    assert_eq!(picture.tag(), Some(1));
    assert_eq!(harness.decoder.waits().pending_decodes, 1);

    output(&callback, 4, first);
    assert!(matches!(harness.output(), DecodeOutput::Corrupt(pts) if pts == picture.pts));
    harness.release(4, PresentationRelease::Discard);
    assert_eq!(harness.decoder.waits().pending_decodes, 1);

    output(&callback, 5, second);
    assert_eq!(harness.picture().tag(), Some(2));
    assert_eq!(harness.decoder.waits().pending_decodes, 0);
    drop(picture);
    harness.decoder.shutdown();
}

#[test]
fn waiting_time_tracks_the_oldest_unretired_submission_in_either_output_order() {
    for oldest_first in [true, false] {
        let mut harness = Harness::new();
        let callback = harness.started();
        let early = Instant::now();
        let late = early + Duration::from_millis(1);
        let a = harness.submit_at(&callback, 0, 1, early);
        let b = harness.submit_at(&callback, 1, 2, late);
        assert_eq!(harness.decoder.waits().decode_submitted_at, Some(early));

        let (first, remaining, remaining_at) = if oldest_first {
            (a, b, late)
        } else {
            (b, a, early)
        };
        output(&callback, 3, first);
        drop(harness.picture());
        assert_eq!(
            harness.decoder.waits().decode_submitted_at,
            Some(remaining_at)
        );
        output(&callback, 4, remaining);
        drop(harness.picture());
        assert_eq!(harness.decoder.waits().decode_submitted_at, None);
        harness.decoder.shutdown();
    }
}

#[test]
fn failed_open_returns_accepted_buffers_to_their_pool() {
    let (fail, gate) = mpsc::channel();
    let mut harness = Harness::with_config(AndroidDecoderConfig::default(), Some(gate));
    let _callback = harness.started();
    let pool = MediaBufPool::new(1, 64).expect("pooled packet");
    let mut data = pool.acquire();
    data.as_mut_vec().extend_from_slice(&[0, 0, 1, 0x65]);
    let allocation = data.as_slice().as_ptr();
    harness
        .decoder
        .feed(
            EncodedPacket {
                data,
                ..test_packet()
            },
            &mut Vec::new(),
        )
        .expect("accept before failed configuration");
    fail.send(()).expect("trigger fake open failure");

    assert!(matches!(
        harness.output(),
        DecodeOutput::Failed(MediaError::DeviceLost(_))
    ));
    assert_eq!(harness.decoder.waits().pending_decodes, 0);
    let returned = pool.acquire();
    assert_eq!(returned.as_slice().as_ptr(), allocation);
    harness.decoder.shutdown();
}

#[test]
fn incompatible_opaque_output_formats_fail_without_changing_a_valid_configuration() {
    let mut harness = Harness::new();
    let callback = harness.started();
    let rejected = VideoFormat {
        pixel_format: PixelFormat::Bgra8,
        ..test_format()
    };
    assert!(matches!(
        harness.decoder.configure(&rejected),
        Err(MediaError::Unsupported(_))
    ));
    let token = harness.submit(&callback, 0, 4);
    callback.push(CodecEvent::Format {
        width: 48,
        height: 40,
        color: OutputColor::Opaque,
    });
    output(&callback, 3, token);
    let picture = harness.picture();
    assert_eq!(
        (picture.surface.layout.width, picture.surface.layout.height),
        (48, 40)
    );
    drop(picture);
    harness.release(3, PresentationRelease::Discard);

    for (iteration, color) in [OutputColor::P010, OutputColor::Unsupported(15)]
        .into_iter()
        .enumerate()
    {
        let callback = if iteration == 0 {
            callback.clone()
        } else {
            harness.decoder.flush();
            harness.started()
        };
        callback.push(CodecEvent::Format {
            width: 48,
            height: 40,
            color,
        });
        assert!(matches!(
            harness.output(),
            DecodeOutput::Failed(MediaError::Unsupported(_))
        ));
        assert!(matches!(
            harness.trace("incompatible codec unregister"),
            Trace::Unregistered
        ));
    }
    harness.decoder.shutdown();
}

fn stepped_decoder(
    config: AndroidDecoderConfig,
    format: &VideoFormat,
) -> (AndroidVideoDecoder, Owner<FakeFactory>, Receiver<Trace>) {
    let (trace, observer) = mpsc::channel();
    let (mut decoder, open_owner) = AndroidVideoDecoder::prepare(
        FakeFactory {
            trace,
            fail_open: None,
        },
        config,
    )
    .expect("prepare fake decoder");
    decoder.configure(format).expect("configure fake decoder");
    let mut owner = open_owner();
    assert!(owner.step(), "activate the initial configuration");
    assert!(owner.step(), "publish the initial configuration");
    (decoder, owner, observer)
}

fn opened_callback(trace: &Receiver<Trace>) -> Arc<CallbackSink> {
    let Trace::Started(callback) = trace.try_recv().expect("codec opened") else {
        panic!("expected codec open");
    };
    callback
}

#[test]
fn stale_input_room_wakes_after_the_new_configuration_was_already_observed() {
    let (mut decoder, mut owner, trace) = stepped_decoder(
        AndroidDecoderConfig {
            queue_depth: 1,
            ..AndroidDecoderConfig::default()
        },
        &test_format(),
    );
    opened_callback(&trace);
    let mut out = Vec::new();

    decoder
        .feed(test_packet(), &mut out)
        .expect("fill queue with an old packet");
    decoder.flush();
    assert!(owner.step(), "replace the codec");
    assert!(owner.step(), "publish the new configuration");
    decoder
        .advance(&mut out)
        .expect("observe new configuration");
    assert!(!decoder.probe().room);
    assert!(!decoder.probe().hardware_ready);
    assert!(owner.step(), "remove the stale packet");
    assert!(decoder.probe().room);
    assert!(decoder.probe().hardware_ready);
    decoder
        .feed(test_packet(), &mut out)
        .expect("submit into recovered room");
    drop(owner);
}

fn step_output(
    decoder: &mut AndroidVideoDecoder,
    owner: &mut Owner<FakeFactory>,
    trace: &Receiver<Trace>,
    callback: &CallbackSink,
    tag: u64,
    output_index: u32,
    out: &mut Vec<DecodeOutput>,
) {
    decoder
        .feed_tagged(test_packet(), tag, out)
        .expect("stage packet");
    callback.push(CodecEvent::Input(0));
    assert!(owner.step(), "take input callback");
    assert!(owner.step(), "queue compressed input");
    let Trace::Submitted(token) = trace.try_recv().expect("packet submitted") else {
        panic!("expected native submission");
    };
    output(callback, output_index, token);
    assert!(owner.step(), "consume output callback");
}

#[test]
fn full_presentation_leases_defer_output_until_release_and_flush_discards_deferred_output() {
    let (mut decoder, mut owner, trace) = stepped_decoder(
        AndroidDecoderConfig {
            event_capacity: 1,
            ..AndroidDecoderConfig::default()
        },
        &test_format(),
    );
    let callback = opened_callback(&trace);
    let mut out = Vec::new();

    step_output(&mut decoder, &mut owner, &trace, &callback, 1, 4, &mut out);
    assert!(owner.step(), "publish the first picture");
    decoder.advance(&mut out).expect("read the first picture");
    let Some(DecodeOutput::Picture(first)) = out.pop() else {
        panic!("first picture")
    };
    assert_eq!(first.tag(), Some(1));
    assert_eq!(decoder.available_surface_slots(), 0);

    step_output(&mut decoder, &mut owner, &trace, &callback, 2, 5, &mut out);
    decoder
        .advance(&mut out)
        .expect("deferred lease is not an error");
    assert!(out.is_empty());
    drop(first);
    assert!(owner.step(), "release held index 4");
    assert!(matches!(
        trace.try_recv().unwrap(),
        Trace::Released(4, PresentationRelease::Discard)
    ));
    assert!(owner.step(), "take the deferred index 5");
    assert!(owner.step(), "publish the deferred picture");
    decoder
        .advance(&mut out)
        .expect("read the deferred picture");
    let Some(DecodeOutput::Picture(second)) = out.pop() else {
        panic!("second picture")
    };
    assert_eq!(second.tag(), Some(2));

    step_output(&mut decoder, &mut owner, &trace, &callback, 3, 6, &mut out);
    decoder.flush();
    assert!(owner.step(), "flush held and deferred pictures");
    assert!(matches!(trace.try_recv().unwrap(), Trace::Unregistered));
    let mut discarded = [0, 0];
    for slot in &mut discarded {
        let Trace::Released(index, PresentationRelease::Discard) = trace.try_recv().unwrap() else {
            panic!("retire old output");
        };
        *slot = index;
    }
    discarded.sort_unstable();
    assert_eq!(discarded, [5, 6]);
    opened_callback(&trace);
    drop(second);
    assert!(trace.try_recv().is_err());
    drop(owner);
}

#[test]
fn a_first_or_extra_picture_outside_history_is_released_and_reported_as_failure() {
    for delivered in [false, true] {
        let mut harness = Harness::with_config(
            AndroidDecoderConfig {
                identity_history: 1,
                ..AndroidDecoderConfig::default()
            },
            None,
        );
        let callback = harness.started();
        let old = harness.submit(&callback, 0, 31);
        if delivered {
            output(&callback, 4, old);
            assert_eq!(harness.picture().tag(), Some(31));
            harness.release(4, PresentationRelease::Discard);
        }

        let fresh = harness.submit(&callback, 0, 32);
        assert_ne!(old, fresh);
        output(&callback, 4, old);
        assert!(matches!(
            harness.output(),
            DecodeOutput::Failed(MediaError::DeviceLost(message))
                if message.contains("outside the retained history")
        ));
        harness.release(4, PresentationRelease::Discard);
        assert_eq!(harness.decoder.waits().pending_decodes, 0);
        harness.decoder.shutdown();
    }
}

#[test]
fn silent_av1_packets_age_out_without_corruption_or_admission_stalls() {
    let history = 2;
    let format = VideoFormat {
        codec: VideoCodec::Av1,
        ..test_format()
    };
    let (mut decoder, mut owner, trace) = stepped_decoder(
        AndroidDecoderConfig {
            queue_depth: 1,
            identity_history: history,
            ..AndroidDecoderConfig::default()
        },
        &format,
    );
    let callback = opened_callback(&trace);
    let base = Instant::now();
    let mut out = Vec::new();

    for offset in 0..32 {
        let data = MediaBuf::from_slice(&[0x12, 0x00]);
        let at = base + Duration::from_millis(offset);
        decoder
            .submit(
                EncodedPacket {
                    data,
                    ..test_packet()
                },
                Some(offset),
                at,
                &mut out,
            )
            .expect("accept a metadata packet");
        callback.push(CodecEvent::Input(0));
        assert!(owner.step(), "accept native input slot");
        assert!(owner.step(), "codec consumes metadata");
        assert!(matches!(trace.try_recv().unwrap(), Trace::Submitted(_)));
        if offset >= history as u64 {
            assert!(owner.step(), "publish silent history expiration");
        }
        decoder.advance(&mut out).expect("retire aged metadata");
        assert!(out.is_empty(), "silence does not establish corruption");
        assert_eq!(
            decoder.waits().pending_decodes,
            (offset as usize + 1).min(history)
        );
        assert_eq!(
            decoder.waits().decode_submitted_at,
            Some(base + Duration::from_millis((offset + 1).saturating_sub(history as u64)))
        );
    }

    decoder.end_of_stream(&mut out).expect("queue EOS");
    callback.push(CodecEvent::Input(0));
    assert!(owner.step(), "receive EOS input slot");
    assert!(owner.step(), "submit EOS");
    assert!(matches!(trace.try_recv().unwrap(), Trace::Submitted(0)));
    callback.push(CodecEvent::Output {
        index: 4,
        token: 0,
        picture: false,
        eos: true,
    });
    assert!(owner.step(), "receive EOS");
    assert!(owner.step(), "publish EOS");
    decoder.advance(&mut out).expect("drain");
    assert!(matches!(out.as_slice(), [DecodeOutput::EndOfStream]));
    assert_eq!(decoder.waits().pending_decodes, 0);
    assert_eq!(decoder.waits().decode_submitted_at, None);
    drop(owner);
}

#[test]
fn picture_identity_survives_sustained_delivery_across_history_revolutions() {
    let mut harness = Harness::with_config(
        AndroidDecoderConfig {
            queue_depth: 1,
            identity_history: 2,
            ..AndroidDecoderConfig::default()
        },
        None,
    );
    let callback = harness.started();
    for tag in 1..33 {
        let token = harness.submit(&callback, 0, tag);
        output(&callback, 4, token);
        let picture = harness.picture();
        assert_eq!(picture.pts, test_packet().pts);
        assert_eq!(picture.tag(), Some(tag));
        assert_eq!(harness.decoder.waits().pending_decodes, 0);
        drop(picture);
        harness.release(4, PresentationRelease::Discard);
    }
    harness.decoder.shutdown();
}

#[test]
fn coalesced_input_acceptance_is_observed_and_failure_after_reset_rings_again() {
    let (mut decoder, mut owner, trace) = stepped_decoder(
        AndroidDecoderConfig {
            queue_depth: 1,
            ..AndroidDecoderConfig::default()
        },
        &test_format(),
    );
    let callback = opened_callback(&trace);
    let rings = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let count = rings.clone();
    assert!(
        decoder
            .set_event_doorbell(Some(Arc::new(move || {
                count.fetch_add(1, Ordering::Relaxed);
            })))
            .is_ok()
    );

    let mut out = Vec::new();
    decoder
        .feed(test_packet(), &mut out)
        .expect("accept pending packet");
    assert!(!decoder.probe().room);
    callback.push(CodecEvent::Input(0));
    assert!(owner.step(), "receive input index");
    decoder.shared.ring();
    assert_eq!(rings.load(Ordering::Relaxed), 2);
    assert!(owner.step(), "accept input and coalesce its wake");
    assert!(matches!(trace.try_recv().unwrap(), Trace::Submitted(1)));
    assert_eq!(rings.load(Ordering::Relaxed), 2);
    decoder
        .advance(&mut out)
        .expect("reset wake and observe acceptance");
    assert!(decoder.probe().room);

    callback.push(CodecEvent::Error {
        status: -123,
        action: 0,
    });
    assert!(owner.step(), "process codec error");
    assert!(owner.step(), "publish codec failure");
    assert_eq!(rings.load(Ordering::Relaxed), 3);
    assert!(decoder.advance(&mut out).is_err());
    assert!(matches!(out.as_slice(), [DecodeOutput::Failed(_)]));
    drop(owner);
}
