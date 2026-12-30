#![allow(
    clippy::disallowed_types,
    reason = "Host fake uses channels as deterministic test gates."
)]

use std::os::unix::net::UnixDatagram;
use std::sync::mpsc::{self, Receiver, Sender};
use std::time::Duration;

use super::owner::{CallbackSink, Codec, CodecEvent};
use super::*;
use crate::surface::{PresentationRelease, SurfaceMemory};
use crate::{ColorInfo, DecodedPicture, MediaBuf, PixelFormat, Rational, Timestamp};

enum Trace {
    Started(Arc<CallbackSink>),
    Submitted(i64),
    Released(u32, PresentationRelease),
    Unregistered,
}

struct FakeFactory(Sender<Trace>);

impl CodecFactory for FakeFactory {
    type Codec = FakeCodec;

    fn open(
        &mut self,
        _format: &Format,
        callback: Arc<CallbackSink>,
    ) -> Result<FakeCodec, MediaError> {
        self.0.send(Trace::Started(callback)).expect("start trace");
        Ok(FakeCodec(self.0.clone()))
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
}

impl Harness {
    fn new() -> Self {
        let (trace, read_trace) = mpsc::channel();
        let mut decoder = AndroidVideoDecoder::with_factory(
            FakeFactory(trace),
            AndroidDecoderConfig {
                queue_depth: 4,
                event_capacity: 8,
            },
        )
        .expect("test decoder");
        let (wake, signal) = UnixDatagram::pair().expect("wake pipe");
        signal.set_nonblocking(true).expect("nonblocking doorbell");
        decoder
            .set_event_doorbell(Some(Arc::new(move || {
                let _ = signal.send(&[1]);
            })))
            .map_err(|_| "doorbell install refused")
            .unwrap();
        decoder
            .configure(&VideoFormat {
                codec: VideoCodec::H264,
                width: 64,
                height: 64,
                rate: Rational::new(30, 1),
                color: ColorInfo::BT709,
                pixel_format: PixelFormat::Nv12,
                codec_config: Vec::new(),
            })
            .expect("configure");
        Self {
            decoder,
            trace: read_trace,
            wake,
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
        callback.push(CodecEvent::Input(index));
        let packet = EncodedPacket {
            pts: Timestamp(-77_123),
            dts: Timestamp(-90_217),
            key: true,
            data: MediaBuf::from_vec(vec![0, 0, 1, 0x65]),
        };
        let mut out = Vec::new();
        self.decoder
            .feed_tagged(packet, tag, &mut out)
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
            let result = self.decoder.advance(&mut out);
            if let Some(first) = out.pop() {
                assert!(out.is_empty(), "expected a single new event");
                return first;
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
    let mut harness = Harness::new();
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
    use super::owner::configure_with_color_fallback;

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
