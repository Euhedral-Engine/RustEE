#![cfg(target_os = "android")]
#![allow(
    unsafe_code,
    reason = "The smoke test owns an NDK image reader and native window."
)]

use std::ffi::c_void;
use std::os::unix::net::UnixDatagram;
use std::ptr::{NonNull, null_mut};
use std::sync::Arc;
use std::time::{Duration, Instant};

use euhedral_media::android::{AndroidDecoderConfig, AndroidVideoDecoder, NativeWindow};
use euhedral_media::{
    ColorInfo, DecodeOutput, DecodedPicture, EncodedPacket, MediaBuf, PixelFormat, Rational,
    SurfaceMemory, Timestamp, VideoCodec, VideoDecoder, VideoFormat,
};

#[repr(C)]
struct ImageReader {
    private: [u8; 0],
}

#[repr(C)]
struct Image {
    private: [u8; 0],
}

#[repr(C)]
struct ImageListener {
    context: *mut c_void,
    available: unsafe extern "C" fn(*mut c_void, *mut ImageReader),
}

#[repr(C)]
struct Timespec {
    seconds: std::ffi::c_long,
    nanos: std::ffi::c_long,
}

#[link(name = "mediandk")]
unsafe extern "C" {
    fn AImageReader_newWithUsage(
        width: i32,
        height: i32,
        format: i32,
        usage: u64,
        max_images: i32,
        reader: *mut *mut ImageReader,
    ) -> i32;
    fn AImageReader_getWindow(reader: *mut ImageReader, window: *mut *mut c_void) -> i32;
    fn AImageReader_setImageListener(reader: *mut ImageReader, listener: *mut ImageListener)
    -> i32;
    fn AImageReader_acquireNextImage(reader: *mut ImageReader, image: *mut *mut Image) -> i32;
    fn AImageReader_delete(reader: *mut ImageReader);
    fn AImage_getTimestamp(image: *const Image, timestamp_ns: *mut i64) -> i32;
    fn AImage_delete(image: *mut Image);
}

unsafe extern "C" {
    fn clock_gettime(clock: i32, timestamp: *mut Timespec) -> i32;
}

struct ImageTarget {
    reader: NonNull<ImageReader>,
    notification: UnixDatagram,
    _callback: Box<UnixDatagram>,
}

impl ImageTarget {
    fn new() -> Self {
        let (notification, callback) = UnixDatagram::pair().expect("image notification socket");
        callback
            .set_nonblocking(true)
            .expect("nonblocking image callback");
        let mut callback = Box::new(callback);
        let mut reader = null_mut();
        // SAFETY: reader receives one owned PRIVATE image reader for GPU sampling.
        assert_eq!(
            unsafe { AImageReader_newWithUsage(320, 240, 0x22, 1 << 8, 3, &mut reader) },
            0
        );
        let reader = NonNull::new(reader).expect("image reader");
        let mut listener = ImageListener {
            context: (&raw mut *callback).cast(),
            available: image_ready,
        };
        // SAFETY: the callback socket stays live until after reader deletion.
        assert_eq!(
            unsafe { AImageReader_setImageListener(reader.as_ptr(), &mut listener) },
            0
        );
        Self {
            reader,
            notification,
            _callback: callback,
        }
    }

    fn window(&self) -> NativeWindow {
        let mut window = null_mut();
        // SAFETY: the image reader owns the window throughout this method.
        assert_eq!(
            unsafe { AImageReader_getWindow(self.reader.as_ptr(), &mut window) },
            0
        );
        unsafe { NativeWindow::acquire(NonNull::new(window).expect("native window")) }
    }

    fn next_image_timestamp(&self) -> i64 {
        let deadline = Instant::now() + Duration::from_secs(12);
        loop {
            let mut image = null_mut();
            // SAFETY: the reader is live and returns an owned image on success.
            let status = unsafe { AImageReader_acquireNextImage(self.reader.as_ptr(), &mut image) };
            if status != 0 {
                assert_eq!(status, -30001, "acquire image");
                wait(&self.notification, deadline, "rendered image");
                continue;
            }
            let mut timestamp = 0;
            // SAFETY: the image belongs to this invocation.
            let status = unsafe { AImage_getTimestamp(image, &mut timestamp) };
            unsafe { AImage_delete(image) };
            assert_eq!(status, 0, "image timestamp");
            return timestamp;
        }
    }
}

impl Drop for ImageTarget {
    fn drop(&mut self) {
        // SAFETY: this instance owns the reader and its callback is still live.
        unsafe { AImageReader_delete(self.reader.as_ptr()) };
    }
}

unsafe extern "C" fn image_ready(context: *mut c_void, _reader: *mut ImageReader) {
    // SAFETY: the image reader's owner holds the callback socket throughout registration.
    let socket = unsafe { &*context.cast::<UnixDatagram>() };
    let _ = socket.send(&[1]);
}

fn wait(socket: &UnixDatagram, deadline: Instant, waiting_for: &str) {
    let remaining = deadline.saturating_duration_since(Instant::now());
    assert!(!remaining.is_zero(), "never received {waiting_for}");
    socket
        .set_read_timeout(Some(remaining))
        .expect("hang guard");
    socket
        .recv(&mut [0])
        .unwrap_or_else(|error| panic!("never received {waiting_for}: {error}"));
}

fn monotonic_ns() -> i64 {
    let mut now = Timespec {
        seconds: 0,
        nanos: 0,
    };
    // SAFETY: now is one writable timespec and 1 is CLOCK_MONOTONIC.
    assert_eq!(unsafe { clock_gettime(1, &mut now) }, 0);
    let nanos = i128::from(now.seconds) * 1_000_000_000 + i128::from(now.nanos);
    i64::try_from(nanos).expect("monotonic clock in nanoseconds")
}

fn queue_picture(
    decoder: &mut AndroidVideoDecoder,
    wake: &UnixDatagram,
    bytes: &[u8],
    tag: u64,
) -> DecodedPicture {
    let pts = Timestamp::new(-1_234_567_891);
    let mut outputs = Vec::new();
    decoder
        .feed_tagged(
            EncodedPacket {
                pts,
                dts: pts,
                key: true,
                data: MediaBuf::from_vec(bytes.to_vec()),
            },
            tag,
            &mut outputs,
        )
        .expect("accept keyframe");
    decoder
        .end_of_stream(&mut outputs)
        .expect("accept end of stream");
    let deadline = Instant::now() + Duration::from_secs(12);
    let mut picture = None;
    loop {
        for output in outputs.drain(..) {
            match output {
                DecodeOutput::Picture(frame) => {
                    assert!(picture.is_none(), "one picture per fixture");
                    assert_eq!(frame.pts, pts);
                    assert_eq!(frame.tag(), Some(tag));
                    picture = Some(frame);
                }
                DecodeOutput::EndOfStream => return picture.expect("decoded keyframe before EOS"),
                output => panic!("unexpected decoder result {output:?}"),
            }
        }
        wait(wake, deadline, "decoded picture and EOS");
        decoder.advance(&mut outputs).expect("decoder output");
    }
}

fn smoke(codec: VideoCodec, bytes: &[u8]) {
    let target = ImageTarget::new();
    let mut decoder = AndroidVideoDecoder::new(target.window(), AndroidDecoderConfig::default())
        .expect("start codec owner");
    let (wake, signal) = UnixDatagram::pair().expect("decoder notification socket");
    signal
        .set_nonblocking(true)
        .expect("nonblocking decoder doorbell");
    decoder
        .set_event_doorbell(Some(Arc::new(move || {
            let _ = signal.send(&[1]);
        })))
        .map_err(|_| "install decoder doorbell")
        .unwrap();
    let format = VideoFormat {
        codec,
        width: 320,
        height: 240,
        rate: Rational::new(1, 1),
        color: ColorInfo::BT709,
        pixel_format: PixelFormat::Nv12,
        codec_config: Vec::new(),
    };
    decoder.configure(&format).expect("queue configure");

    let old = queue_picture(&mut decoder, &wake, bytes, 11);
    eprintln!(
        "{codec:?} selected {}",
        decoder.codec_name().expect("actual component name")
    );
    decoder.flush();
    let fresh = queue_picture(&mut decoder, &wake, bytes, 12);
    assert!(fresh.flush_generation > old.flush_generation);

    let SurfaceMemory::Presentation(stale_buffer) = old.surface.memory else {
        panic!("old output surface did not carry a presentation buffer");
    };
    let SurfaceMemory::Presentation(fresh_buffer) = fresh.surface.memory else {
        panic!("new output surface did not carry a presentation buffer");
    };
    let display_ns = monotonic_ns();
    stale_buffer.present_at(display_ns - 500_000);
    fresh_buffer.present_at(display_ns);
    assert_eq!(target.next_image_timestamp(), display_ns);

    decoder
        .configure(&VideoFormat {
            color: ColorInfo {
                full_range: true,
                ..format.color
            },
            ..format
        })
        .expect("queue reconfigure");
    let reconfigured = queue_picture(&mut decoder, &wake, bytes, 13);
    assert!(reconfigured.flush_generation > fresh.flush_generation);
    let SurfaceMemory::Presentation(buffer) = reconfigured.surface.memory else {
        panic!("reconfigured output did not carry a presentation buffer");
    };
    buffer.discard();
    decoder.shutdown();
}

#[test]
fn android_surface_h264() {
    smoke(
        VideoCodec::H264,
        include_bytes!("fixtures/android/android.h264"),
    );
}

#[test]
fn android_surface_hevc() {
    smoke(
        VideoCodec::Hevc,
        include_bytes!("fixtures/android/android.hevc"),
    );
}

#[test]
fn android_surface_av1() {
    smoke(
        VideoCodec::Av1,
        include_bytes!("fixtures/android/android.obu"),
    );
}

#[test]
fn android_surface_h264_depth_one_multi_packet() {
    let target = ImageTarget::new();
    let config = AndroidDecoderConfig {
        queue_depth: 1,
        ..AndroidDecoderConfig::default()
    };
    let mut decoder = AndroidVideoDecoder::new(target.window(), config).expect("start codec owner");
    let (wake, signal) = UnixDatagram::pair().expect("decoder notification socket");
    signal
        .set_nonblocking(true)
        .expect("nonblocking decoder doorbell");
    decoder
        .set_event_doorbell(Some(Arc::new(move || {
            let _ = signal.send(&[1]);
        })))
        .map_err(|_| "install decoder doorbell")
        .unwrap();
    decoder
        .configure(&VideoFormat {
            codec: VideoCodec::H264,
            width: 320,
            height: 240,
            rate: Rational::new(1, 1),
            color: ColorInfo::BT709,
            pixel_format: PixelFormat::Nv12,
            codec_config: Vec::new(),
        })
        .expect("queue configure");

    let bytes = include_bytes!("fixtures/android/android.h264");
    let mut out = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(12);
    let pts = Timestamp::new(-1_234_567_891);
    for tag in [21, 22] {
        let mut packet = EncodedPacket {
            pts,
            dts: pts,
            key: true,
            data: MediaBuf::from_slice(bytes),
        };
        loop {
            match decoder.feed_tagged(packet, tag, &mut out) {
                Ok(()) => break,
                Err((returned, euhedral_media::MediaError::Busy)) => {
                    packet = returned;
                    if !decoder.probe().room {
                        wait(
                            &wake,
                            deadline,
                            "room for a second packet before end of stream",
                        );
                    }
                }
                Err((_, error)) => panic!("submit packet {tag}: {error}"),
            }
        }
    }
    decoder
        .end_of_stream(&mut out)
        .expect("queue end of stream");

    let mut tags = Vec::new();
    let mut eos = false;
    while !eos {
        for event in out.drain(..) {
            match event {
                DecodeOutput::Picture(picture) => {
                    assert_eq!(picture.pts, pts);
                    tags.push(picture.tag().expect("packet tag"));
                    drop(picture);
                }
                DecodeOutput::EndOfStream => eos = true,
                event => panic!("unexpected decode result {event:?}"),
            }
        }
        if !eos {
            wait(&wake, deadline, "both tagged pictures and end of stream");
            decoder.advance(&mut out).expect("decoder output");
        }
    }
    tags.sort_unstable();
    assert_eq!(tags, [21, 22]);
    assert_eq!(decoder.waits().pending_decodes, 0);
    eprintln!(
        "H264 depth-one multi-packet selected {}",
        decoder.codec_name().expect("component name")
    );
    decoder.shutdown();
}
