//! Asynchronous surface video decoding on Android API 28 and later.

use std::collections::VecDeque;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::thread::{self, JoinHandle};
use std::time::Instant;

use euhedral_data_structures::queues::queue::{Consumer, Producer, Single, SpscQueue};
use euhedral_data_structures::sync::ClaimCell;

use crate::bitstream::BitstreamFraming;
use crate::decode::{DecodeOutput, DecodeProbe, DecodeWaits, VideoDecoder};
use crate::surface::{SurfaceLayout, WakeDoorbell};
use crate::{EncodedPacket, MediaError, PixelFormat, VideoCodec, VideoFormat};

use self::owner::{CodecFactory, Owner};
use self::signal::Signal;

#[cfg(target_os = "android")]
#[allow(unsafe_code)]
mod ffi;
#[cfg(target_os = "android")]
#[allow(unsafe_code)]
mod native;
mod owner;
#[allow(unsafe_code)]
mod signal;

#[cfg(target_os = "android")]
pub use native::NativeWindow;

/// Queue limits for an Android decoder.
#[derive(Clone, Copy, Debug)]
pub struct AndroidDecoderConfig {
    /// Maximum packets waiting in the input queue.
    pub queue_depth: usize,
    /// Maximum queued native callback events and outstanding presentation leases.
    pub event_capacity: usize,
    /// Number of most recent native submissions whose timestamps and tags are retained.
    ///
    /// Must be a power of two. A picture arriving after its identity expires fails the decoder.
    pub identity_history: usize,
}

impl Default for AndroidDecoderConfig {
    fn default() -> Self {
        Self {
            queue_depth: 32,
            event_capacity: 64,
            identity_history: 1024,
        }
    }
}

struct Format {
    layout: SurfaceLayout,
    framing: BitstreamFraming,
    video: VideoFormat,
}

struct Input {
    epoch: u64,
    submission: u64,
    packet: EncodedPacket,
    tag: Option<u64>,
}

#[allow(
    clippy::large_enum_variant,
    reason = "The bounded output queue stores pictures inline."
)]
enum Event {
    Output(DecodeOutput),
    Finished {
        submission: u64,
        output: Option<DecodeOutput>,
    },
    Configured(String),
}

struct Published {
    epoch: u64,
    event: Event,
}

struct Shared {
    signal: Arc<Signal>,
    requested: AtomicU64,
    started: AtomicU64,
    output_slots: AtomicUsize,
    retired_inputs: AtomicU64,
    eos: AtomicU64,
    closing: AtomicBool,
    wake_pending: AtomicBool,
    config: ClaimCell<Option<Format>>,
    doorbell: ClaimCell<Option<WakeDoorbell>>,
}

impl Shared {
    fn ring(&self) {
        if self.wake_pending.swap(true, Ordering::SeqCst) {
            return;
        }
        let Some(doorbell) = self.doorbell.try_claim() else {
            return;
        };
        let callback = doorbell.clone();
        drop(doorbell);
        if let Some(callback) = callback {
            callback();
        }
    }
}

/// A single-owner asynchronous Android video decoder rendering to an acquired native window.
///
/// The native codec runs off the lattice. Configure and flush enqueue a generation transition.
/// Call `advance` on decoder wake to collect completed pictures or asynchronous failures.
pub struct AndroidVideoDecoder {
    shared: Arc<Shared>,
    thread: Option<JoinHandle<()>>,
    input: Producer<Input, Single>,
    output: Consumer<Published, Single>,
    input_capacity: u64,
    epoch: u64,
    pending: VecDeque<(u64, Instant)>,
    next_submission: u64,
    ended: bool,
    eos_pending: bool,
    failure: Option<MediaError>,
    codec_name: Option<String>,
}

impl fmt::Debug for AndroidVideoDecoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AndroidVideoDecoder")
            .field("epoch", &self.epoch)
            .field("pending", &self.pending.len())
            .finish_non_exhaustive()
    }
}

impl AndroidVideoDecoder {
    /// Creates a decoder owning the supplied native-window reference.
    ///
    /// The decoder releases that reference after its native codec stops, even if output tokens
    /// remain held by the caller.
    #[cfg(target_os = "android")]
    pub fn new(window: NativeWindow, config: AndroidDecoderConfig) -> Result<Self, MediaError> {
        Self::with_factory(
            native::Factory {
                window,
                codec_name: None,
            },
            config,
        )
    }

    /// Creates a decoder selecting an exact Android codec component by name.
    #[cfg(target_os = "android")]
    pub fn with_codec_name(
        window: NativeWindow,
        codec_name: &std::ffi::CStr,
        config: AndroidDecoderConfig,
    ) -> Result<Self, MediaError> {
        Self::with_factory(
            native::Factory {
                window,
                codec_name: Some(codec_name.into()),
            },
            config,
        )
    }

    /// Reports the component chosen for the current configuration after `advance` retires it.
    pub fn codec_name(&self) -> Option<&str> {
        self.codec_name.as_deref()
    }

    fn with_factory(
        factory: impl CodecFactory + Send + 'static,
        config: AndroidDecoderConfig,
    ) -> Result<Self, MediaError> {
        let (mut decoder, open_owner) = Self::prepare(factory, config)?;
        decoder.thread = Some(
            thread::Builder::new()
                .name("android-video-decoder".into())
                .spawn(move || open_owner().run())
                .map_err(|error| MediaError::BackendUnavailable(error.to_string()))?,
        );
        Ok(decoder)
    }

    fn prepare<F: CodecFactory + Send>(
        factory: F,
        config: AndroidDecoderConfig,
    ) -> Result<(Self, impl FnOnce() -> Owner<F> + Send), MediaError> {
        if !(1..=65_536).contains(&config.queue_depth)
            || !(1..=65_536).contains(&config.event_capacity)
            || !config.identity_history.is_power_of_two()
            || config.identity_history > 65_536
        {
            return Err(MediaError::InvalidConfig(format!(
                "invalid Android decoder queue limits: {config:?}"
            )));
        }

        let signal =
            Signal::new().map_err(|error| MediaError::BackendUnavailable(error.to_string()))?;
        let shared = Arc::new(Shared {
            signal: Arc::new(signal),
            requested: AtomicU64::new(0),
            started: AtomicU64::new(0),
            output_slots: AtomicUsize::new(0),
            retired_inputs: AtomicU64::new(0),
            eos: AtomicU64::new(0),
            closing: AtomicBool::new(false),
            wake_pending: AtomicBool::new(false),
            config: ClaimCell::new(None),
            doorbell: ClaimCell::new(None),
        });
        let (_, input, commands) = SpscQueue::bounded_with_handles(config.queue_depth);
        let (_, events, output) = SpscQueue::bounded_with_handles(config.queue_depth + 2);
        let pending_capacity =
            config.identity_history + input.capacity() as usize + output.capacity() as usize + 4;
        let owner_shared = shared.clone();
        let open_owner = move || Owner::new(factory, owner_shared, commands, events, config);
        let decoder = Self {
            shared,
            thread: None,
            input,
            output,
            input_capacity: config.queue_depth as u64,
            epoch: 0,
            pending: VecDeque::with_capacity(pending_capacity),
            next_submission: 0,
            ended: false,
            eos_pending: false,
            failure: None,
            codec_name: None,
        };
        Ok((decoder, open_owner))
    }

    /// Waits for native codec teardown. Call outside lattice frames.
    pub fn shutdown(mut self) {
        self.request_shutdown();
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }

    fn request_shutdown(&self) {
        self.shared.closing.store(true, Ordering::Release);
        self.shared.signal.notify();
    }

    fn transition(&mut self, epoch: u64) {
        self.epoch = epoch;
        self.pending.clear();
        self.ended = false;
        self.eos_pending = false;
        self.failure = None;
        self.codec_name = None;
        self.shared.requested.store(self.epoch, Ordering::Release);
        self.shared.signal.notify();
    }

    fn has_input_room(&self) -> bool {
        let retired = self.shared.retired_inputs.load(Ordering::Acquire);
        self.next_submission - retired < self.input_capacity
    }

    fn submit(
        &mut self,
        packet: EncodedPacket,
        tag: Option<u64>,
        submitted_at: Instant,
        out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        if let Err(error) = self.advance(out) {
            return Err((packet, error));
        }
        if self.epoch == 0 {
            return Err((
                packet,
                MediaError::InvalidConfig("decoder is unconfigured".into()),
            ));
        }
        if self.ended {
            return Err((packet, MediaError::EndOfStream));
        }
        if packet.data.is_empty() {
            return Err((packet, MediaError::Corrupt("empty video packet".into())));
        }
        if !self.has_input_room() {
            return Err((packet, MediaError::Busy));
        }

        let submission = self.next_submission;
        let Some(next) = submission.checked_add(1) else {
            return Err((
                packet,
                MediaError::DeviceLost("Android decoder submissions exhausted".into()),
            ));
        };
        if let Err(input) = self.input.offer(Input {
            epoch: self.epoch,
            submission,
            packet,
            tag,
        }) {
            return Err((input.packet, MediaError::Busy));
        }
        self.next_submission = next;
        self.pending.push_back((submission, submitted_at));
        self.shared.signal.notify();
        Ok(())
    }
}

impl Drop for AndroidVideoDecoder {
    fn drop(&mut self) {
        self.request_shutdown();
    }
}

impl VideoDecoder for AndroidVideoDecoder {
    fn configure(&mut self, format: &VideoFormat) -> Result<(), MediaError> {
        format.validate()?;
        if !matches!(
            format.codec,
            VideoCodec::H264 | VideoCodec::Hevc | VideoCodec::Av1
        ) {
            return Err(MediaError::Unsupported(format!(
                "Android video codec {:?}",
                format.codec
            )));
        }
        if i32::try_from(format.width).is_err() || i32::try_from(format.height).is_err() {
            return Err(MediaError::InvalidConfig(format!(
                "Android video dimensions exceed int32: {}x{}",
                format.width, format.height
            )));
        }
        if !matches!(
            (format.pixel_format, format.color.bit_depth),
            (PixelFormat::Nv12, 8) | (PixelFormat::P010, 10)
        ) {
            return Err(MediaError::Unsupported(format!(
                "Android opaque output layout {:?} at {} bits",
                format.pixel_format, format.color.bit_depth,
            )));
        }
        let layout = SurfaceLayout::tight(format.width, format.height, format.pixel_format)?;
        let framing = BitstreamFraming::new(format.codec, &format.codec_config)?;
        let Some(mut config) = self.shared.config.try_claim() else {
            return Err(MediaError::Busy);
        };
        let epoch = self.epoch.checked_add(1).ok_or_else(|| {
            MediaError::DeviceLost("Android decoder generations exhausted".into())
        })?;
        *config = Some(Format {
            layout,
            framing,
            video: format.clone(),
        });
        self.shared.requested.store(epoch, Ordering::Release);
        drop(config);
        self.transition(epoch);
        Ok(())
    }

    fn probe(&mut self) -> DecodeProbe {
        DecodeProbe {
            hardware_ready: self.shared.wake_pending.load(Ordering::Acquire),
            room: self.epoch != 0 && !self.ended && self.failure.is_none() && self.has_input_room(),
        }
    }

    fn feed(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        self.submit(packet, None, Instant::now(), out)
    }

    fn feed_tagged(
        &mut self,
        packet: EncodedPacket,
        tag: u64,
        out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        self.submit(packet, Some(tag), Instant::now(), out)
    }

    fn set_event_doorbell(
        &mut self,
        doorbell: Option<WakeDoorbell>,
    ) -> Result<(), Option<WakeDoorbell>> {
        let Some(mut slot) = self.shared.doorbell.try_claim() else {
            return Err(doorbell);
        };
        let installed = doorbell.clone();
        *slot = doorbell;
        slot.release_seq_cst();
        if self.shared.wake_pending.load(Ordering::SeqCst)
            && let Some(callback) = installed
        {
            callback();
        }
        Ok(())
    }

    fn end_of_stream(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        self.advance(out)?;
        if self.epoch == 0 {
            return Err(MediaError::InvalidConfig("decoder is unconfigured".into()));
        }
        if !self.ended {
            self.ended = true;
            self.eos_pending = true;
            self.shared.eos.store(self.epoch, Ordering::Release);
            self.shared.signal.notify();
        }
        Ok(())
    }

    fn advance(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        // Acquire the owner publication even when it coalesced with an earlier ring.
        self.shared.wake_pending.swap(false, Ordering::SeqCst);
        let mut consumed = false;
        for _ in 0..self.output.capacity() {
            let Some(published) = self.output.poll() else {
                break;
            };
            consumed = true;
            if published.epoch != self.epoch {
                continue;
            }
            match published.event {
                Event::Finished { submission, output } => {
                    if let Ok(index) = self
                        .pending
                        .binary_search_by_key(&submission, |&(id, _)| id)
                    {
                        self.pending.remove(index);
                    }
                    if let Some(output) = output {
                        out.push(output);
                    }
                }
                Event::Configured(codec_name) => self.codec_name = Some(codec_name),
                Event::Output(output) => {
                    match &output {
                        DecodeOutput::EndOfStream => {
                            self.pending.clear();
                            self.eos_pending = false;
                        }
                        DecodeOutput::Failed(error) => {
                            self.pending.clear();
                            self.failure = Some(error.clone());
                        }
                        _ => {}
                    }
                    out.push(output);
                }
            }
        }
        if consumed {
            self.shared.signal.notify();
        }
        self.failure.clone().map_or(Ok(()), Err)
    }

    fn waits(&self) -> DecodeWaits {
        let transitioning = self.shared.started.load(Ordering::Acquire) != self.epoch;
        DecodeWaits {
            decode_submitted_at: self.pending.front().map(|&(_, instant)| instant),
            waiting_for_surface_slot: self.epoch != 0
                && !transitioning
                && self.failure.is_none()
                && self.available_surface_slots() == 0,
            pending_decodes: if self.failure.is_some() {
                0
            } else {
                self.pending.len().max(usize::from(
                    transitioning || self.eos_pending || !self.has_input_room(),
                ))
            },
            ..DecodeWaits::default()
        }
    }

    fn available_surface_slots(&self) -> usize {
        if self.epoch == 0 || self.shared.started.load(Ordering::Acquire) != self.epoch {
            return 0;
        }
        self.shared.output_slots.load(Ordering::Acquire)
    }

    fn flush(&mut self) {
        if self.epoch == 0 {
            return;
        }
        let Some(epoch) = self.epoch.checked_add(1) else {
            self.failure = Some(MediaError::DeviceLost(
                "Android decoder generations exhausted".into(),
            ));
            self.request_shutdown();
            return;
        };
        self.transition(epoch);
    }
}
