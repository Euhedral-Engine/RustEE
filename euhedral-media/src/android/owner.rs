use std::collections::{HashSet, VecDeque};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use euhedral_data_structures::queues::queue::{Consumer, MpscQueue, Multi, Producer, Single};

use super::{AndroidDecoderConfig, Event, Format, Input, Published, Shared, Signal};
use crate::decode::{DecodeOutput, DecodedPicture};
use crate::surface::{
    PresentationBuffer, PresentationRelease, PresentationReleaseSink, SurfaceGuard, SurfaceLayout,
    SurfaceMemory, VideoSurface,
};
use crate::{MediaError, PixelFormat, Timestamp};

#[derive(Clone, Copy)]
pub(super) enum CodecEvent {
    Input(u32),
    Output {
        index: u32,
        token: i64,
        picture: bool,
        eos: bool,
    },
    Format {
        width: u32,
        height: u32,
        color: OutputColor,
    },
    Error {
        status: i32,
        action: i32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OutputColor {
    Opaque,
    Yuv420,
    P010,
    Unsupported(i32),
}

impl OutputColor {
    fn compatible(self, pixel_format: PixelFormat) -> bool {
        matches!(
            (self, pixel_format),
            (Self::Opaque, _) | (Self::Yuv420, PixelFormat::Nv12) | (Self::P010, PixelFormat::P010)
        )
    }
}

pub(super) fn configure_with_color_fallback<T>(
    mut configure: impl FnMut(bool) -> Result<T, MediaError>,
) -> Result<T, MediaError> {
    match configure(true) {
        Err(MediaError::Driver {
            call: "AMediaCodec_configure",
            ..
        }) => configure(false),
        result => result,
    }
}

pub(super) trait CodecFactory {
    type Codec: Codec;

    fn open(
        &mut self,
        format: &Format,
        callback: Arc<CallbackSink>,
    ) -> Result<Self::Codec, MediaError>;
}

pub(super) trait Codec {
    fn name(&self) -> &str;
    fn queue(&mut self, index: u32, data: &[u8], token: i64, eos: bool) -> Result<(), MediaError>;
    fn release(&mut self, index: u32, action: PresentationRelease) -> Result<(), MediaError>;
    fn unregister(&mut self);
}

pub(super) struct CallbackSink {
    signal: Arc<Signal>,
    events: Producer<CodecEvent, Multi>,
    overflow: AtomicBool,
    error: AtomicU64,
}

impl CallbackSink {
    pub(super) fn push(&self, event: CodecEvent) {
        if let CodecEvent::Error { status, action } = event {
            let status = if status == 0 { -10_000 } else { status };
            let encoded = (u64::from(status as u32) << 32) | u64::from(action as u32);
            let _ = self
                .error
                .compare_exchange(0, encoded, Ordering::Release, Ordering::Relaxed);
        } else if self.events.offer(event).is_err() {
            self.overflow.store(true, Ordering::Release);
        }
        self.signal.notify();
    }

    fn error(&self) -> Option<MediaError> {
        let encoded = self.error.load(Ordering::Acquire);
        if encoded == 0 {
            return None;
        }
        Some(MediaError::Driver {
            call: "AMediaCodecOnAsyncError",
            code: (encoded >> 32) as i32,
            message: format!("Android decoder async error, action {}", encoded as i32),
        })
    }
}

struct Releases {
    signal: Arc<Signal>,
    pending: Producer<(u32, PresentationRelease), Multi>,
    live: AtomicBool,
    overflow: AtomicBool,
}

impl PresentationReleaseSink for Releases {
    fn release(&self, index: u32, action: PresentationRelease) {
        if !self.live.load(Ordering::Acquire) {
            return;
        }
        if self.pending.offer((index, action)).is_err() {
            self.overflow.store(true, Ordering::Release);
        }
        self.signal.notify();
    }
}

struct PacketIdentity {
    token: i64,
    submission: Option<u64>,
    pts: Timestamp,
    tag: Option<u64>,
    delivered: bool,
}

struct Running<C: Codec> {
    codec: C,
    callback: Arc<CallbackSink>,
    events: Consumer<CodecEvent, Single>,
    deferred_output: Option<CodecEvent>,
    releases: Arc<Releases>,
    release_requests: Consumer<(u32, PresentationRelease), Single>,
    input_slots: VecDeque<u32>,
    live_output: HashSet<u32>,
    identities: Vec<Option<PacketIdentity>>,
    identity_mask: usize,
    next_token: i64,
    eos_sent: bool,
    layout: SurfaceLayout,
}

impl<C: Codec> Drop for Running<C> {
    fn drop(&mut self) {
        self.releases.live.store(false, Ordering::Release);
        self.codec.unregister();
        if let Some(CodecEvent::Output { index, .. }) = self.deferred_output.take() {
            self.live_output.insert(index);
        }
        for _ in 0..self.events.capacity() {
            let Some(event) = self.events.poll() else {
                break;
            };
            if let CodecEvent::Output { index, .. } = event {
                self.live_output.insert(index);
            }
        }
        for index in self.live_output.drain() {
            let _ = self.codec.release(index, PresentationRelease::Discard);
        }
    }
}

pub(super) struct Owner<F: CodecFactory> {
    running: Option<Running<F::Codec>>,
    factory: F,
    shared: Arc<Shared>,
    input: Consumer<Input, Single>,
    output: Producer<Published, Single>,
    config: AndroidDecoderConfig,
    format: Option<Format>,
    epoch: u64,
    next_input: Option<Input>,
    retired_inputs: u64,
    pending_output: VecDeque<Event>,
    scratch: Vec<u8>,
}

impl<F: CodecFactory> Owner<F> {
    pub(super) fn new(
        factory: F,
        shared: Arc<Shared>,
        input: Consumer<Input, Single>,
        output: Producer<Published, Single>,
        config: AndroidDecoderConfig,
    ) -> Self {
        Self {
            factory,
            shared,
            input,
            output,
            config,
            format: None,
            epoch: 0,
            running: None,
            next_input: None,
            retired_inputs: 0,
            pending_output: VecDeque::with_capacity(config.queue_depth + 2),
            scratch: Vec::new(),
        }
    }

    pub(super) fn run(mut self) {
        while !self.shared.closing.load(Ordering::Acquire) {
            if self.step() {
                continue;
            }
            if let Err(error) = self.shared.signal.wait() {
                self.fail(MediaError::DeviceLost(format!(
                    "Android decoder signal: {error}"
                )));
                self.publish();
                break;
            }
        }
    }

    fn step(&mut self) -> bool {
        let requested = self.shared.requested.load(Ordering::Acquire);
        if requested != self.epoch {
            return self.transition(requested);
        }
        if self.publish() {
            return true;
        }
        let Some(running) = self.running.as_mut() else {
            return self.discard_failed_input();
        };
        if let Some(error) = running.callback.error() {
            self.fail(error);
            return true;
        }
        if running.callback.overflow.load(Ordering::Acquire)
            || running.releases.overflow.load(Ordering::Acquire)
        {
            self.fail(MediaError::DeviceLost(
                "Android codec event queue exhausted".into(),
            ));
            return true;
        }

        if let Some((index, action)) = running.release_requests.poll() {
            let action = if self.shared.requested.load(Ordering::Acquire) == self.epoch {
                action
            } else {
                PresentationRelease::Discard
            };
            if running.live_output.remove(&index) {
                if let Err(error) = running.codec.release(index, action) {
                    self.fail(error);
                } else if self.shared.output_slots.fetch_add(1, Ordering::AcqRel) == 0 {
                    self.shared.ring();
                }
            }
            return true;
        }

        if !self.pending_output.is_empty() {
            return false;
        }
        if running.deferred_output.is_some()
            && running.live_output.len() == self.config.event_capacity
        {
            return false;
        }
        let event = running
            .deferred_output
            .take()
            .or_else(|| running.events.poll());
        if let Some(event) = event {
            if let Err(error) = self.handle(event) {
                self.fail(error);
            }
            return true;
        }
        match self.submit_input() {
            Ok(progress) => progress,
            Err(error) => {
                self.fail(error);
                true
            }
        }
    }

    fn transition(&mut self, requested: u64) -> bool {
        let Some(mut update) = self.shared.config.try_claim() else {
            return false;
        };
        let current = self.shared.requested.load(Ordering::Acquire);
        if requested != current {
            return true;
        }
        if let Some(format) = update.take() {
            self.format = Some(format);
        }
        drop(update);

        self.running = None;
        self.epoch = requested;
        self.pending_output.clear();
        if self
            .next_input
            .as_ref()
            .is_some_and(|input| input.epoch < requested)
        {
            self.next_input = None;
            self.retire_input();
        }

        let Some(format) = &self.format else {
            return true;
        };
        let capacity = self.config.event_capacity;
        let (_, events, event_reader) = MpscQueue::bounded_with_handles(capacity);
        let callback = Arc::new(CallbackSink {
            signal: self.shared.signal.clone(),
            events,
            overflow: AtomicBool::new(false),
            error: AtomicU64::new(0),
        });
        let codec = match self.factory.open(format, callback.clone()) {
            Ok(codec) => codec,
            Err(error) => {
                self.fail(error);
                return true;
            }
        };
        let (_, pending, release_requests) = MpscQueue::bounded_with_handles(capacity);
        let releases = Arc::new(Releases {
            signal: self.shared.signal.clone(),
            pending,
            live: AtomicBool::new(true),
            overflow: AtomicBool::new(false),
        });

        self.pending_output
            .push_back(Event::Configured(codec.name().to_owned()));
        self.running = Some(Running {
            codec,
            callback,
            events: event_reader,
            deferred_output: None,
            releases,
            release_requests,
            input_slots: VecDeque::with_capacity(capacity),
            live_output: HashSet::with_capacity(capacity),
            identities: (0..self.config.identity_history).map(|_| None).collect(),
            identity_mask: self.config.identity_history - 1,
            next_token: 1,
            eos_sent: false,
            layout: format.layout,
        });
        self.shared.output_slots.store(capacity, Ordering::Release);
        self.shared.started.store(requested, Ordering::Release);
        self.shared.ring();
        true
    }

    fn fail(&mut self, error: MediaError) {
        self.running = None;
        self.shared.output_slots.store(0, Ordering::Release);
        self.pending_output.clear();
        for _ in 0..=self.input.capacity() {
            if !self.discard_failed_input() {
                break;
            }
        }
        self.pending_output
            .push_back(Event::Output(DecodeOutput::Failed(error)));
    }

    fn read_input(&mut self) {
        if self.next_input.is_none() {
            self.next_input = self.input.poll();
        }
    }

    fn discard_failed_input(&mut self) -> bool {
        if self.epoch == 0 {
            return false;
        }
        self.read_input();
        if self
            .next_input
            .as_ref()
            .is_some_and(|input| input.epoch <= self.epoch)
        {
            self.next_input = None;
            self.retire_input();
            return true;
        }
        false
    }

    fn retire_input(&mut self) {
        self.retired_inputs += 1;
        self.shared
            .retired_inputs
            .store(self.retired_inputs, Ordering::Release);
        self.shared.ring();
    }

    fn publish(&mut self) -> bool {
        let Some(event) = self.pending_output.pop_front() else {
            return false;
        };
        if let Err(item) = self.output.offer(Published {
            epoch: self.epoch,
            event,
        }) {
            self.pending_output.push_front(item.event);
            return false;
        }
        self.shared.ring();
        true
    }

    fn handle(&mut self, event: CodecEvent) -> Result<(), MediaError> {
        let running = self.running.as_mut().expect("running codec");
        match event {
            CodecEvent::Input(index) => {
                if running.input_slots.len() == self.config.event_capacity
                    || running.input_slots.contains(&index)
                {
                    return Err(MediaError::DeviceLost(
                        "invalid Android codec input slot".into(),
                    ));
                }
                running.input_slots.push_back(index);
            }
            CodecEvent::Output {
                index,
                token,
                picture,
                eos,
            } => {
                if running.live_output.contains(&index) {
                    return Err(MediaError::DeviceLost(
                        "duplicate Android codec output slot".into(),
                    ));
                }
                if picture {
                    let identity_index = token as usize & running.identity_mask;
                    let Some(identity) = running.identities[identity_index]
                        .as_mut()
                        .filter(|identity| identity.token == token)
                    else {
                        running.codec.release(index, PresentationRelease::Discard)?;
                        return Err(MediaError::DeviceLost(format!(
                            "Android codec output identity {token} is outside the retained history"
                        )));
                    };
                    if identity.delivered {
                        running.codec.release(index, PresentationRelease::Discard)?;
                        self.pending_output
                            .push_back(Event::Output(DecodeOutput::Corrupt(identity.pts)));
                        self.finish_eos(eos);
                        return Ok(());
                    }
                    if running.live_output.len() == self.config.event_capacity {
                        running.deferred_output = Some(event);
                        return Ok(());
                    }
                    identity.delivered = true;
                    running.live_output.insert(index);
                    self.shared.output_slots.fetch_sub(1, Ordering::AcqRel);
                    let surface = VideoSurface {
                        slot: index,
                        layout: running.layout,
                        memory: SurfaceMemory::Presentation(PresentationBuffer::new(
                            running.releases.clone(),
                            index,
                            identity.tag,
                        )),
                        guard: SurfaceGuard::None,
                    };
                    let picture = DecodedPicture {
                        pts: identity.pts,
                        surface,
                        ready: None,
                        flush_generation: self.epoch,
                    };
                    let output = DecodeOutput::Picture(picture);
                    let event = match identity.submission.take() {
                        Some(submission) => Event::Finished {
                            submission,
                            output: Some(output),
                        },
                        None => Event::Output(output),
                    };
                    self.pending_output.push_back(event);
                } else {
                    running.codec.release(index, PresentationRelease::Discard)?;
                }
                self.finish_eos(eos);
            }
            CodecEvent::Format {
                width,
                height,
                color,
            } => {
                let pixel_format = running.layout.pixel_format;
                if !color.compatible(pixel_format) {
                    return Err(MediaError::Unsupported(format!(
                        "Android output color {color:?} is incompatible with {pixel_format:?}"
                    )));
                }
                running.layout = SurfaceLayout::tight(width, height, pixel_format)?;
            }
            CodecEvent::Error { .. } => unreachable!("errors use the callback error signal"),
        }
        Ok(())
    }

    fn finish_eos(&mut self, eos: bool) {
        if !eos {
            return;
        }
        self.pending_output
            .push_back(Event::Output(DecodeOutput::EndOfStream));
    }

    fn submit_input(&mut self) -> Result<bool, MediaError> {
        let eos_requested = self.shared.eos.load(Ordering::Acquire) == self.epoch;
        self.read_input();
        let running = self.running.as_mut().expect("running codec");
        if let Some(input) = self.next_input.as_ref() {
            if input.epoch != self.epoch {
                if input.epoch < self.epoch {
                    self.next_input = None;
                    self.retire_input();
                    return Ok(true);
                }
                return Ok(false);
            }
            let Some(index) = running.input_slots.front().copied() else {
                return Ok(false);
            };
            let input = self.next_input.take().expect("current packet");
            let queued = self.queue_input(index, input);
            self.retire_input();
            return queued.map(|()| true);
        }

        if !running.eos_sent
            && eos_requested
            && let Some(index) = running.input_slots.pop_front()
        {
            running.codec.queue(index, &[], 0, true)?;
            running.eos_sent = true;
            return Ok(true);
        }
        Ok(false)
    }

    fn queue_input(&mut self, index: u32, input: Input) -> Result<(), MediaError> {
        let running = self.running.as_mut().expect("running codec");
        let format = self.format.as_ref().expect("configured decoder");
        let mut bytes = input.packet.data.as_slice();
        if format.framing.length_size().is_some() {
            if format.framing.sample(bytes, &mut self.scratch).is_err() {
                self.pending_output.push_back(Event::Finished {
                    submission: input.submission,
                    output: Some(DecodeOutput::Corrupt(input.packet.pts)),
                });
                return Ok(());
            }
            bytes = &self.scratch;
        }
        let token = running.next_token;
        let Some(next) = token.checked_add(1) else {
            return Err(MediaError::DeviceLost(
                "Android decoder timestamp identities exhausted".into(),
            ));
        };
        running.codec.queue(index, bytes, token, false)?;
        running.input_slots.pop_front();
        running.next_token = next;
        let expected_picture = picture_packet(format.video.codec, bytes);
        let identity = PacketIdentity {
            token,
            submission: expected_picture.then_some(input.submission),
            pts: input.packet.pts,
            tag: input.tag,
            delivered: false,
        };
        let identity_index = token as usize & running.identity_mask;
        if let Some(expired) = running.identities[identity_index].replace(identity)
            && let Some(submission) = expired.submission
        {
            self.pending_output.push_back(Event::Finished {
                submission,
                output: None,
            });
        }
        if !expected_picture {
            self.pending_output.push_back(Event::Finished {
                submission: input.submission,
                output: None,
            });
        }
        Ok(())
    }
}

fn picture_packet(codec: crate::VideoCodec, bytes: &[u8]) -> bool {
    use crate::VideoCodec::{Av1, H264, Hevc};
    if codec == Av1 {
        return true;
    }
    bytes.windows(4).any(|window| {
        if window[..3] != [0, 0, 1] {
            return false;
        }
        let kind = window[3];
        match codec {
            H264 => matches!(kind & 0x1f, 1..=5 | 19..=21),
            Hevc => ((kind >> 1) & 0x3f) < 32,
            _ => false,
        }
    })
}

#[cfg(test)]
#[path = "../../tests/unit/android.rs"]
mod tests;
