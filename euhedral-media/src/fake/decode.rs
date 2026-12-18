//! Deterministic stepped [`FakeVideoDecoder`] driven by `euhedral_graph::Clock`.

use std::collections::{BTreeSet, VecDeque};
use std::fmt;
use std::sync::Arc;
use std::time::{Duration, Instant};

use euhedral_graph::Clock;

use crate::decode::{DecodeOutput, DecodeProbe, DecodeWaits, DecodedPicture, VideoDecoder};
use crate::error::MediaError;
use crate::surface::{SurfaceMemory, SurfacePool};
use crate::types::{EncodedPacket, Timestamp, VideoFormat};

/// Configuration for [`FakeVideoDecoder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FakeVideoDecoderConfig {
    /// Maximum number of packets in flight before [`VideoDecoder::feed`] returns [`MediaError::Busy`].
    pub queue_depth: usize,
    /// Number of decoded pictures held for PTS reordering before emitting the lowest PTS.
    pub reorder_depth: usize,
    /// Virtual decode latency measured on the decoder's [`Clock`].
    pub decode_latency: Duration,
}

impl Default for FakeVideoDecoderConfig {
    fn default() -> Self {
        Self {
            queue_depth: 4,
            reorder_depth: 0,
            decode_latency: Duration::from_millis(1),
        }
    }
}

struct InFlightDecode {
    pts: Timestamp,
    submitted_at: Instant,
    ready_at: Instant,
    payload: Vec<u8>,
}

struct ReadyPicture {
    pts: Timestamp,
    payload: Vec<u8>,
}

/// Deterministic wall-clock-free [`VideoDecoder`] supporting configurable queue depth, B-frame
/// reorder buffering, corrupt-PTS injection, and `Busy` backpressure.
///
/// Thread safety: `Send`, driven by one owner at a time via `&mut self`.
pub struct FakeVideoDecoder {
    config: FakeVideoDecoderConfig,
    pool: Arc<dyn SurfacePool>,
    clock: Clock,
    format: Option<VideoFormat>,
    in_flight: VecDeque<InFlightDecode>,
    reorder_buf: Vec<ReadyPicture>,
    corrupt_pts: BTreeSet<Timestamp>,
    force_busy: bool,
    eos_received: bool,
    eos_emitted: bool,
    waiting_for_surface_slot: bool,
    flush_generation: u64,
}

impl fmt::Debug for FakeVideoDecoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FakeVideoDecoder")
            .field("config", &self.config)
            .field("configured", &self.format.is_some())
            .field("in_flight", &self.in_flight.len())
            .field("reorder_buf", &self.reorder_buf.len())
            .field("force_busy", &self.force_busy)
            .field("eos_received", &self.eos_received)
            .field("flush_generation", &self.flush_generation)
            .finish()
    }
}

impl FakeVideoDecoder {
    /// Constructs a fake decoder backed by `pool` and `clock`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `config.queue_depth == 0`.
    pub fn new(
        config: FakeVideoDecoderConfig,
        pool: Arc<dyn SurfacePool>,
        clock: Clock,
    ) -> Result<Self, MediaError> {
        if config.queue_depth == 0 {
            return Err(MediaError::InvalidConfig(
                "fake decoder queue_depth must be non-zero, got 0".into(),
            ));
        }
        Ok(Self {
            config,
            pool,
            clock,
            format: None,
            in_flight: VecDeque::with_capacity(config.queue_depth),
            reorder_buf: Vec::with_capacity(config.reorder_depth + 1),
            corrupt_pts: BTreeSet::new(),
            force_busy: false,
            eos_received: false,
            eos_emitted: false,
            waiting_for_surface_slot: false,
            flush_generation: 0,
        })
    }

    /// Returns the current flush generation, starting at `0` and advancing on each
    /// [`VideoDecoder::flush`].
    #[inline]
    pub const fn flush_generation(&self) -> u64 {
        self.flush_generation
    }

    /// Marks `pts` so the next completed decode with that PTS emits [`DecodeOutput::Corrupt`].
    pub fn inject_corrupt_pts(&mut self, pts: Timestamp) {
        self.corrupt_pts.insert(pts);
    }

    /// Forces subsequent [`VideoDecoder::feed`] calls to refuse with [`MediaError::Busy`] when
    /// `busy` is `true`, even with nothing pending: a forced refusal is outside the `Busy` promise
    /// of [`VideoDecoder::feed`].
    pub fn set_busy(&mut self, busy: bool) {
        self.force_busy = busy;
    }

    /// Returns the last configured [`VideoFormat`], if any.
    #[inline]
    pub fn configured_format(&self) -> Option<&VideoFormat> {
        self.format.as_ref()
    }

    /// Emits the lowest-pts held picture while more than `reorder_depth` are held, or all of them
    /// when `drain_all`; each takes an output slot only as it comes out.
    fn drain_reorder(&mut self, out: &mut Vec<DecodeOutput>, drain_all: bool) {
        while !self.reorder_buf.is_empty()
            && (drain_all || self.reorder_buf.len() > self.config.reorder_depth)
        {
            let Some(mut surface) = self.pool.try_acquire() else {
                self.waiting_for_surface_slot = true;
                return;
            };
            let min_idx = self
                .reorder_buf
                .iter()
                .enumerate()
                .min_by_key(|(idx, pic)| (pic.pts, *idx))
                .map(|(idx, _)| idx)
                .expect("reorder buffer is non-empty");
            let pic = self.reorder_buf.remove(min_idx);
            if let SurfaceMemory::Host(ref mut buf) = surface.memory {
                let slice = buf.as_mut_vec();
                let copy_len = slice.len().min(pic.payload.len());
                slice[..copy_len].copy_from_slice(&pic.payload[..copy_len]);
            }
            out.push(DecodeOutput::Picture(DecodedPicture {
                pts: pic.pts,
                surface,
                ready: None,
                flush_generation: self.flush_generation,
            }));
        }
    }

    fn retire_ready(&mut self, out: &mut Vec<DecodeOutput>) {
        let now = self.clock.now();
        self.waiting_for_surface_slot = false;
        loop {
            self.drain_reorder(out, self.eos_received && self.in_flight.is_empty());
            // A full reorder buffer waits for an output slot.
            if self.reorder_buf.len() > self.config.reorder_depth {
                break;
            }
            let Some(front) = self.in_flight.front() else {
                break;
            };
            if front.ready_at > now {
                break;
            }
            let job = self.in_flight.pop_front().expect("front was checked");
            if self.corrupt_pts.remove(&job.pts) {
                out.push(DecodeOutput::Corrupt(job.pts));
                continue;
            }
            self.reorder_buf.push(ReadyPicture {
                pts: job.pts,
                payload: job.payload,
            });
        }
        if self.eos_received
            && !self.eos_emitted
            && self.in_flight.is_empty()
            && self.reorder_buf.is_empty()
        {
            self.eos_emitted = true;
            out.push(DecodeOutput::EndOfStream);
        }
    }

    fn clear_pipeline_state(&mut self) {
        self.in_flight.clear();
        self.reorder_buf.clear();
        self.eos_received = false;
        self.eos_emitted = false;
        self.waiting_for_surface_slot = false;
    }
}

impl VideoDecoder for FakeVideoDecoder {
    fn configure(&mut self, format: &VideoFormat) -> Result<(), MediaError> {
        format.validate()?;
        self.clear_pipeline_state();
        self.format = Some(format.clone());
        Ok(())
    }

    fn probe(&mut self) -> DecodeProbe {
        let now = self.clock.now();
        let hardware_ready = self
            .in_flight
            .front()
            .is_some_and(|job| job.ready_at <= now)
            || (self.eos_received && !self.eos_emitted && self.in_flight.is_empty());
        let room = !self.force_busy
            && !self.eos_received
            && self.in_flight.len() < self.config.queue_depth;
        DecodeProbe {
            hardware_ready,
            room,
        }
    }

    fn feed(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        if self.format.is_none() {
            return Err((
                packet,
                MediaError::InvalidConfig("fake decoder is not configured".into()),
            ));
        }
        if self.eos_received {
            return Err((packet, MediaError::EndOfStream));
        }
        if self.force_busy || self.in_flight.len() >= self.config.queue_depth {
            return Err((packet, MediaError::Busy));
        }
        let now = self.clock.now();
        self.in_flight.push_back(InFlightDecode {
            pts: packet.pts,
            submitted_at: now,
            ready_at: now + self.config.decode_latency,
            payload: packet.data.as_slice().to_vec(),
        });
        self.retire_ready(out);
        Ok(())
    }

    fn end_of_stream(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        if self.format.is_none() {
            return Err(MediaError::InvalidConfig(
                "fake decoder is not configured".into(),
            ));
        }
        self.eos_received = true;
        self.retire_ready(out);
        Ok(())
    }

    fn advance(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        self.retire_ready(out);
        Ok(())
    }

    fn waits(&self) -> DecodeWaits {
        DecodeWaits {
            decode_submitted_at: self.in_flight.front().map(|job| job.submitted_at),
            copies_in_flight: !self.in_flight.is_empty(),
            waiting_for_surface_slot: self.waiting_for_surface_slot,
            pending_decodes: self.in_flight.len() + self.reorder_buf.len(),
        }
    }

    #[inline]
    fn available_surface_slots(&self) -> usize {
        self.pool.available()
    }

    #[inline]
    fn arm_slot_wake(&mut self) -> bool {
        self.pool.arm_wake()
    }

    fn flush(&mut self) {
        self.flush_generation = self.flush_generation.wrapping_add(1);
        self.clear_pipeline_state();
    }
}
