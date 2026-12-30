//! Deterministic wall-clock-free [`FakeVideoEncoder`] and lock-free [`FakeBitstreamLocker`].

use std::sync::Arc;
use std::time::Duration;

use euhedral_data_structures::sync::{ClaimCell, Mailbox};

use crate::encode::{
    EncodeConfig, EncodeInput, EncodeMeta, EncodeStatus, RateControl, VideoEncoder,
};
use crate::error::MediaError;
use crate::lock_runner::{BitstreamLocker, FailedLockDisposition, LockedFrame};
use crate::types::Timestamp;

/// Configuration for [`FakeVideoEncoder`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FakeVideoEncoderConfig {
    /// Synthetic lock wait duration reported for IDR frames (no sleep is performed).
    pub idr_lock_wait: Duration,
    /// Synthetic lock wait duration reported for non-IDR frames (no sleep is performed).
    pub p_lock_wait: Duration,
    /// Out-of-band codec headers returned by [`VideoEncoder::configure`].
    pub headers: Vec<u8>,
}

impl Default for FakeVideoEncoderConfig {
    fn default() -> Self {
        Self {
            idr_lock_wait: Duration::from_micros(400),
            p_lock_wait: Duration::from_micros(100),
            headers: vec![0x00, 0x00, 0x00, 0x01, 0x67, 0x42, 0x00, 0x1E],
        }
    }
}

#[derive(Debug)]
struct FakeSlot {
    payload: Vec<u8>,
    lock_wait: Duration,
    error: Option<MediaError>,
    pts: Timestamp,
    idr: bool,
}

/// A frame the fake encoder keeps for reordering; its submit supplied `buffer_index`.
#[derive(Debug)]
struct HeldFrame {
    buffer_index: usize,
    slot: FakeSlot,
}

#[derive(Debug)]
struct FakeBitstreamBuffer {
    pending: Mailbox<FakeSlot>,
    lock_error: Mailbox<MediaError>,
    reader: ClaimCell<()>,
}

/// Lock-free [`BitstreamLocker`] paired with [`FakeVideoEncoder`].
///
/// Thread safety: `Send + Sync`; each bitstream buffer slot uses a lock-free [`Mailbox`].
#[derive(Debug)]
pub struct FakeBitstreamLocker {
    slots: Box<[FakeBitstreamBuffer]>,
}

impl FakeBitstreamLocker {
    fn new(buffer_count: usize) -> Arc<Self> {
        let slots = (0..buffer_count)
            .map(|_| FakeBitstreamBuffer {
                pending: Mailbox::new(),
                lock_error: Mailbox::new(),
                reader: ClaimCell::new(()),
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Arc::new(Self { slots })
    }

    fn store(&self, buffer_index: usize, mut slot: FakeSlot) {
        let buffer = &self.slots[buffer_index];
        if let Some(error) = slot.error.take() {
            buffer.lock_error.replace(error);
        }
        buffer.pending.replace(slot);
    }

    fn is_occupied(&self, buffer_index: usize) -> bool {
        let buffer = &self.slots[buffer_index];
        let Some(_reader) = buffer.reader.try_claim() else {
            return true;
        };
        !buffer.pending.is_empty_seq_cst()
    }

    fn clear_all(&self) {
        for slot in &self.slots {
            let _ = slot.pending.take();
            let _ = slot.lock_error.take();
        }
    }
}

impl BitstreamLocker for FakeBitstreamLocker {
    fn lock_bitstream(
        &self,
        buffer_index: usize,
        out: &mut Vec<u8>,
    ) -> Result<LockedFrame, MediaError> {
        self.with_locked_bitstream(buffer_index, &mut |bytes| {
            out.clear();
            out.extend_from_slice(bytes);
        })
    }

    fn failed_lock_disposition(
        &self,
        buffer_index: usize,
        _error: &MediaError,
    ) -> FailedLockDisposition {
        if self
            .slots
            .get(buffer_index)
            .is_some_and(|buffer| !buffer.pending.is_empty_seq_cst())
        {
            return FailedLockDisposition::Retry;
        }
        FailedLockDisposition::Released
    }

    fn with_locked_bitstream(
        &self,
        buffer_index: usize,
        receive: &mut dyn FnMut(&[u8]),
    ) -> Result<LockedFrame, MediaError> {
        let Some(buffer) = self.slots.get(buffer_index) else {
            return Err(MediaError::InvalidConfig(format!(
                "bitstream buffer index {buffer_index} out of range (count {})",
                self.slots.len()
            )));
        };
        let Some(_reader) = buffer.reader.try_claim() else {
            return Err(MediaError::Busy);
        };
        let no_pending_frame = || {
            MediaError::InvalidConfig(format!(
                "bitstream buffer {buffer_index} has no pending frame"
            ))
        };
        // A publisher may already own an empty slot and publish after this read.
        if buffer.pending.is_empty_seq_cst() {
            return Err(no_pending_frame());
        }
        if let Some(error) = buffer.lock_error.take() {
            return Err(error);
        }
        let slot = buffer.pending.take().ok_or_else(no_pending_frame)?;
        receive(&slot.payload);
        Ok(LockedFrame {
            wait: slot.lock_wait,
            pts: slot.pts,
            idr: slot.idr,
        })
    }
}

/// Deterministic wall-clock-free [`VideoEncoder`] reporting synthetic lock waits without sleeping.
///
/// Thread safety: `Send`, driven by one owner at a time via `&mut self`.
#[derive(Debug)]
pub struct FakeVideoEncoder {
    config: FakeVideoEncoderConfig,
    encode_config: Option<EncodeConfig>,
    locker: Arc<FakeBitstreamLocker>,
    force_busy: bool,
    fail_next_flush: bool,
    next_lock_wait: Option<Duration>,
    next_lock_error: Option<MediaError>,
    reconfigured: Vec<RateControl>,
    frames_since_idr: u32,
    submitted_count: u64,
    held: Vec<HeldFrame>,
    locked_pts: Vec<Timestamp>,
}

impl FakeVideoEncoder {
    /// Creates an unconfigured fake encoder with `config`.
    pub fn new(config: FakeVideoEncoderConfig) -> Self {
        Self {
            config,
            encode_config: None,
            locker: FakeBitstreamLocker::new(0),
            force_busy: false,
            fail_next_flush: false,
            next_lock_wait: None,
            next_lock_error: None,
            reconfigured: Vec::new(),
            frames_since_idr: 0,
            submitted_count: 0,
            held: Vec::new(),
            locked_pts: Vec::new(),
        }
    }

    /// Forces subsequent [`VideoEncoder::submit`] calls to refuse with [`MediaError::Busy`] when
    /// `busy` is `true`.
    pub fn set_busy(&mut self, busy: bool) {
        self.force_busy = busy;
    }

    /// Makes the next [`VideoEncoder::flush`] fail with [`MediaError::DeviceLost`] and leave the
    /// held frames in place.
    pub fn fail_next_flush(&mut self) {
        self.fail_next_flush = true;
    }

    /// Overrides the synthetic `lock_wait` duration reported for the next submitted frame.
    pub fn set_next_lock_wait(&mut self, wait: Duration) {
        self.next_lock_wait = Some(wait);
    }

    /// Injects an error to be returned by `lock_bitstream` for the next submitted frame.
    pub fn set_next_lock_error(&mut self, err: MediaError) {
        self.next_lock_error = Some(err);
    }

    /// Returns all rate-control changes applied through [`VideoEncoder::reconfigure_bitrate`].
    #[inline]
    pub fn reconfigured_rate_controls(&self) -> &[RateControl] {
        &self.reconfigured
    }

    /// Total frames accepted by [`VideoEncoder::submit`].
    #[inline]
    pub fn submitted_count(&self) -> u64 {
        self.submitted_count
    }

    /// Number of frames held for reordering until a later submit or drain.
    #[inline]
    pub fn held_count(&self) -> usize {
        self.held.len()
    }

    /// Pts values passed to [`VideoEncoder::frame_locked`], in call order.
    #[inline]
    pub fn locked_pts(&self) -> &[Timestamp] {
        &self.locked_pts
    }

    /// Fills the held frames' buffers in coding order: the newest frame first (the reference),
    /// then the older ones. Buffer `j` of the group receives the `j`-th coded frame.
    fn release_held(&mut self) {
        let mut frames = std::mem::take(&mut self.held);
        let buffers: Vec<usize> = frames.iter().map(|f| f.buffer_index).collect();
        if let Some(newest) = frames.pop() {
            frames.insert(0, newest);
        }
        for (buffer_index, frame) in buffers.into_iter().zip(frames) {
            self.locker.store(buffer_index, frame.slot);
        }
    }
}

impl VideoEncoder for FakeVideoEncoder {
    fn configure(&mut self, config: &EncodeConfig) -> Result<Vec<u8>, MediaError> {
        config.validate()?;
        self.encode_config = Some(config.clone());
        self.locker = FakeBitstreamLocker::new(config.bitstream_buffers);
        self.frames_since_idr = 0;
        self.reconfigured.clear();
        self.held.clear();
        self.locked_pts.clear();
        Ok(self.config.headers.clone())
    }

    fn bitstream_buffer_count(&self) -> usize {
        self.encode_config
            .as_ref()
            .map_or(0, |cfg| cfg.bitstream_buffers)
    }

    fn locker(&self) -> Arc<dyn BitstreamLocker> {
        Arc::clone(&self.locker) as Arc<dyn BitstreamLocker>
    }

    fn submit(
        &mut self,
        input: EncodeInput,
        meta: EncodeMeta,
        buffer_index: usize,
    ) -> Result<EncodeStatus, (EncodeInput, MediaError)> {
        let Some(cfg) = &self.encode_config else {
            return Err((
                input,
                MediaError::InvalidConfig("fake encoder is not configured".into()),
            ));
        };
        if self.force_busy {
            return Err((input, MediaError::Busy));
        }
        if buffer_index >= cfg.bitstream_buffers {
            return Err((
                input,
                MediaError::InvalidConfig(format!(
                    "bitstream buffer index {buffer_index} out of range (count {})",
                    cfg.bitstream_buffers
                )),
            ));
        }
        if self.locker.is_occupied(buffer_index)
            || self.held.iter().any(|f| f.buffer_index == buffer_index)
        {
            return Err((
                input,
                MediaError::InvalidConfig(format!(
                    "bitstream buffer {buffer_index} is still owned by the encoder"
                )),
            ));
        }

        let idr = meta.force_idr
            || self.frames_since_idr == 0
            || (cfg.gop_length > 0 && self.frames_since_idr >= cfg.gop_length);
        self.frames_since_idr = if idr {
            1
        } else {
            self.frames_since_idr.saturating_add(1)
        };
        self.submitted_count += 1;

        let mut payload = Vec::with_capacity(21);
        payload.extend_from_slice(&[0x00, 0x00, 0x00, 0x01]);
        payload.push(if idr { 0x65 } else { 0x41 });
        payload.extend_from_slice(&meta.tag.to_le_bytes());
        payload.extend_from_slice(&meta.pts.0.to_le_bytes());
        if let EncodeInput::Host { ref data, .. } = input {
            let prefix = data.len().min(8);
            payload.extend_from_slice(&data.as_slice()[..prefix]);
        }

        let lock_wait = self.next_lock_wait.take().unwrap_or(if idr {
            self.config.idr_lock_wait
        } else {
            self.config.p_lock_wait
        });
        let error = self.next_lock_error.take();

        let depth = usize::from(cfg.b_frames) + usize::from(cfg.lookahead_depth);
        self.held.push(HeldFrame {
            buffer_index,
            slot: FakeSlot {
                payload,
                lock_wait,
                error,
                pts: meta.pts,
                idr,
            },
        });
        if cfg.lookahead_depth > 0 {
            // Lookahead: one frame leaves per submit once `depth` frames are held.
            if self.held.len() > depth {
                let oldest = self.held.remove(0);
                self.locker.store(oldest.buffer_index, oldest.slot);
                return Ok(EncodeStatus::Queued);
            }
        } else if self.held.len() > depth || (idr && self.held.len() == 1) {
            self.release_held();
            return Ok(EncodeStatus::Queued);
        }
        Ok(EncodeStatus::Busy)
    }

    fn reconfigure_bitrate(&mut self, rate_control: RateControl) -> Result<(), MediaError> {
        rate_control.validate()?;
        let Some(cfg) = self.encode_config.as_mut() else {
            return Err(MediaError::InvalidConfig(
                "fake encoder is not configured".into(),
            ));
        };
        cfg.rate_control = rate_control;
        self.reconfigured.push(rate_control);
        Ok(())
    }

    fn drain(&mut self) -> Result<(), MediaError> {
        self.release_held();
        Ok(())
    }

    fn flush(&mut self) -> Result<(), MediaError> {
        if std::mem::take(&mut self.fail_next_flush) {
            return Err(MediaError::DeviceLost("fake flush failure".into()));
        }
        self.held.clear();
        self.locker.clear_all();
        self.frames_since_idr = 0;
        Ok(())
    }

    fn frame_locked(&mut self, pts: Timestamp) {
        self.locked_pts.push(pts);
    }
}
