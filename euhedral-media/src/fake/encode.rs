//! Deterministic wall-clock-free [`FakeVideoEncoder`] and lock-free [`FakeBitstreamLocker`].

use std::sync::Arc;
use std::time::Duration;

use euhedral_data_structures::sync::Mailbox;

use crate::encode::{
    EncodeConfig, EncodeInput, EncodeMeta, EncodeStatus, RateControl, VideoEncoder,
};
use crate::error::MediaError;
use crate::lock_runner::BitstreamLocker;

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
}

/// Lock-free [`BitstreamLocker`] paired with [`FakeVideoEncoder`].
///
/// Thread safety: `Send + Sync`; each bitstream buffer slot uses a lock-free [`Mailbox`].
#[derive(Debug)]
pub struct FakeBitstreamLocker {
    slots: Box<[Mailbox<FakeSlot>]>,
}

impl FakeBitstreamLocker {
    fn new(buffer_count: usize) -> Arc<Self> {
        let slots = (0..buffer_count)
            .map(|_| Mailbox::new())
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Arc::new(Self { slots })
    }

    fn store(&self, buffer_index: usize, slot: FakeSlot) {
        self.slots[buffer_index].replace(slot);
    }

    fn clear_all(&self) {
        for slot in &self.slots {
            let _ = slot.take();
        }
    }
}

impl BitstreamLocker for FakeBitstreamLocker {
    fn lock_bitstream(
        &self,
        buffer_index: usize,
        out: &mut Vec<u8>,
    ) -> Result<Duration, MediaError> {
        let Some(mailbox) = self.slots.get(buffer_index) else {
            return Err(MediaError::InvalidConfig(format!(
                "bitstream buffer index {buffer_index} out of range (count {})",
                self.slots.len()
            )));
        };
        let Some(slot) = mailbox.take() else {
            return Err(MediaError::InvalidConfig(format!(
                "bitstream buffer {buffer_index} has no pending frame"
            )));
        };
        if let Some(err) = slot.error {
            return Err(err);
        }
        out.clear();
        out.extend_from_slice(&slot.payload);
        Ok(slot.lock_wait)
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
    next_lock_wait: Option<Duration>,
    next_lock_error: Option<MediaError>,
    reconfigured: Vec<RateControl>,
    frames_since_idr: u32,
    submitted_count: u64,
}

impl FakeVideoEncoder {
    /// Creates an unconfigured fake encoder with `config`.
    pub fn new(config: FakeVideoEncoderConfig) -> Self {
        Self {
            config,
            encode_config: None,
            locker: FakeBitstreamLocker::new(0),
            force_busy: false,
            next_lock_wait: None,
            next_lock_error: None,
            reconfigured: Vec::new(),
            frames_since_idr: 0,
            submitted_count: 0,
        }
    }

    /// Forces subsequent [`VideoEncoder::submit`] calls to refuse with [`MediaError::Busy`] when
    /// `busy` is `true`.
    pub fn set_busy(&mut self, busy: bool) {
        self.force_busy = busy;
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
}

impl VideoEncoder for FakeVideoEncoder {
    fn configure(&mut self, config: &EncodeConfig) -> Result<Vec<u8>, MediaError> {
        config.validate()?;
        self.encode_config = Some(config.clone());
        self.locker = FakeBitstreamLocker::new(config.bitstream_buffers);
        self.frames_since_idr = 0;
        self.reconfigured.clear();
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

        self.locker.store(
            buffer_index,
            FakeSlot {
                payload,
                lock_wait,
                error,
            },
        );
        Ok(EncodeStatus::Queued)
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

    fn flush(&mut self) {
        self.locker.clear_all();
        self.frames_since_idr = 0;
    }
}
