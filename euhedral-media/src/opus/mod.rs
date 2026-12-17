//! Opus decoding through the system libopus, loaded at run time (see [`OPUS_LIBRARY`]).
//!
//! [`OpusDecoder`] decodes Opus packets of any channel mapping family libopus's multistream decoder takes (mono and
//! stereo, Vorbis-order surround up to 7.1, ambisonics of family 2) at 48 kHz, from the stream's [`OpusHead`]. No
//! library is linked and none is bundled: where it is missing, [`OpusDecoder::new`] returns
//! [`MediaError::Unsupported`] naming it and the rest of the crate works. On Windows the application ships the DLL
//! and passes its absolute path in [`OpusConfig::library_path`].
//!
//! Output is interleaved `f32` by default (full scale `1.0`) or 16-bit ([`OpusConfig::sample_format`]); the header's
//! output gain is applied, and the header's pre-skip is trimmed from the start of the stream. A block's `pts` is the
//! converted `pts` of its packet, advanced by the duration of the samples trimmed from that packet.
//!
//! Thread safety: [`OpusDecoder`] is `Send` and driven by one owner at a time via `&mut self`; it is not `Sync`.

pub mod config;
pub(crate) mod ffi;

use std::path::PathBuf;

use crate::audio::{AudioDecoder, AudioFormat, AudioLayout, PcmBlock, SampleFormat};
use crate::audio_out::OutputStage;
use crate::buf::MediaBuf;
use crate::downmix::{Downmix, DownmixSettings};
use crate::error::MediaError;
use crate::pcm::to_i16;
use crate::timebase::frames_to_ticks;
use crate::types::{EncodedPacket, Rational, Timestamp};

pub use config::OpusHead;
pub use ffi::{OPUS_LIBRARY, OPUS_LIBRARY_ENV};

use ffi::{DECODE_RATE, MAX_PACKET_SAMPLES, OPUS_INVALID_PACKET, OpusApi, OpusHandle};

/// Settings of an [`OpusDecoder`].
#[derive(Clone, Debug)]
pub struct OpusConfig {
    /// A file to load libopus from, tried alone when set (absolute on Windows). When unset the loader tries the file
    /// named by [`OPUS_LIBRARY_ENV`], then [`OPUS_LIBRARY`].
    pub library_path: Option<PathBuf>,
    /// The parsed identification header of the stream.
    pub head: OpusHead,
    /// Time base of the packets' `pts` (seconds per tick).
    pub input_time_base: Rational,
    /// Time base of the blocks' `pts`.
    pub output_time_base: Rational,
    /// [`SampleFormat::F32Interleaved`] (the default) or [`SampleFormat::I16Interleaved`].
    pub sample_format: SampleFormat,
    /// Gains used when [`AudioDecoder::set_output_layout`] asks for a downmix.
    pub downmix: DownmixSettings,
}

impl OpusConfig {
    /// Settings for the stream of `head` with packet timestamps in `time_base`, kept for the output, `f32` output and
    /// the default library search and downmix gains.
    pub fn new(head: OpusHead, time_base: Rational) -> Self {
        Self {
            library_path: None,
            head,
            input_time_base: time_base,
            output_time_base: time_base,
            sample_format: SampleFormat::F32Interleaved,
            downmix: DownmixSettings::default(),
        }
    }
}

/// Opus decoder over libopus.
#[derive(Debug)]
pub struct OpusDecoder {
    handle: OpusHandle,
    stage: OutputStage,
    channels: usize,
    format: SampleFormat,
    /// Linear gain of the header's output gain.
    gain: f32,
    /// Samples still to trim from the start of the stream.
    skip_left: usize,
    pcm: Vec<f32>,
}

impl OpusDecoder {
    /// Loads the library and creates a decoder for `config`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::Unsupported`] naming the library when it is missing or for a sample format other than
    /// the two above, [`MediaError::InvalidConfig`] for an invalid head, time base or gain.
    pub fn new(config: OpusConfig) -> Result<Self, MediaError> {
        let head = &config.head;
        if !matches!(
            config.sample_format,
            SampleFormat::F32Interleaved | SampleFormat::I16Interleaved
        ) {
            return Err(MediaError::Unsupported(format!(
                "Opus decodes to F32Interleaved or I16Interleaved samples, not {:?}",
                config.sample_format
            )));
        }
        head.validate()?;
        let stage = OutputStage::new(
            config.downmix,
            config.input_time_base,
            config.output_time_base,
            head.layout()?,
        )?;
        let api = OpusApi::load(config.library_path.as_deref())?;
        let handle = OpusHandle::create(
            api,
            head.channels,
            head.streams,
            head.coupled,
            &head.mapping,
        )?;
        let channels = usize::from(head.channels);
        Ok(Self {
            handle,
            stage,
            channels,
            format: config.sample_format,
            gain: 10f32.powf(f32::from(head.output_gain) / (20.0 * 256.0)),
            skip_left: usize::from(head.pre_skip),
            pcm: vec![0.0; MAX_PACKET_SAMPLES * channels],
        })
    }

    /// Downmixes by `matrix` instead of the ITU coefficients; its input layout must be the stream's layout. This is
    /// how an ambisonic stream is decoded to speakers.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] when the layouts do not match.
    pub fn set_downmix(&mut self, matrix: Downmix) -> Result<(), MediaError> {
        self.stage.set_downmix(matrix)
    }

    fn decode_packet(
        &mut self,
        packet: &EncodedPacket,
        blocks: &mut Vec<PcmBlock>,
    ) -> Result<(), MediaError> {
        let data = packet.data.as_slice();
        if data.is_empty() {
            return Err(MediaError::Corrupt("Opus packet is empty".into()));
        }
        let pts = self.stage.convert_pts(packet.pts)?;
        let samples = self
            .handle
            .packet_samples(data)
            .map_err(|code| self.packet_error(code))?;
        if samples == 0 || samples > MAX_PACKET_SAMPLES {
            return Err(MediaError::Corrupt(format!(
                "Opus packet holds {samples} samples per channel, expected 1..={MAX_PACKET_SAMPLES}"
            )));
        }
        let decoded = self
            .handle
            .decode_float(data, &mut self.pcm, samples)
            .map_err(|code| self.packet_error(code))?;
        let skipped = self.skip_left.min(decoded);
        self.skip_left -= skipped;
        let kept = decoded - skipped;
        if kept == 0 {
            return Ok(());
        }
        let ticks = frames_to_ticks(
            skipped as u64,
            DECODE_RATE as u32,
            self.stage.output_time_base(),
        )?;
        let samples = &mut self.pcm[skipped * self.channels..decoded * self.channels];
        if self.gain != 1.0 {
            for sample in samples.iter_mut() {
                *sample *= self.gain;
            }
        }
        let bytes = match self.format {
            SampleFormat::I16Interleaved => samples
                .iter()
                .flat_map(|s| to_i16(*s).to_le_bytes())
                .collect(),
            _ => samples.iter().flat_map(|s| s.to_le_bytes()).collect(),
        };
        let block = PcmBlock {
            pts: Timestamp::new(pts.ticks().saturating_add(ticks)),
            sample_rate: DECODE_RATE as u32,
            channels: self.channels as u8,
            frames: kept as u32,
            format: self.format,
            data: MediaBuf::from_vec(bytes),
        };
        blocks.push(self.stage.finish(block)?);
        Ok(())
    }

    fn packet_error(&self, code: i32) -> MediaError {
        let message = self.handle.describe(code);
        if code == OPUS_INVALID_PACKET {
            MediaError::Corrupt(format!("libopus rejected the packet: {message}"))
        } else {
            MediaError::Driver {
                call: "opus_multistream_decode_float",
                code,
                message,
            }
        }
    }
}

impl AudioDecoder for OpusDecoder {
    /// Checks that `format` describes the stream: 48 kHz, the head's channel count, a sample format libopus decodes
    /// to (and selects it), and the stream's own layout when one is given. The output layout is chosen with
    /// [`set_output_layout`](Self::set_output_layout).
    fn configure(&mut self, format: &AudioFormat) -> Result<(), MediaError> {
        format.validate()?;
        if !matches!(
            format.format,
            SampleFormat::F32Interleaved | SampleFormat::I16Interleaved
        ) {
            return Err(MediaError::Unsupported(format!(
                "Opus decodes to F32Interleaved or I16Interleaved samples, not {:?}",
                format.format
            )));
        }
        if format.sample_rate != DECODE_RATE as u32 || usize::from(format.channels) != self.channels
        {
            return Err(MediaError::InvalidConfig(format!(
                "the Opus stream is {DECODE_RATE} Hz with {} channels, format says {} Hz with {}",
                self.channels, format.sample_rate, format.channels
            )));
        }
        if !format.layout.roles.is_empty() && &format.layout != self.stage.native() {
            return Err(MediaError::InvalidConfig(
                "the format's layout is not the Opus stream's layout".into(),
            ));
        }
        self.format = format.format;
        Ok(())
    }

    /// Decodes one packet. A packet libopus cannot parse (empty, malformed, or longer than 120 ms) comes back
    /// untouched with the error, the decoder unchanged, and nothing is appended to `out`. A packet that decodes to
    /// fewer samples than the remaining pre-skip yields no block.
    fn decode(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<PcmBlock>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        let mut blocks = Vec::new();
        match self.decode_packet(&packet, &mut blocks) {
            Ok(()) => {
                out.append(&mut blocks);
                Ok(())
            }
            Err(err) => Err((packet, err)),
        }
    }

    /// Opus holds no decoded samples between packets: nothing is appended.
    fn flush(&mut self, _out: &mut Vec<PcmBlock>) -> Result<(), MediaError> {
        Ok(())
    }

    /// The layout of the emitted blocks: the stream's, or the one chosen.
    fn layout(&self) -> &AudioLayout {
        self.stage.layout()
    }

    /// Chooses the layout of the emitted blocks: the stream's own, or a speaker layout with fewer channels reached
    /// by the ITU downmix of [`OpusConfig::downmix`] (mono or stereo only; see [`set_downmix`](Self::set_downmix)
    /// for other targets and for ambisonic streams).
    fn set_output_layout(&mut self, layout: AudioLayout) -> Result<(), MediaError> {
        self.stage.set_output_layout(layout)
    }
}
