//! AAC-LC decoding through the system libfdk-aac, loaded at run time (see [`AAC_LIBRARY`]).
//!
//! [`AacDecoder`] decodes mono, stereo and 5.1 AAC-LC, as raw access units with their AudioSpecificConfig or as ADTS
//! frames, into 16-bit interleaved [`PcmBlock`]s. No library is linked and none is bundled: where it is missing,
//! [`AacDecoder::new`] returns [`MediaError::Unsupported`] naming it and the rest of the crate works. On Windows the
//! application ships the DLL and passes its absolute path in [`AacConfig::library_path`].
//!
//! Output timestamps: each packet's `pts` is converted once, from [`AacConfig::input_time_base`] to
//! [`AacConfig::output_time_base`]; the blocks of one packet continue from it by their frame counts. The decoder does
//! not trim the encoder delay (nor delay the output: the library's output limiter is off): a container that signals one (an edit list) tells the caller how many frames to drop.
//!
//! Thread safety: [`AacDecoder`] is `Send` and driven by one owner at a time via `&mut self`; it is not `Sync`.

pub mod config;
pub(crate) mod ffi;

use std::path::PathBuf;

use crate::audio::{AudioDecoder, AudioFormat, AudioLayout, PcmBlock, SampleFormat};
use crate::audio_out::OutputStage;
use crate::buf::MediaBuf;
use crate::downmix::{Downmix, DownmixSettings};
use crate::error::MediaError;
use crate::timebase::frames_to_ticks;
use crate::types::{EncodedPacket, Rational, Timestamp};

pub use config::{ADTS_HEADER_LEN, AdtsHeader, AudioSpecificConfig};
pub use ffi::{AAC_LIBRARY, AAC_LIBRARY_ENV};

use ffi::{
    AAC_DEC_NOT_ENOUGH_BITS, AAC_PCM_LIMITER_ENABLE, AAC_TPDEC_CLEAR_BUFFER, AacApi, AacHandle,
    TT_MP4_ADTS, TT_MP4_RAW,
};

/// Largest packet accepted in bytes: the AAC limit of 768 bytes per channel for eight channels.
pub const MAX_PACKET_BYTES: usize = 6144;
/// Most frames one packet may decode to.
const MAX_FRAMES_PER_PACKET: usize = 16;
/// Room for eight channels of the largest frame (2048 samples with spectral band replication).
const PCM_SAMPLES: usize = 8 * 2048;
/// `AACDEC_FLUSH`: drain what the decoder holds.
const FLUSH: u32 = 2;

/// How the access units of the stream are framed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AacStream {
    /// Raw access units, one per packet, with the bytes of their AudioSpecificConfig (the `esds` decoder-specific
    /// info of an MP4 track).
    Raw(Vec<u8>),
    /// ADTS frames (one or more per packet); the parameters come from the headers.
    Adts,
}

/// Settings of an [`AacDecoder`].
#[derive(Clone, Debug)]
pub struct AacConfig {
    /// A file to load libfdk-aac from, tried alone when set (absolute on Windows). When unset the loader tries the
    /// file named by [`AAC_LIBRARY_ENV`], then [`AAC_LIBRARY`].
    pub library_path: Option<PathBuf>,
    pub stream: AacStream,
    /// Time base of the packets' `pts` (seconds per tick).
    pub input_time_base: Rational,
    /// Time base of the blocks' `pts`.
    pub output_time_base: Rational,
    /// Gains used when [`AudioDecoder::set_output_layout`] asks for a downmix.
    pub downmix: DownmixSettings,
}

impl AacConfig {
    /// Settings for `stream` with packet timestamps in `time_base`, kept for the output, and the default library
    /// search and downmix gains.
    pub fn new(stream: AacStream, time_base: Rational) -> Self {
        Self {
            library_path: None,
            stream,
            input_time_base: time_base,
            output_time_base: time_base,
            downmix: DownmixSettings::default(),
        }
    }
}

/// AAC-LC decoder over libfdk-aac.
#[derive(Debug)]
pub struct AacDecoder {
    handle: AacHandle,
    stage: OutputStage,
    adts_stream: bool,
    /// Rate of the stream as coded, when known; checked by [`configure`](AudioDecoder::configure).
    rate: Option<u32>,
    /// The `(rate, channel_config)` the first ADTS header gave.
    adts: Option<(u32, u8)>,
    /// Timestamp just after the last block, in the output time base.
    end: Option<(Timestamp, u32)>,
    pcm: Vec<i16>,
}

impl AacDecoder {
    /// Loads the library and opens a decoder for `config`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::Unsupported`] naming the library when it is missing, [`MediaError::InvalidConfig`] for an
    /// invalid time base or gain, and the errors of the library for an AudioSpecificConfig it rejects.
    pub fn new(config: AacConfig) -> Result<Self, MediaError> {
        let (transport, native, rate) = match &config.stream {
            AacStream::Raw(bytes) => {
                let asc = AudioSpecificConfig::parse(bytes)?;
                (TT_MP4_RAW, asc.layout(), Some(asc.sample_rate))
            }
            AacStream::Adts => (TT_MP4_ADTS, AudioLayout::default(), None),
        };
        let stage = OutputStage::new(
            config.downmix,
            config.input_time_base,
            config.output_time_base,
            native,
        )?;
        let api = AacApi::load(config.library_path.as_deref())?;
        let mut handle = AacHandle::open(api, transport)?;
        // The output limiter delays the signal by its look-ahead; the decoder emits samples where the stream puts them.
        handle
            .set_param(AAC_PCM_LIMITER_ENABLE, 0)
            .map_err(|code| driver_error("aacDecoder_SetParam", code))?;
        if let AacStream::Raw(bytes) = &config.stream {
            handle
                .config_raw(bytes)
                .map_err(|code| driver_error("aacDecoder_ConfigRaw", code))?;
        }
        Ok(Self {
            handle,
            stage,
            adts_stream: config.stream == AacStream::Adts,
            rate,
            adts: None,
            end: None,
            pcm: vec![0; PCM_SAMPLES],
        })
    }

    /// Downmixes by `matrix` instead of the ITU coefficients; its input layout must be the stream's layout.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] when the layouts do not match.
    pub fn set_downmix(&mut self, matrix: Downmix) -> Result<(), MediaError> {
        self.stage.set_downmix(matrix)
    }

    /// Decodes `packet` into `blocks`; nothing is appended to the caller's output here.
    fn decode_packet(
        &mut self,
        packet: &EncodedPacket,
        blocks: &mut Vec<PcmBlock>,
    ) -> Result<(), MediaError> {
        let data = packet.data.as_slice();
        if data.is_empty() || data.len() > MAX_PACKET_BYTES {
            return Err(MediaError::Corrupt(format!(
                "AAC packet must hold 1..={MAX_PACKET_BYTES} bytes, got {}",
                data.len()
            )));
        }
        let pts = self.stage.convert_pts(packet.pts)?;
        if self.adts_stream {
            self.check_adts(data)?;
        }
        let rest = self
            .handle
            .fill(data)
            .map_err(|code| driver_error("aacDecoder_Fill", code))?;
        if rest != 0 {
            return Err(MediaError::Corrupt(format!(
                "the decoder took {} of {} bytes",
                data.len() - rest,
                data.len()
            )));
        }
        let mut frames_total = 0u64;
        let mut rate = 0;
        for _ in 0..MAX_FRAMES_PER_PACKET {
            match self.handle.decode_frame(&mut self.pcm, 0) {
                Ok(()) => {}
                Err(AAC_DEC_NOT_ENOUGH_BITS) => break,
                Err(code) => return Err(corrupt_error("aacDecoder_DecodeFrame", code)),
            }
            let (block_rate, frames) = self.take_block(pts, frames_total, blocks)?;
            rate = block_rate;
            frames_total += u64::from(frames);
        }
        if frames_total > 0 {
            let ticks = frames_to_ticks(frames_total, rate, self.stage.output_time_base())?;
            self.end = Some((Timestamp::new(pts.ticks().saturating_add(ticks)), rate));
        }
        Ok(())
    }

    /// Undoes what a failed packet left: the bytes the library kept of it, and the stream parameters a first ADTS
    /// packet had fixed.
    fn forget_failed_packet(&mut self, first: bool) {
        // Best effort: when nothing was handed over, there is nothing to clear.
        let _ = self.handle.set_param(AAC_TPDEC_CLEAR_BUFFER, 1);
        if first && self.adts.take().is_some() {
            self.rate = None;
            // An empty layout is always accepted.
            let _ = self.stage.set_native(AudioLayout::default());
        }
    }

    /// The first ADTS header fixes the layout; later ones must agree.
    fn check_adts(&mut self, data: &[u8]) -> Result<(), MediaError> {
        let header = AdtsHeader::parse(data)?;
        let seen = (header.sample_rate, header.channel_config);
        match self.adts {
            None => {
                self.stage.set_native(header.layout())?;
                self.rate = Some(header.sample_rate);
                self.adts = Some(seen);
            }
            Some(first) if first != seen => {
                return Err(MediaError::Unsupported(format!(
                    "ADTS stream changed from {} Hz configuration {} to {} Hz configuration {}",
                    first.0, first.1, seen.0, seen.1
                )));
            }
            Some(_) => {}
        }
        Ok(())
    }

    /// Turns the frame the library just decoded into a block at `pts` plus `frames_before`; returns its rate and
    /// frame count.
    fn take_block(
        &self,
        pts: Timestamp,
        frames_before: u64,
        blocks: &mut Vec<PcmBlock>,
    ) -> Result<(u32, u32), MediaError> {
        let info = self
            .handle
            .stream_info()
            .ok_or_else(|| MediaError::Driver {
                call: "aacDecoder_GetStreamInfo",
                code: 0,
                message: "the library returned no stream info".into(),
            })?;
        let (rate, frames, channels) = (
            u32::try_from(info.sample_rate),
            u32::try_from(info.frame_size),
            usize::try_from(info.num_channels),
        );
        let (Ok(rate), Ok(frames), Ok(channels)) = (rate, frames, channels) else {
            return Err(MediaError::Corrupt(format!(
                "the decoder reported {} Hz, {} frames, {} channels",
                info.sample_rate, info.frame_size, info.num_channels
            )));
        };
        let samples = frames as usize * channels;
        if rate == 0 || samples == 0 || samples > self.pcm.len() {
            return Err(MediaError::Corrupt(format!(
                "the decoder reported {rate} Hz, {frames} frames, {channels} channels"
            )));
        }
        if channels != self.stage.native().channels() {
            return Err(MediaError::Unsupported(format!(
                "the decoder produced {channels} channels for a {} channel stream",
                self.stage.native().channels()
            )));
        }
        let mut bytes = Vec::with_capacity(samples * 2);
        for sample in &self.pcm[..samples] {
            bytes.extend_from_slice(&sample.to_le_bytes());
        }
        let ticks = frames_to_ticks(frames_before, rate, self.stage.output_time_base())?;
        let block = PcmBlock {
            pts: Timestamp::new(pts.ticks().saturating_add(ticks)),
            sample_rate: rate,
            channels: channels as u8,
            frames,
            format: SampleFormat::I16Interleaved,
            data: MediaBuf::from_vec(bytes),
        };
        blocks.push(self.stage.finish(block)?);
        Ok((rate, frames))
    }
}

impl AudioDecoder for AacDecoder {
    /// Checks that `format` describes the stream: 16-bit interleaved samples, the coded rate and channel count when
    /// known (an ADTS stream knows them from its first packet), and the stream's own layout when one is given. The
    /// output layout is chosen with [`set_output_layout`](Self::set_output_layout).
    fn configure(&mut self, format: &AudioFormat) -> Result<(), MediaError> {
        format.validate()?;
        if format.format != SampleFormat::I16Interleaved {
            return Err(MediaError::Unsupported(format!(
                "AAC decodes to I16Interleaved samples, not {:?}",
                format.format
            )));
        }
        let native = self.stage.native();
        if native.channels() != 0 && usize::from(format.channels) != native.channels() {
            return Err(MediaError::InvalidConfig(format!(
                "the AAC stream has {} channels, format says {}",
                native.channels(),
                format.channels
            )));
        }
        if self.rate.is_some_and(|rate| rate != format.sample_rate) {
            return Err(MediaError::InvalidConfig(format!(
                "the AAC stream is coded at {} Hz, format says {}",
                self.rate.unwrap_or_default(),
                format.sample_rate
            )));
        }
        if !format.layout.roles.is_empty() && native.channels() != 0 && &format.layout != native {
            return Err(MediaError::InvalidConfig(
                "the format's layout is not the AAC stream's layout".into(),
            ));
        }
        Ok(())
    }

    /// Decodes one packet (see [`AacStream`] for its framing). A packet that is empty, over [`MAX_PACKET_BYTES`], has
    /// no valid ADTS header, changes an ADTS stream's parameters, or cannot be mixed to the chosen layout is returned
    /// untouched before the library sees it. A packet the library rejects is also returned with its error;
    /// nothing is appended to `out`, the bytes the library kept of it are cleared, and a first ADTS packet fixes no
    /// stream parameters.
    fn decode(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<PcmBlock>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        let mut blocks = Vec::new();
        let first = self.adts_stream && self.adts.is_none();
        match self.decode_packet(&packet, &mut blocks) {
            Ok(()) => {
                out.append(&mut blocks);
                Ok(())
            }
            Err(err) => {
                self.forget_failed_packet(first);
                Err((packet, err))
            }
        }
    }

    /// Drains the frame the library still holds, if any, then forgets the position: the next packet starts a stream.
    fn flush(&mut self, out: &mut Vec<PcmBlock>) -> Result<(), MediaError> {
        let Some((end, _)) = self.end.take() else {
            return Ok(());
        };
        if self.handle.decode_frame(&mut self.pcm, FLUSH).is_ok() {
            self.take_block(end, 0, out)?;
        }
        Ok(())
    }

    /// The layout of the emitted blocks: the stream's, or the one chosen; empty for an ADTS stream before its first
    /// packet unless one was chosen.
    fn layout(&self) -> &AudioLayout {
        self.stage.layout()
    }

    /// Chooses the layout of the emitted blocks: the stream's own, or a speaker layout with fewer channels reached
    /// by the ITU downmix of [`AacConfig::downmix`] (mono or stereo only; see [`set_downmix`](Self::set_downmix) for
    /// other targets). Refused early for an ADTS stream once its layout is known; before that, the first packet is
    /// refused if the downmix is impossible.
    fn set_output_layout(&mut self, layout: AudioLayout) -> Result<(), MediaError> {
        self.stage.set_output_layout(layout)
    }
}

fn driver_error(call: &'static str, code: i32) -> MediaError {
    MediaError::Driver {
        call,
        code,
        message: format!("libfdk-aac error 0x{code:x}"),
    }
}

/// A library error while decoding data: everything but running out of memory (code 2) is the data's fault.
fn corrupt_error(call: &'static str, code: i32) -> MediaError {
    const AAC_DEC_OUT_OF_MEMORY: i32 = 2;
    if code == AAC_DEC_OUT_OF_MEMORY {
        driver_error(call, code)
    } else {
        MediaError::Corrupt(format!(
            "{call} rejected the packet (libfdk-aac error 0x{code:x})"
        ))
    }
}
