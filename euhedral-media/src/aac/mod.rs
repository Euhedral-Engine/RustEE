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

use std::ffi::c_int;
use std::path::PathBuf;
use std::time::Instant;

use crate::audio::{AudioDecoder, AudioFormat, AudioLayout, PcmBlock, SampleFormat};
use crate::audio_out::OutputStage;
use crate::buf::MediaBuf;
use crate::downmix::{Downmix, DownmixSettings};
use crate::error::MediaError;
use crate::stats::{DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS, DriverCallStat};
use crate::timebase::frames_to_ticks;
use crate::types::{EncodedPacket, Rational, Timestamp};

pub use config::{ADTS_HEADER_LEN, AdtsHeader, AudioSpecificConfig};
pub use ffi::{AAC_LIBRARY, AAC_LIBRARY_ENV};

use ffi::{AAC_PCM_LIMITER_ENABLE, AacApi, AacHandle, TT_MP4_ADTS, TT_MP4_RAW};

/// Largest packet accepted in bytes: the AAC limit of 768 bytes per channel for eight channels.
pub const MAX_PACKET_BYTES: usize = 6144;
/// Most decoded frames (ADTS raw data blocks) one packet may hold.
pub const MAX_FRAMES_PER_PACKET: usize = 16;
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
    api: AacApi,
    /// The library decoder; absent only after a restart that could not reopen it (the next packet retries).
    handle: Option<AacHandle>,
    transport: c_int,
    /// The AudioSpecificConfig bytes of a raw stream.
    asc: Option<Vec<u8>>,
    stage: OutputStage,
    adts_stream: bool,
    /// Rate of the stream as coded, when known; checked by [`configure`](AudioDecoder::configure).
    rate: Option<u32>,
    /// The `(rate, channel_config)` the first ADTS header gave.
    adts: Option<(u32, u8)>,
    /// Timestamp just after the last block, in the output time base.
    end: Option<(Timestamp, u32)>,
    damaged: DriverCallStat,
    pcm: Vec<i16>,
}

/// What the checks before the library found in a packet.
struct Checked {
    pts: Timestamp,
    /// Frames the packet holds: one per ADTS header, or one raw access unit.
    frames: usize,
    /// The packet fixed the stream parameters of an ADTS stream.
    first: bool,
}

impl AacDecoder {
    /// Loads the library and opens a decoder for `config`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::Unsupported`] naming the library when it is missing, [`MediaError::InvalidConfig`] for an
    /// invalid time base or gain, and the errors of the library for an AudioSpecificConfig it rejects.
    pub fn new(config: AacConfig) -> Result<Self, MediaError> {
        let (transport, native, rate, asc) = match &config.stream {
            AacStream::Raw(bytes) => {
                let asc = AudioSpecificConfig::parse(bytes)?;
                (
                    TT_MP4_RAW,
                    asc.layout(),
                    Some(asc.sample_rate),
                    Some(bytes.clone()),
                )
            }
            AacStream::Adts => (TT_MP4_ADTS, AudioLayout::default(), None, None),
        };
        let stage = OutputStage::new(
            config.downmix,
            config.input_time_base,
            config.output_time_base,
            native,
        )?;
        let api = AacApi::load(config.library_path.as_deref())?;
        let handle = Self::open_handle(api, transport, asc.as_deref())?;
        Ok(Self {
            api,
            handle: Some(handle),
            transport,
            asc,
            stage,
            adts_stream: config.stream == AacStream::Adts,
            rate,
            adts: None,
            end: None,
            damaged: DriverCallStat::default(),
            pcm: vec![0; PCM_SAMPLES],
        })
    }

    /// A library decoder in its initial state.
    fn open_handle(
        api: AacApi,
        transport: c_int,
        asc: Option<&[u8]>,
    ) -> Result<AacHandle, MediaError> {
        let mut handle = AacHandle::open(api, transport)?;
        // The output limiter delays the signal by its look-ahead; the decoder emits samples where the stream puts them.
        handle
            .set_param(AAC_PCM_LIMITER_ENABLE, 0)
            .map_err(|code| driver_error("aacDecoder_SetParam", code))?;
        if let Some(bytes) = asc {
            handle
                .config_raw(bytes)
                .map_err(|code| driver_error("aacDecoder_ConfigRaw", code))?;
        }
        Ok(handle)
    }

    /// Downmixes by `matrix` instead of the ITU coefficients; its input layout must be the stream's layout.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] when the layouts do not match.
    pub fn set_downmix(&mut self, matrix: Downmix) -> Result<(), MediaError> {
        self.stage.set_downmix(matrix)
    }

    /// The packets the library rejected after the decoder's own checks passed them: each was consumed, produced no
    /// audio, and restarted the stream. `count` is the number of packets.
    pub fn damaged_packets(&self) -> DriverCallStat {
        self.damaged
    }

    /// Starts the damaged-packet count from zero.
    pub fn reset_damaged_packets(&mut self) {
        self.damaged.reset();
    }

    /// Returns the decoder to its initial state, as for the start of a new stream: the old library handle is dropped, the
    /// position is forgotten, and the stream parameters an ADTS stream fixed are forgotten when `forget_parameters` is
    /// set. Then the library is reopened; when that fails the decoder holds no handle and the next packet tries again.
    fn restart(&mut self, forget_parameters: bool) -> Result<(), MediaError> {
        self.handle = None;
        self.end = None;
        if forget_parameters && self.adts.take().is_some() {
            self.rate = None;
            // An empty layout is always accepted.
            let _ = self.stage.set_native(AudioLayout::default());
        }
        self.reopen()
    }

    /// Opens the library decoder when there is none.
    fn reopen(&mut self) -> Result<(), MediaError> {
        if self.handle.is_none() {
            self.handle = Some(Self::open_handle(
                self.api,
                self.transport,
                self.asc.as_deref(),
            )?);
        }
        Ok(())
    }

    /// The checks made before the library sees `packet`; nothing of the decoder changes unless they all pass.
    fn check_packet(&mut self, packet: &EncodedPacket) -> Result<Checked, MediaError> {
        let data = packet.data.as_slice();
        if data.is_empty() || data.len() > MAX_PACKET_BYTES {
            return Err(MediaError::Corrupt(format!(
                "AAC packet must hold 1..={MAX_PACKET_BYTES} bytes, got {}",
                data.len()
            )));
        }
        let pts = self.stage.convert_pts(packet.pts)?;
        if !self.adts_stream {
            return Ok(Checked {
                pts,
                frames: 1,
                first: false,
            });
        }
        let (header, frames) = scan_adts(data)?;
        let first = self.adts.is_none();
        self.check_adts(&header)?;
        Ok(Checked { pts, frames, first })
    }

    /// The first ADTS header fixes the layout; later ones must agree.
    fn check_adts(&mut self, header: &AdtsHeader) -> Result<(), MediaError> {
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

    /// Hands `data` to the library and decodes its frames into `blocks`.
    fn decode_frames(
        &mut self,
        data: &[u8],
        checked: &Checked,
        blocks: &mut Vec<PcmBlock>,
    ) -> Result<(), MediaError> {
        let rest = self
            .handle
            .as_mut()
            .ok_or_else(no_handle)?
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
        for _ in 0..checked.frames {
            self.handle
                .as_mut()
                .ok_or_else(no_handle)?
                .decode_frame(&mut self.pcm, 0)
                .map_err(|code| corrupt_error("aacDecoder_DecodeFrame", code))?;
            let (block_rate, frames) = self.take_block(checked.pts, frames_total, blocks)?;
            rate = block_rate;
            frames_total += u64::from(frames);
        }
        let ticks = frames_to_ticks(frames_total, rate, self.stage.output_time_base())?;
        self.end = Some((
            Timestamp::new(checked.pts.ticks().saturating_add(ticks)),
            rate,
        ));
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
            .as_ref()
            .ok_or_else(no_handle)?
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

    /// Decodes one packet: one raw access unit, or one or more whole ADTS frames (at most
    /// [`MAX_FRAMES_PER_PACKET`]). A packet that is empty, over [`MAX_PACKET_BYTES`], has a missing, truncated or
    /// trailing-partial ADTS frame, more frames than the cap, parameters that differ from the stream's, or cannot be
    /// mixed to the chosen layout is refused before the library sees it: it comes back untouched with the error and
    /// nothing changes.
    ///
    /// A packet that passes those checks and that the library then rejects is consumed as damaged: no audio is
    /// emitted for it, [`damaged_packets`](Self::damaged_packets) counts it, the library restarts so the next packet
    /// decodes as the start of a new stream, and `decode` returns `Ok`. The one exception is a restart that itself
    /// fails (the library cannot be reopened): the decoder is then back at the start of a stream with no library
    /// decoder, the packet is not counted and comes back with that error, and every later packet first tries to reopen
    /// the library (refused untouched while that fails).
    fn decode(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<PcmBlock>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        if let Err(err) = self.reopen() {
            return Err((packet, err));
        }
        let checked = match self.check_packet(&packet) {
            Ok(checked) => checked,
            Err(err) => return Err((packet, err)),
        };
        let started = Instant::now();
        let mut blocks = Vec::new();
        match self.decode_frames(packet.data.as_slice(), &checked, &mut blocks) {
            Ok(()) => out.append(&mut blocks),
            Err(_) => {
                let spent = started.elapsed();
                if let Err(err) = self.restart(checked.first) {
                    return Err((packet, err));
                }
                self.damaged
                    .record_duration(spent, DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS);
            }
        }
        Ok(())
    }

    /// Drains the frame the library still holds, if any, then leaves the decoder as a new one: the next packet
    /// starts a stream (an ADTS stream fixes its parameters again).
    fn flush(&mut self, out: &mut Vec<PcmBlock>) -> Result<(), MediaError> {
        let drained = match self.end.take() {
            Some((end, _))
                if self
                    .handle
                    .as_mut()
                    .is_some_and(|h| h.decode_frame(&mut self.pcm, FLUSH).is_ok()) =>
            {
                let mut blocks = Vec::new();
                self.take_block(end, 0, &mut blocks)
                    .map(|_| out.append(&mut blocks))
            }
            _ => Ok(()),
        };
        self.restart(true)?;
        drained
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

/// A library error while decoding data: the data's fault.
fn corrupt_error(call: &'static str, code: i32) -> MediaError {
    MediaError::Corrupt(format!(
        "{call} rejected the packet (libfdk-aac error 0x{code:x})"
    ))
}

fn no_handle() -> MediaError {
    MediaError::Unsupported("the libfdk-aac decoder is not open".into())
}

/// Checks every ADTS frame of `data` before the library sees it: whole frames back to back, none truncated, none
/// left over, all with the same parameters, at most [`MAX_FRAMES_PER_PACKET`]. Returns the first header and the frame
/// count.
fn scan_adts(data: &[u8]) -> Result<(AdtsHeader, usize), MediaError> {
    let first = AdtsHeader::parse(data)?;
    let (mut at, mut frames) = (0, 0);
    while at < data.len() {
        let header = AdtsHeader::parse(&data[at..])?;
        if (header.sample_rate, header.channel_config) != (first.sample_rate, first.channel_config)
        {
            return Err(MediaError::Unsupported(
                "the ADTS frames of one packet differ in sample rate or channel configuration"
                    .into(),
            ));
        }
        frames += header.raw_blocks;
        if frames > MAX_FRAMES_PER_PACKET {
            return Err(MediaError::Corrupt(format!(
                "AAC packet holds more than {MAX_FRAMES_PER_PACKET} decoded frames"
            )));
        }
        at += header.frame_len;
    }
    Ok((first, frames))
}
