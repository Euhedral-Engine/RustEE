//! Runtime-loaded libopus multistream decoder bindings (`libopus.so.0`, `opus.dll`).
//!
//! Nothing links against the library; only the entry points the decoder uses are bound.
#![allow(unsafe_code, reason = "the FFI boundary of the runtime-loaded libopus")]

use std::ffi::{CStr, c_char, c_int, c_uchar, c_void};
use std::path::Path;

use euhedral_memory::loader::Library;

use crate::codec_lib;
use crate::error::MediaError;

/// Dynamic library name loaded for Opus: `libopus.so.0` on Unix, `opus.dll` on Windows.
pub const OPUS_LIBRARY: &str = if cfg!(windows) {
    "opus.dll"
} else {
    "libopus.so.0"
};

/// Environment variable naming a library file to load instead of [`OPUS_LIBRARY`].
pub const OPUS_LIBRARY_ENV: &str = "EUHEDRAL_OPUS";

/// `OPUS_INVALID_PACKET` of `opus_defines.h`.
pub(crate) const OPUS_INVALID_PACKET: c_int = -4;
/// Most samples per channel in one packet: 120 ms at 48 kHz.
pub(crate) const MAX_PACKET_SAMPLES: usize = 5760;
/// The rate the decoder runs at.
pub(crate) const DECODE_RATE: i32 = 48_000;

type CreateFn =
    unsafe extern "C" fn(i32, c_int, c_int, c_int, *const c_uchar, *mut c_int) -> *mut c_void;
type DestroyFn = unsafe extern "C" fn(*mut c_void);
type DecodeFloatFn =
    unsafe extern "C" fn(*mut c_void, *const c_uchar, i32, *mut f32, c_int, c_int) -> c_int;
type NbSamplesFn = unsafe extern "C" fn(*const c_uchar, i32, i32) -> c_int;
type StrErrorFn = unsafe extern "C" fn(c_int) -> *const c_char;

/// The entry points of an opened libopus. The library stays loaded for the process, so they stay valid.
#[derive(Clone, Copy)]
pub(crate) struct OpusApi {
    create: CreateFn,
    destroy: DestroyFn,
    decode_float: DecodeFloatFn,
    nb_samples: NbSamplesFn,
    strerror: StrErrorFn,
}

impl OpusApi {
    /// Loads the library (`explicit` first and only when given, else [`OPUS_LIBRARY_ENV`], else [`OPUS_LIBRARY`]) and
    /// resolves the entry points.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::Unsupported`] naming the library when it does not load or lacks an entry point.
    pub(crate) fn load(explicit: Option<&Path>) -> Result<Self, MediaError> {
        let lib = codec_lib::open(explicit, OPUS_LIBRARY_ENV, OPUS_LIBRARY, "Opus")?;
        let missing = |reason: String| {
            MediaError::Unsupported(format!(
                "Opus decoding needs the library {OPUS_LIBRARY}, which lacks an entry point ({reason})"
            ))
        };
        let sym = |lib: &Library, name: &CStr| lib.require(name).map_err(missing);
        // SAFETY: each symbol is the documented entry point of that name, whose C signature the alias spells.
        unsafe {
            Ok(Self {
                create: std::mem::transmute::<*mut c_void, CreateFn>(sym(
                    &lib,
                    c"opus_multistream_decoder_create",
                )?),
                destroy: std::mem::transmute::<*mut c_void, DestroyFn>(sym(
                    &lib,
                    c"opus_multistream_decoder_destroy",
                )?),
                decode_float: std::mem::transmute::<*mut c_void, DecodeFloatFn>(sym(
                    &lib,
                    c"opus_multistream_decode_float",
                )?),
                nb_samples: std::mem::transmute::<*mut c_void, NbSamplesFn>(sym(
                    &lib,
                    c"opus_packet_get_nb_samples",
                )?),
                strerror: std::mem::transmute::<*mut c_void, StrErrorFn>(sym(
                    &lib,
                    c"opus_strerror",
                )?),
            })
        }
    }

    /// The library's text for an error code.
    pub(crate) fn describe(&self, code: c_int) -> String {
        // SAFETY: `opus_strerror` returns a pointer to a static NUL-terminated string.
        let text = unsafe { (self.strerror)(code) };
        if text.is_null() {
            return format!("libopus error {code}");
        }
        // SAFETY: non-null, static, NUL-terminated.
        unsafe { CStr::from_ptr(text) }
            .to_string_lossy()
            .into_owned()
    }

    /// Samples per channel in `packet` at [`DECODE_RATE`], or the library's error code.
    pub(crate) fn packet_samples(&self, packet: &[u8]) -> Result<usize, c_int> {
        let Ok(len) = i32::try_from(packet.len()) else {
            return Err(OPUS_INVALID_PACKET);
        };
        // SAFETY: `packet` is readable for `len` bytes.
        let n = unsafe { (self.nb_samples)(packet.as_ptr(), len, DECODE_RATE) };
        usize::try_from(n).map_err(|_| n)
    }
}

/// An open multistream decoder, destroyed on drop. Not `Sync`: one owner at a time.
pub(crate) struct OpusHandle {
    api: OpusApi,
    raw: *mut c_void,
}

// SAFETY: a libopus decoder has no thread affinity, and the handle is used through `&mut self`.
unsafe impl Send for OpusHandle {}

impl std::fmt::Debug for OpusHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OpusHandle").finish_non_exhaustive()
    }
}

impl OpusHandle {
    /// Creates a decoder at [`DECODE_RATE`] for `channels` outputs built from `streams` (of which `coupled` are
    /// stereo) by `mapping`, which must hold one entry per channel (else `InvalidConfig`).
    pub(crate) fn create(
        api: OpusApi,
        channels: u8,
        streams: u8,
        coupled: u8,
        mapping: &[u8],
    ) -> Result<Self, MediaError> {
        if mapping.len() != usize::from(channels) {
            return Err(MediaError::InvalidConfig(format!(
                "{channels} channels need {channels} mapping entries, got {}",
                mapping.len()
            )));
        }
        let mut error = 0;
        // SAFETY: `mapping` holds `channels` bytes that the call only reads; `error` is a valid out pointer.
        let raw = unsafe {
            (api.create)(
                DECODE_RATE,
                c_int::from(channels),
                c_int::from(streams),
                c_int::from(coupled),
                mapping.as_ptr(),
                &mut error,
            )
        };
        if raw.is_null() {
            return Err(MediaError::Driver {
                call: "opus_multistream_decoder_create",
                code: error,
                message: api.describe(error),
            });
        }
        Ok(Self { api, raw })
    }

    /// Decodes `packet` into `pcm` (interleaved, `frames` samples per channel at most), returning the samples per
    /// channel written, or the library's error code.
    pub(crate) fn decode_float(
        &mut self,
        packet: &[u8],
        pcm: &mut [f32],
        frames: usize,
    ) -> Result<usize, c_int> {
        let (Ok(len), Ok(frames)) = (i32::try_from(packet.len()), c_int::try_from(frames)) else {
            return Err(OPUS_INVALID_PACKET);
        };
        // SAFETY: `packet` is readable for `len` bytes; the caller sized `pcm` for `frames` samples of every
        // channel.
        let n = unsafe {
            (self.api.decode_float)(self.raw, packet.as_ptr(), len, pcm.as_mut_ptr(), frames, 0)
        };
        usize::try_from(n).map_err(|_| n)
    }

    /// The library's text for an error code.
    pub(crate) fn describe(&self, code: c_int) -> String {
        self.api.describe(code)
    }

    /// Samples per channel in `packet`; see [`OpusApi::packet_samples`].
    pub(crate) fn packet_samples(&self, packet: &[u8]) -> Result<usize, c_int> {
        self.api.packet_samples(packet)
    }
}

impl Drop for OpusHandle {
    fn drop(&mut self) {
        // SAFETY: `raw` came from `opus_multistream_decoder_create` and is destroyed once.
        unsafe { (self.api.destroy)(self.raw) };
    }
}
