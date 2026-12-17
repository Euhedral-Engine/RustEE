//! Runtime-loaded libfdk-aac decoder bindings (`libfdk-aac.so.2`, `fdk-aac.dll`).
//!
//! Only the entry points and the leading fields of `CStreamInfo` that the decoder uses are bound; nothing links
//! against the library.
#![allow(
    unsafe_code,
    reason = "the FFI boundary of the runtime-loaded libfdk-aac"
)]

use std::ffi::{CStr, c_int, c_uint, c_void};
use std::path::Path;

use euhedral_memory::loader::Library;

use crate::codec_lib;
use crate::error::MediaError;

/// Dynamic library name loaded for AAC: `libfdk-aac.so.2` on Unix, `fdk-aac.dll` on Windows.
pub const AAC_LIBRARY: &str = if cfg!(windows) {
    "fdk-aac.dll"
} else {
    "libfdk-aac.so.2"
};

/// Environment variable naming a library file to load instead of [`AAC_LIBRARY`].
pub const AAC_LIBRARY_ENV: &str = "EUHEDRAL_FDK_AAC";

/// `TRANSPORT_TYPE` values of `FDK_audio.h`.
pub(crate) const TT_MP4_RAW: c_int = 0;
pub(crate) const TT_MP4_ADTS: c_int = 2;

/// `AAC_DECODER_ERROR` values of `aacdecoder_lib.h`.
pub(crate) const AAC_DEC_OK: c_int = 0;
pub(crate) const AAC_DEC_NOT_ENOUGH_BITS: c_int = 0x1002;

/// `AACDEC_PARAM` ids of `aacdecoder_lib.h` (checked against the library by the live tests: the limiter id by the output delay, the buffer id by a rejected packet).
pub(crate) const AAC_PCM_LIMITER_ENABLE: c_int = 0x0004;
pub(crate) const AAC_TPDEC_CLEAR_BUFFER: c_int = 0x0603;

/// The first fields of `CStreamInfo`, which the library owns and the decoder only reads.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct StreamInfoHead {
    pub(crate) sample_rate: c_int,
    pub(crate) frame_size: c_int,
    pub(crate) num_channels: c_int,
}

type OpenFn = unsafe extern "C" fn(c_int, c_uint) -> *mut c_void;
type CloseFn = unsafe extern "C" fn(*mut c_void);
type ConfigRawFn = unsafe extern "C" fn(*mut c_void, *mut *mut u8, *const c_uint) -> c_int;
type FillFn = unsafe extern "C" fn(*mut c_void, *mut *mut u8, *const c_uint, *mut c_uint) -> c_int;
type DecodeFrameFn = unsafe extern "C" fn(*mut c_void, *mut i16, c_int, c_uint) -> c_int;
type SetParamFn = unsafe extern "C" fn(*mut c_void, c_int, c_int) -> c_int;
type StreamInfoFn = unsafe extern "C" fn(*mut c_void) -> *const StreamInfoHead;

/// The entry points of an opened libfdk-aac. The library stays loaded for the process, so they stay valid.
#[derive(Clone, Copy)]
pub(crate) struct AacApi {
    open: OpenFn,
    close: CloseFn,
    config_raw: ConfigRawFn,
    fill: FillFn,
    decode_frame: DecodeFrameFn,
    stream_info: StreamInfoFn,
    set_param: SetParamFn,
}

impl AacApi {
    /// Loads the library (`explicit` first and only when given, else [`AAC_LIBRARY_ENV`], else [`AAC_LIBRARY`]) and
    /// resolves the entry points.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::Unsupported`] naming the library when it does not load or lacks an entry point.
    pub(crate) fn load(explicit: Option<&Path>) -> Result<Self, MediaError> {
        let lib = codec_lib::open(explicit, AAC_LIBRARY_ENV, AAC_LIBRARY, "AAC")?;
        let missing = |reason: String| {
            MediaError::Unsupported(format!(
                "AAC decoding needs the library {AAC_LIBRARY}, which lacks an entry point ({reason})"
            ))
        };
        let sym = |lib: &Library, name: &CStr| lib.require(name).map_err(missing);
        // SAFETY: each symbol is the documented entry point of that name, whose C signature the alias spells.
        unsafe {
            Ok(Self {
                open: std::mem::transmute::<*mut c_void, OpenFn>(sym(&lib, c"aacDecoder_Open")?),
                close: std::mem::transmute::<*mut c_void, CloseFn>(sym(&lib, c"aacDecoder_Close")?),
                config_raw: std::mem::transmute::<*mut c_void, ConfigRawFn>(sym(
                    &lib,
                    c"aacDecoder_ConfigRaw",
                )?),
                fill: std::mem::transmute::<*mut c_void, FillFn>(sym(&lib, c"aacDecoder_Fill")?),
                decode_frame: std::mem::transmute::<*mut c_void, DecodeFrameFn>(sym(
                    &lib,
                    c"aacDecoder_DecodeFrame",
                )?),
                stream_info: std::mem::transmute::<*mut c_void, StreamInfoFn>(sym(
                    &lib,
                    c"aacDecoder_GetStreamInfo",
                )?),
                set_param: std::mem::transmute::<*mut c_void, SetParamFn>(sym(
                    &lib,
                    c"aacDecoder_SetParam",
                )?),
            })
        }
    }
}

/// An open decoder instance, closed on drop. Not `Sync`: one owner at a time.
pub(crate) struct AacHandle {
    api: AacApi,
    raw: *mut c_void,
}

// SAFETY: the library keeps no thread affinity for a decoder instance, and the handle is used through `&mut self`.
unsafe impl Send for AacHandle {}

impl std::fmt::Debug for AacHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AacHandle").finish_non_exhaustive()
    }
}

impl AacHandle {
    /// Opens a decoder for `transport` ([`TT_MP4_RAW`] or [`TT_MP4_ADTS`]).
    pub(crate) fn open(api: AacApi, transport: c_int) -> Result<Self, MediaError> {
        // SAFETY: plain arguments; a null result is handled.
        let raw = unsafe { (api.open)(transport, 1) };
        if raw.is_null() {
            return Err(MediaError::Driver {
                call: "aacDecoder_Open",
                code: 0,
                message: "the library returned no decoder".into(),
            });
        }
        Ok(Self { api, raw })
    }

    /// Sets a decoder parameter; the error is the library's code.
    pub(crate) fn set_param(&mut self, param: c_int, value: c_int) -> Result<(), c_int> {
        // SAFETY: plain integers for a decoder this handle owns.
        let code = unsafe { (self.api.set_param)(self.raw, param, value) };
        if code == AAC_DEC_OK {
            Ok(())
        } else {
            Err(code)
        }
    }

    /// Hands the decoder an AudioSpecificConfig; the error is the library's code.
    pub(crate) fn config_raw(&mut self, config: &[u8]) -> Result<(), c_int> {
        let mut ptr = config.as_ptr().cast_mut();
        let len = config.len() as c_uint;
        // SAFETY: one buffer of `len` bytes that the call only reads.
        let code = unsafe { (self.api.config_raw)(self.raw, &mut ptr, &len) };
        if code == AAC_DEC_OK {
            Ok(())
        } else {
            Err(code)
        }
    }

    /// Hands the decoder `data`; returns the bytes it did not take (zero when it took everything).
    pub(crate) fn fill(&mut self, data: &[u8]) -> Result<usize, c_int> {
        let mut ptr = data.as_ptr().cast_mut();
        let len = data.len() as c_uint;
        let mut valid = len;
        // SAFETY: one buffer of `len` bytes that the library copies; `valid` is in and out.
        let code = unsafe { (self.api.fill)(self.raw, &mut ptr, &len, &mut valid) };
        if code == AAC_DEC_OK {
            Ok(valid as usize)
        } else {
            Err(code)
        }
    }

    /// Decodes one frame of the data given to [`fill`](Self::fill) into `pcm` (interleaved 16-bit); the error is the
    /// library's code, [`AAC_DEC_NOT_ENOUGH_BITS`] when it needs more data.
    pub(crate) fn decode_frame(&mut self, pcm: &mut [i16], flags: c_uint) -> Result<(), c_int> {
        // SAFETY: `pcm` is writable for `pcm.len()` samples, which the call is told.
        let code = unsafe {
            (self.api.decode_frame)(self.raw, pcm.as_mut_ptr(), pcm.len() as c_int, flags)
        };
        if code == AAC_DEC_OK {
            Ok(())
        } else {
            Err(code)
        }
    }

    /// The stream parameters of the last decoded frame.
    pub(crate) fn stream_info(&self) -> Option<StreamInfoHead> {
        // SAFETY: the library returns a pointer to its own `CStreamInfo` (or null) that stays valid while the
        // decoder is open; the leading fields are read by value.
        let ptr = unsafe { (self.api.stream_info)(self.raw) };
        // SAFETY: non-null pointers point at a `CStreamInfo`, whose first three fields `StreamInfoHead` mirrors.
        (!ptr.is_null()).then(|| unsafe { *ptr })
    }
}

impl Drop for AacHandle {
    fn drop(&mut self) {
        // SAFETY: `raw` came from `aacDecoder_Open` and is closed once.
        unsafe { (self.api.close)(self.raw) };
    }
}

#[cfg(test)]
#[path = "../../tests/unit/aac/ffi.rs"]
mod tests;
