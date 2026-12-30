use std::ffi::{CStr, CString, c_char, c_void};
use std::fmt;
use std::ptr::{NonNull, null_mut};

use super::Format;
use super::ffi::*;
use super::owner::{
    CallbackSink, Codec, CodecEvent, CodecFactory, OutputColor, configure_with_color_fallback,
};
use crate::surface::PresentationRelease;
use crate::{ColorInfo, MediaError, VideoCodec};

/// An owned reference to an Android native window. Reference release is thread-safe.
pub struct NativeWindow(NonNull<ANativeWindow>);

// SAFETY: ANativeWindow references may be acquired and released across threads.
unsafe impl Send for NativeWindow {}
// SAFETY: the window is opaque and this wrapper exposes no shared mutable access.
unsafe impl Sync for NativeWindow {}

impl NativeWindow {
    /// Acquires an independent reference to a native window.
    ///
    /// # Safety
    ///
    /// The pointer must be a live ANativeWindow for the duration of this call. The caller remains
    /// responsible for the lifetime of any external producer or consumer bound to the window.
    pub unsafe fn acquire(window: NonNull<c_void>) -> Self {
        let window = window.cast();
        // SAFETY: the caller supplies a live ANativeWindow.
        unsafe { ANativeWindow_acquire(window.as_ptr()) };
        Self(window)
    }
}

impl fmt::Debug for NativeWindow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NativeWindow").finish_non_exhaustive()
    }
}

impl Drop for NativeWindow {
    fn drop(&mut self) {
        // SAFETY: this wrapper owns one reference.
        unsafe { ANativeWindow_release(self.0.as_ptr()) };
    }
}

pub(super) struct Factory {
    pub(super) window: NativeWindow,
    pub(super) codec_name: Option<CString>,
}

impl CodecFactory for Factory {
    type Codec = NativeCodec;

    fn open(
        &mut self,
        format: &Format,
        callback: std::sync::Arc<CallbackSink>,
    ) -> Result<NativeCodec, MediaError> {
        let mime = match format.video.codec {
            VideoCodec::H264 => c"video/avc",
            VideoCodec::Hevc => c"video/hevc",
            VideoCodec::Av1 => c"video/av01",
            codec => {
                return Err(MediaError::Unsupported(format!(
                    "Android video codec {codec:?}"
                )));
            }
        };
        let device = configure_with_color_fallback(|set_color| {
            NativeCodec::configure(
                mime,
                self.codec_name.as_deref(),
                format,
                &self.window,
                set_color,
            )
        })?;
        device.start(callback)
    }
}

struct NativeFormat(NonNull<AMediaFormat>);

impl NativeFormat {
    fn new() -> Result<Self, MediaError> {
        // SAFETY: the function has no preconditions and returns owned storage.
        NonNull::new(unsafe { AMediaFormat_new() })
            .map(Self)
            .ok_or_else(|| MediaError::Memory("Android media format allocation".into()))
    }

    fn int(&self, key: &CStr, value: i32) {
        // SAFETY: the format is live and confined to the codec owner.
        unsafe { AMediaFormat_setInt32(self.0.as_ptr(), key.as_ptr(), value) };
    }

    fn get_int(&self, key: &CStr) -> Option<i32> {
        let mut value = 0;
        // SAFETY: the format is owned and the field value may be written to value.
        let found = unsafe { AMediaFormat_getInt32(self.0.as_ptr(), key.as_ptr(), &mut value) };
        found.then_some(value)
    }

    fn get_dimension(&self, key: &CStr) -> Option<u32> {
        self.get_int(key)
            .filter(|value| *value > 0)
            .map(|value| value as u32)
    }

    fn output_color(&self) -> OutputColor {
        match self.get_int(c"color-format") {
            None | Some(0x7f00_0789) => OutputColor::Opaque,
            Some(19 | 21 | 0x7f42_0888) => OutputColor::Yuv420,
            Some(54) => OutputColor::P010,
            // Vendor formats describe private storage behind the window.
            Some(value) if value >= 0x7f00_0000 => OutputColor::Opaque,
            Some(value) => OutputColor::Unsupported(value),
        }
    }

    fn set_color(&self, color: ColorInfo) {
        let standard = match (color.primaries, color.matrix) {
            (1, 1) => Some(1),
            (5, 5 | 6) => Some(2),
            (6, 5 | 6) => Some(4),
            (9, 9 | 10) => Some(6),
            _ => None,
        };
        let transfer = match color.transfer {
            8 => Some(1),
            1 | 6 | 14 | 15 => Some(3),
            16 => Some(6),
            18 => Some(7),
            _ => None,
        };
        if let Some(standard) = standard {
            self.int(c"color-standard", standard);
        }
        if let Some(transfer) = transfer {
            self.int(c"color-transfer", transfer);
        }
        self.int(c"color-range", if color.full_range { 1 } else { 2 });
    }
}

impl Drop for NativeFormat {
    fn drop(&mut self) {
        // SAFETY: this wrapper owns the format.
        unsafe { AMediaFormat_delete(self.0.as_ptr()) };
    }
}

pub(super) struct NativeCodec {
    raw: NonNull<AMediaCodec>,
    name: String,
    callback: Option<std::sync::Arc<CallbackSink>>,
    registered: bool,
    started: bool,
}

impl NativeCodec {
    fn configure(
        mime: &CStr,
        codec_name: Option<&CStr>,
        format: &Format,
        window: &NativeWindow,
        set_color: bool,
    ) -> Result<Self, MediaError> {
        let native = NativeFormat::new()?;
        native.int(c"width", format.video.width as i32);
        native.int(c"height", format.video.height as i32);
        if set_color {
            native.set_color(format.video.color);
        }
        let headers = format.framing.headers();
        // SAFETY: format and C strings are live and setBuffer copies the supplied headers.
        unsafe {
            AMediaFormat_setString(native.0.as_ptr(), c"mime".as_ptr(), mime.as_ptr());
            if !headers.is_empty() {
                AMediaFormat_setBuffer(
                    native.0.as_ptr(),
                    c"csd-0".as_ptr(),
                    headers.as_ptr().cast(),
                    headers.len(),
                );
            }
        }

        // SAFETY: the component name and MIME are valid terminated strings.
        let raw = NonNull::new(unsafe {
            match codec_name {
                Some(name) => AMediaCodec_createCodecByName(name.as_ptr()),
                None => AMediaCodec_createDecoderByType(mime.as_ptr()),
            }
        })
        .ok_or_else(|| MediaError::BackendUnavailable(format!("Android decoder for {mime:?}")))?;
        let mut codec = Self {
            raw,
            name: String::new(),
            callback: None,
            registered: false,
            started: false,
        };
        let mut name = null_mut();
        // SAFETY: this call returns a codec-owned name to copy and release.
        status("AMediaCodec_getName", unsafe {
            AMediaCodec_getName(raw.as_ptr(), &mut name)
        })?;
        if !name.is_null() {
            // SAFETY: a successful getName returns a null-terminated string.
            codec.name = unsafe { CStr::from_ptr(name) }
                .to_string_lossy()
                .into_owned();
            // SAFETY: the NDK name still belongs to this live codec.
            unsafe { AMediaCodec_releaseName(raw.as_ptr(), name) };
        }
        // SAFETY: the codec, input format, and native window are live and no crypto is used.
        status("AMediaCodec_configure", unsafe {
            AMediaCodec_configure(
                raw.as_ptr(),
                native.0.as_ptr(),
                window.0.as_ptr(),
                null_mut(),
                0,
            )
        })?;
        Ok(codec)
    }

    fn start(mut self, callback: std::sync::Arc<CallbackSink>) -> Result<Self, MediaError> {
        let userdata = std::sync::Arc::as_ptr(&callback).cast_mut().cast();
        self.callback = Some(callback);
        // Keep userdata until codec deletion even if callback registration fails.
        self.registered = true;
        // SAFETY: the codec holds a dedicated callback context until deletion returns.
        status("AMediaCodec_setAsyncNotifyCallback", unsafe {
            AMediaCodec_setAsyncNotifyCallback(
                self.raw.as_ptr(),
                Callbacks {
                    input: Some(input_available),
                    output: Some(output_available),
                    format: Some(format_changed),
                    error: Some(codec_error),
                },
                userdata,
            )
        })?;
        // SAFETY: codec is configured and callbacks are installed.
        status("AMediaCodec_start", unsafe {
            AMediaCodec_start(self.raw.as_ptr())
        })?;
        self.started = true;
        Ok(self)
    }
}

impl Codec for NativeCodec {
    fn name(&self) -> &str {
        &self.name
    }

    fn queue(&mut self, index: u32, data: &[u8], token: i64, eos: bool) -> Result<(), MediaError> {
        let index = index as usize;
        if !data.is_empty() {
            let mut capacity = 0;
            // SAFETY: index is a live input slot delivered by this codec's current callback.
            let buffer =
                unsafe { AMediaCodec_getInputBuffer(self.raw.as_ptr(), index, &mut capacity) };
            if buffer.is_null() || data.len() > capacity {
                return Err(MediaError::Memory(format!(
                    "Android codec input capacity {capacity} for {} bytes",
                    data.len()
                )));
            }
            // SAFETY: the native input slot is exclusively held and large enough for the packet.
            unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), buffer, data.len()) };
        }
        let flags = if eos { END_OF_STREAM } else { 0 };
        // SAFETY: the input slot is owned by this codec epoch and the input is initialized.
        status("AMediaCodec_queueInputBuffer", unsafe {
            AMediaCodec_queueInputBuffer(
                self.raw.as_ptr(),
                index,
                0,
                data.len(),
                token as u64,
                flags,
            )
        })
    }

    fn release(&mut self, index: u32, action: PresentationRelease) -> Result<(), MediaError> {
        let index = index as usize;
        // SAFETY: the owner hands over each live output slot at most once.
        match action {
            PresentationRelease::Discard => status("AMediaCodec_releaseOutputBuffer", unsafe {
                AMediaCodec_releaseOutputBuffer(self.raw.as_ptr(), index, false)
            }),
            PresentationRelease::PresentAt(ns) => {
                status("AMediaCodec_releaseOutputBufferAtTime", unsafe {
                    AMediaCodec_releaseOutputBufferAtTime(self.raw.as_ptr(), index, ns)
                })
            }
        }
    }

    fn unregister(&mut self) {
        if !self.registered {
            return;
        }
        self.registered = false;
        // SAFETY: only the codec owner changes callback registration.
        unsafe {
            AMediaCodec_setAsyncNotifyCallback(
                self.raw.as_ptr(),
                Callbacks {
                    input: None,
                    output: None,
                    format: None,
                    error: None,
                },
                null_mut(),
            );
        }
    }
}

impl Drop for NativeCodec {
    fn drop(&mut self) {
        self.unregister();
        // SAFETY: the started codec belongs to this owner and callback userdata stays alive until
        // AMediaCodec_delete returns.
        unsafe {
            if self.started {
                AMediaCodec_stop(self.raw.as_ptr());
            }
            AMediaCodec_delete(self.raw.as_ptr());
        }
    }
}

fn status(call: &'static str, code: i32) -> Result<(), MediaError> {
    if code == 0 {
        return Ok(());
    }
    Err(MediaError::Driver {
        call,
        code,
        message: "Android media codec".into(),
    })
}

unsafe extern "C" fn input_available(_codec: *mut AMediaCodec, user: *mut c_void, index: i32) {
    // SAFETY: this registration holds the callback context until codec deletion.
    let callback = unsafe { &*user.cast::<CallbackSink>() };
    match u32::try_from(index) {
        Ok(index) => callback.push(CodecEvent::Input(index)),
        Err(_) => callback.push(CodecEvent::Error {
            status: -10000,
            action: 0,
        }),
    }
}

unsafe extern "C" fn output_available(
    _codec: *mut AMediaCodec,
    user: *mut c_void,
    index: i32,
    info: *mut BufferInfo,
) {
    // SAFETY: the NDK supplies live output information for the duration of this callback.
    let callback = unsafe { &*user.cast::<CallbackSink>() };
    let (Ok(index), Some(info)) = (u32::try_from(index), unsafe { info.as_ref() }) else {
        callback.push(CodecEvent::Error {
            status: -10000,
            action: 0,
        });
        return;
    };
    let eos = info.flags & END_OF_STREAM != 0;
    callback.push(CodecEvent::Output {
        index,
        token: info.presentation_time_us,
        picture: info.flags & CODEC_CONFIG == 0 && (!eos || info.size > 0),
        eos,
    });
}

unsafe extern "C" fn format_changed(
    _codec: *mut AMediaCodec,
    user: *mut c_void,
    format: *mut AMediaFormat,
) {
    let Some(format) = NonNull::new(format).map(NativeFormat) else {
        return;
    };
    // SAFETY: the context remains live until codec deletion and this callback owns the format.
    let callback = unsafe { &*user.cast::<CallbackSink>() };
    if let (Some(width), Some(height)) = (
        format.get_dimension(c"width"),
        format.get_dimension(c"height"),
    ) {
        callback.push(CodecEvent::Format {
            width,
            height,
            color: format.output_color(),
        });
    }
}

unsafe extern "C" fn codec_error(
    _codec: *mut AMediaCodec,
    user: *mut c_void,
    status: i32,
    action: i32,
    _detail: *const c_char,
) {
    // SAFETY: the registration keeps the context until codec deletion.
    let callback = unsafe { &*user.cast::<CallbackSink>() };
    callback.push(CodecEvent::Error { status, action });
}
