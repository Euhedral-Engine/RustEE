//! Native media decoder ABI for Android API 28 and later.

#![allow(non_snake_case)]

use std::ffi::{c_char, c_void};

#[repr(C)]
pub(super) struct AMediaCodec {
    _private: [u8; 0],
}

#[repr(C)]
pub(super) struct AMediaFormat {
    _private: [u8; 0],
}

#[repr(C)]
pub(super) struct ANativeWindow {
    _private: [u8; 0],
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct BufferInfo {
    pub offset: i32,
    pub size: i32,
    pub presentation_time_us: i64,
    pub flags: u32,
}

pub(super) const CODEC_CONFIG: u32 = 2;
pub(super) const END_OF_STREAM: u32 = 4;

#[repr(C)]
pub(super) struct Callbacks {
    pub input: Option<unsafe extern "C" fn(*mut AMediaCodec, *mut c_void, i32)>,
    pub output: Option<unsafe extern "C" fn(*mut AMediaCodec, *mut c_void, i32, *mut BufferInfo)>,
    pub format: Option<unsafe extern "C" fn(*mut AMediaCodec, *mut c_void, *mut AMediaFormat)>,
    pub error: Option<unsafe extern "C" fn(*mut AMediaCodec, *mut c_void, i32, i32, *const c_char)>,
}

#[link(name = "mediandk")]
unsafe extern "C" {
    pub(super) fn AMediaCodec_createCodecByName(name: *const c_char) -> *mut AMediaCodec;
    pub(super) fn AMediaCodec_getName(codec: *mut AMediaCodec, name: *mut *mut c_char) -> i32;
    pub(super) fn AMediaCodec_releaseName(codec: *mut AMediaCodec, name: *mut c_char);
    pub(super) fn AMediaCodec_createDecoderByType(mime: *const c_char) -> *mut AMediaCodec;
    pub(super) fn AMediaCodec_delete(codec: *mut AMediaCodec) -> i32;
    pub(super) fn AMediaCodec_configure(
        codec: *mut AMediaCodec,
        format: *const AMediaFormat,
        window: *mut ANativeWindow,
        crypto: *mut c_void,
        flags: u32,
    ) -> i32;
    pub(super) fn AMediaCodec_start(codec: *mut AMediaCodec) -> i32;
    pub(super) fn AMediaCodec_stop(codec: *mut AMediaCodec) -> i32;
    pub(super) fn AMediaCodec_getInputBuffer(
        codec: *mut AMediaCodec,
        index: usize,
        capacity: *mut usize,
    ) -> *mut u8;
    pub(super) fn AMediaCodec_queueInputBuffer(
        codec: *mut AMediaCodec,
        index: usize,
        offset: isize,
        size: usize,
        time_us: u64,
        flags: u32,
    ) -> i32;
    pub(super) fn AMediaCodec_releaseOutputBuffer(
        codec: *mut AMediaCodec,
        index: usize,
        render: bool,
    ) -> i32;
    pub(super) fn AMediaCodec_releaseOutputBufferAtTime(
        codec: *mut AMediaCodec,
        index: usize,
        display_ns: i64,
    ) -> i32;
    pub(super) fn AMediaCodec_setAsyncNotifyCallback(
        codec: *mut AMediaCodec,
        callbacks: Callbacks,
        userdata: *mut c_void,
    ) -> i32;

    pub(super) fn AMediaFormat_new() -> *mut AMediaFormat;
    pub(super) fn AMediaFormat_delete(format: *mut AMediaFormat) -> i32;
    pub(super) fn AMediaFormat_getInt32(
        format: *mut AMediaFormat,
        key: *const c_char,
        value: *mut i32,
    ) -> bool;
    pub(super) fn AMediaFormat_setInt32(format: *mut AMediaFormat, key: *const c_char, value: i32);
    pub(super) fn AMediaFormat_setString(
        format: *mut AMediaFormat,
        key: *const c_char,
        value: *const c_char,
    );
    pub(super) fn AMediaFormat_setBuffer(
        format: *mut AMediaFormat,
        key: *const c_char,
        data: *const c_void,
        size: usize,
    );
}

#[link(name = "android")]
unsafe extern "C" {
    pub(super) fn ANativeWindow_acquire(window: *mut ANativeWindow);
    pub(super) fn ANativeWindow_release(window: *mut ANativeWindow);
}
