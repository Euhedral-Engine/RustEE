use std::mem::{align_of, offset_of, size_of};

use super::{
    CUDA_ERROR_INVALID_VALUE, CUDA_ERROR_OUT_OF_MEMORY, EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD,
    EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32, EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_OPAQUE,
    EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_FD,
    EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_WIN32, ExternalSemaphore,
    ExternalSemaphoreHandleDesc, ExternalSemaphoreSignalInnerParams, ExternalSemaphoreSignalParams,
    ExternalSemaphoreWaitInnerParams, ExternalSemaphoreWaitParams, PitchedAllocation,
};

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<PitchedAllocation>();
    assert_send_sync::<ExternalSemaphore>();
};

#[test]
fn external_semaphore_constants_match_cuda_header() {
    assert_eq!(CUDA_ERROR_INVALID_VALUE, 1);
    assert_eq!(CUDA_ERROR_OUT_OF_MEMORY, 2);
    assert_eq!(EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD, 1);
    assert_eq!(EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32, 2);
    assert_eq!(EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_FD, 9);
    assert_eq!(EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_WIN32, 10);
    #[cfg(unix)]
    assert_eq!(
        EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_OPAQUE,
        EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_FD
    );
    #[cfg(windows)]
    assert_eq!(
        EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_OPAQUE,
        EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_WIN32
    );
}

#[cfg(target_pointer_width = "64")]
#[test]
fn external_semaphore_abi_layouts_match_cuda_header_64bit() {
    assert_eq!(size_of::<ExternalSemaphoreHandleDesc>(), 96);
    assert_eq!(align_of::<ExternalSemaphoreHandleDesc>(), 8);
    assert_eq!(offset_of!(ExternalSemaphoreHandleDesc, kind), 0);
    assert_eq!(offset_of!(ExternalSemaphoreHandleDesc, handle), 8);
    assert_eq!(offset_of!(ExternalSemaphoreHandleDesc, flags), 24);
    assert_eq!(offset_of!(ExternalSemaphoreHandleDesc, reserved), 28);

    assert_eq!(size_of::<ExternalSemaphoreSignalInnerParams>(), 72);
    assert_eq!(align_of::<ExternalSemaphoreSignalInnerParams>(), 8);
    assert_eq!(size_of::<ExternalSemaphoreSignalParams>(), 144);
    assert_eq!(align_of::<ExternalSemaphoreSignalParams>(), 8);
    assert_eq!(offset_of!(ExternalSemaphoreSignalParams, params), 0);
    assert_eq!(
        offset_of!(ExternalSemaphoreSignalParams, params.fence.value),
        0
    );
    assert_eq!(
        offset_of!(ExternalSemaphoreSignalParams, params.nv_sci_sync),
        8
    );
    assert_eq!(
        offset_of!(ExternalSemaphoreSignalParams, params.keyed_mutex.key),
        16
    );
    assert_eq!(
        offset_of!(ExternalSemaphoreSignalParams, params.reserved),
        24
    );
    assert_eq!(offset_of!(ExternalSemaphoreSignalParams, flags), 72);
    assert_eq!(offset_of!(ExternalSemaphoreSignalParams, reserved), 76);

    assert_eq!(size_of::<ExternalSemaphoreWaitInnerParams>(), 72);
    assert_eq!(align_of::<ExternalSemaphoreWaitInnerParams>(), 8);
    assert_eq!(size_of::<ExternalSemaphoreWaitParams>(), 144);
    assert_eq!(align_of::<ExternalSemaphoreWaitParams>(), 8);
    assert_eq!(offset_of!(ExternalSemaphoreWaitParams, params), 0);
    assert_eq!(
        offset_of!(ExternalSemaphoreWaitParams, params.fence.value),
        0
    );
    assert_eq!(
        offset_of!(ExternalSemaphoreWaitParams, params.nv_sci_sync),
        8
    );
    assert_eq!(
        offset_of!(ExternalSemaphoreWaitParams, params.keyed_mutex.key),
        16
    );
    assert_eq!(
        offset_of!(ExternalSemaphoreWaitParams, params.keyed_mutex.timeout_ms),
        24
    );
    assert_eq!(offset_of!(ExternalSemaphoreWaitParams, params.reserved), 32);
    assert_eq!(offset_of!(ExternalSemaphoreWaitParams, flags), 72);
    assert_eq!(offset_of!(ExternalSemaphoreWaitParams, reserved), 76);
}

#[test]
fn timeline_param_constructors_populate_fence_value_and_zero_rest() {
    let sig = ExternalSemaphoreSignalParams::timeline(42);
    assert_eq!(sig.params.fence.value, 42);
    assert_eq!(sig.params.keyed_mutex.key, 0);
    assert_eq!(sig.params.reserved, [0; 12]);
    assert_eq!(sig.flags, 0);
    assert_eq!(sig.reserved, [0; 16]);

    let wait = ExternalSemaphoreWaitParams::timeline(99);
    assert_eq!(wait.params.fence.value, 99);
    assert_eq!(wait.params.keyed_mutex.key, 0);
    assert_eq!(wait.params.keyed_mutex.timeout_ms, 0);
    assert_eq!(wait.params.reserved, [0; 10]);
    assert_eq!(wait.flags, 0);
    assert_eq!(wait.reserved, [0; 16]);
}
