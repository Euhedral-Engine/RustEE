//! Verifies the CUDA retirement device-error contract on a real device: every retirement armed behind a faulting
//! kernel (an owned stream's slot, an owned stream's continuation, and a shared lane's slot) arrives exactly once
//! carrying the driver's non-zero device fault status rather than hanging unanswered.
//!
//! A sticky device fault poisons the CUDA context for the rest of the process, so this file holds a single test and
//! runs in its own process. Skips, passing, when no CUDA driver, device, or NVRTC compiler is present.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its recorded tickets"
)]
#![allow(
    clippy::disallowed_methods,
    reason = "the test thread is not a lattice worker: it polls for device callbacks under a hang guard"
)]

#[path = "common/inbox.rs"]
mod inbox;
#[path = "common/skip.rs"]
mod skip;

use std::ffi::{c_uint, c_void};
use std::mem::{align_of, offset_of, size_of, transmute};
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_gpu::cuda::{CudaGpu, CudaModule};
use euhedral_gpu::{
    Args, CompileOptions, Gpu, GpuError, LaneEnqueue, Launch, Module, POISONED_STATUS, Stream,
    StreamOptions,
};
use euhedral_graph::{ControlError, LaneControl, RetireSlot};
use euhedral_memory::cuda::{CuDevicePtr, CuResult, Device};

const CU_MEMHOSTALLOC_DEVICEMAP: c_uint = 0x02;

/// Generous hang guard for waiting on the GPU and driver callback thread; never used as a timing pass bound.
const HANG_GUARD: Duration = Duration::from_secs(20);

/// Waits on a host-mapped release flag so every retirement is armed deterministically before `trap;` executes.
const GATED_TRAP_SOURCE: &str = r#"
extern "C" __global__ void gated_trap(volatile unsigned* started, const volatile unsigned* release) {
    *started = 1u;
    __threadfence_system();
    while (*release == 0u) {}
    asm("trap;");
}
"#;

/// Host-mapped flags shared between the test thread and `gated_trap` on the device.
#[repr(C, align(64))]
struct GateFlags {
    started: AtomicU32,
    _pad: [u8; 60],
    release: AtomicU32,
}

/// Pinned host memory mapped into the CUDA device address space so the test arms retirements before the kernel traps.
struct MappedGate {
    device: Arc<Device>,
    host: *mut GateFlags,
    dev_started: CuDevicePtr,
    dev_release: CuDevicePtr,
}

/// Releases a [`MappedGate`] on drop (including panic unwind) so the gated kernel cannot hang teardown.
struct ReleaseGuard<'a> {
    gate: &'a MappedGate,
}

impl MappedGate {
    fn new(device: Arc<Device>) -> Self {
        let symbol = device.driver.symbol(c"cuMemHostGetDevicePointer_v2");
        assert!(
            !symbol.is_null(),
            "libcuda: no cuMemHostGetDevicePointer_v2"
        );
        // SAFETY: the CUDA driver exports cuMemHostGetDevicePointer_v2(CUdeviceptr*, void*, unsigned int) -> CUresult.
        let get_dev_ptr: unsafe extern "C" fn(*mut CuDevicePtr, *mut c_void, c_uint) -> CuResult =
            unsafe { transmute(symbol) };

        let (raw, dev_base) = {
            let _ctx = device.enter().expect("enter CUDA context");
            let mut raw: *mut c_void = ptr::null_mut();
            // SAFETY: out pointer; allocates page-aligned host memory mapped into the current context.
            device
                .check("cuMemHostAlloc", unsafe {
                    (device.driver.fns.mem_host_alloc)(
                        &mut raw,
                        size_of::<GateFlags>(),
                        CU_MEMHOSTALLOC_DEVICEMAP,
                    )
                })
                .expect("allocate mapped host gate");
            assert!(!raw.is_null(), "cuMemHostAlloc returned null");
            assert_eq!(
                raw as usize % align_of::<GateFlags>(),
                0,
                "cuMemHostAlloc alignment"
            );

            let mut dev_base: CuDevicePtr = 0;
            // SAFETY: `raw` was allocated with `CU_MEMHOSTALLOC_DEVICEMAP` in the current context; flags must be 0.
            let mapped = device.check("cuMemHostGetDevicePointer_v2", unsafe {
                get_dev_ptr(&mut dev_base, raw, 0)
            });
            if let Err(err) = mapped {
                // SAFETY: `raw` is a live `cuMemHostAlloc` pointer with no device references.
                unsafe { (device.driver.fns.mem_free_host)(raw) };
                panic!("map host gate to device: {err}");
            }
            (raw, dev_base)
        };

        let host = raw.cast::<GateFlags>();
        // SAFETY: `host` is properly aligned, non-null, and owns `size_of::<GateFlags>()` writable bytes.
        unsafe {
            host.write(GateFlags {
                started: AtomicU32::new(0),
                _pad: [0; 60],
                release: AtomicU32::new(0),
            });
        }
        let dev_release = dev_base + offset_of!(GateFlags, release) as u64;
        Self {
            device,
            host,
            dev_started: dev_base,
            dev_release,
        }
    }

    fn flags(&self) -> &GateFlags {
        // SAFETY: `self.host` was initialized in `new` and stays valid and pinned until `Drop`.
        unsafe { &*self.host }
    }

    fn is_started(&self) -> bool {
        self.flags().started.load(Ordering::Acquire) != 0
    }

    fn release(&self) {
        self.flags().release.store(1, Ordering::Release);
    }

    fn release_guard(&self) -> ReleaseGuard<'_> {
        ReleaseGuard { gate: self }
    }

    fn started_device_ptr(&self) -> CuDevicePtr {
        self.dev_started
    }

    fn release_device_ptr(&self) -> CuDevicePtr {
        self.dev_release
    }
}

impl Drop for ReleaseGuard<'_> {
    fn drop(&mut self) {
        self.gate.release();
    }
}

impl Drop for MappedGate {
    fn drop(&mut self) {
        self.release();
        if let Ok(_ctx) = self.device.enter() {
            // SAFETY: `self.host` was allocated by `cuMemHostAlloc` in this context and every stream
            // referencing it has already dropped before `MappedGate`.
            unsafe {
                (self.device.driver.fns.mem_free_host)(self.host.cast());
            }
        }
    }
}

#[test]
fn retirements_behind_a_trapping_kernel_deliver_device_error_once_without_hanging() {
    let gpu = match CudaGpu::open(0) {
        Ok(gpu) => gpu,
        Err(err) => {
            skip::skip(format_args!("no CUDA device: skipped ({err})"));
            return;
        }
    };
    let module = match CudaModule::from_source(&gpu, GATED_TRAP_SOURCE, &CompileOptions::default())
    {
        Ok(module) => module,
        Err(err) => {
            skip::skip(format_args!(
                "no way to compile the test kernel: skipped ({err})"
            ));
            return;
        }
    };
    let gated_trap = module.kernel("gated_trap").unwrap();

    // Declared before `streams` so `streams` drop before mapped host memory is freed.
    let gate = MappedGate::new(gpu.device().clone());
    let (pool, mut streams) = gpu
        .open_lanes(&["fault"], StreamOptions::default())
        .unwrap();
    // Declared before the release guard so the continuation (and the stream it owns) drops after the kernel is released.
    let retirer = inbox::Retirer::new(&pool);
    let stream = &mut streams[0];
    let lane = stream.shared();
    // Declared after `streams` so any panic unwind releases the kernel before stream teardown.
    let _release = gate.release_guard();

    // Launch the gated trapping kernel; it spins on `release == 0` until all retirements are armed.
    stream
        .submit(|q| {
            // SAFETY: `gated_trap` touches only the live mapped host words in `gate` and then executes `trap;`.
            unsafe {
                q.launch(
                    &gated_trap,
                    Launch::linear(1, 1),
                    &Args::new()
                        .device(gate.started_device_ptr())
                        .device(gate.release_device_ptr()),
                )
            }
        })
        .unwrap();

    // Arm all three retirement paths while the kernel is held before the trap:
    // 1. Owned stream slot (`Stream::arm_retirement_into`)
    // 2. Shared lane slot (`LaneControl::notify_retired`)
    // 3. Owned stream continuation (`retire_into`), which also yields a ticket to confirm
    let owned_slot = Arc::new(RetireSlot::new());
    stream.arm_retirement_into(&owned_slot).unwrap();
    let slot = Arc::new(RetireSlot::new());
    lane.notify_retired(&slot).unwrap();
    retirer.arm(streams.remove(0));

    // Confirm the kernel is live on the GPU, then release it so `asm("trap;");` faults the context.
    let wait_started = Instant::now();
    while !gate.is_started() {
        assert!(
            wait_started.elapsed() < HANG_GUARD,
            "gated_trap kernel never started on the device"
        );
        thread::sleep(Duration::from_millis(1));
    }
    gate.release();

    // Look without poisoning the device from the host: every outcome must come directly from `cuStreamAddCallback`.
    let mut settled = Vec::new();
    let wait_retired = Instant::now();
    loop {
        settled.extend(retirer.settled());
        let continuation_done = !settled.is_empty();
        let owned_done = owned_slot.status().is_some();
        let slot_done = slot.status().is_some();
        if continuation_done && owned_done && slot_done {
            break;
        }
        assert!(
            wait_retired.elapsed() < HANG_GUARD,
            "retirement behind trapping kernel hung (continuation={continuation_done}, owned slot={owned_done}, lane slot={slot_done})"
        );
        thread::sleep(Duration::from_millis(1));
    }

    assert!(
        gpu.poisoned().is_none(),
        "callbacks must deliver the driver error status directly before host-side poisoning"
    );
    assert_eq!(
        settled.len(),
        1,
        "the owned stream's continuation must run exactly once"
    );
    assert!(
        retirer.settled().is_empty(),
        "no duplicate retirement may arrive"
    );

    let (mut stream, ticket) = settled.remove(0);
    let owned_status = owned_slot.status().expect("the owned slot was filled");
    let slot_status = slot.status().expect("shared lane RetireSlot was filled");

    assert!(!ticket.ok(), "the ticket must carry an error");
    assert_ne!(
        ticket.status(),
        POISONED_STATUS,
        "the status must be the driver's fault code, not synthetic POISONED_STATUS"
    );
    assert_eq!(
        owned_status,
        ticket.status(),
        "both owned retirements behind the same fault must carry the same driver status"
    );
    assert_eq!(
        slot_status,
        ticket.status(),
        "shared lane RetireSlot must carry the same driver fault status"
    );
    let fault_code = ticket.status();

    let confirmed = stream.confirm_retired(ticket);
    let cause = gpu
        .poisoned()
        .expect("confirming the fault status must poison the device");
    assert!(
        matches!(
            &cause,
            GpuError::Fault {
                call: "device work",
                code,
                ..
            } if *code == fault_code
        ),
        "expected GpuError::Fault for code {fault_code}, got {cause:?}"
    );
    assert_eq!(confirmed, Some(GpuError::Poisoned(Box::new(cause))));
    assert!(
        matches!(
            lane.confirm_retired(slot_status),
            Some(ControlError::Failed(_))
        ),
        "shared lane confirm_retired must report the device fault"
    );
    streams.push(stream);

    eprintln!(
        "cuda_retire_fault: arch={:?} driver={} fault_code={} confirmed on ticket and RetireSlot",
        gpu.arch(),
        gpu.driver_version(),
        fault_code
    );
}
