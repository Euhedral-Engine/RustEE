//! CUDA fixtures of the lane tests: the device and its test kernels, device and pinned words, and the fault
//! scenario that two test binaries run (a fault is sticky for the process, so each binary runs it once).

#![allow(dead_code, reason = "each test binary uses part of the fixtures")]
#![allow(
    clippy::disallowed_methods,
    reason = "the test thread is not a lattice worker: it pumps the pool and sleeps between rounds"
)]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use super::{HostWord, Item, Plan, Retirement, health_check, lock, pump, work_pool};
use euhedral_gpu::cuda::{CudaGpu, CudaModule, CudaStream};
use euhedral_gpu::{
    Args, CompileOptions, Gpu, GpuError, LaneEnqueue, Module, Stream, StreamOptions,
    open_shared_lanes,
};
use euhedral_graph::ControlError;
use euhedral_memory::cuda::{DeviceMemory, PinnedHost};
use euhedral_memory::{Backend, Block, LocationId};

const OPS: &str = include_str!("../kernels/ops.cu");
const OPS_PTX: &[u8] = include_bytes!("../kernels/ops.ptx");

pub fn gpu() -> Option<Arc<CudaGpu>> {
    match CudaGpu::open(0) {
        Ok(gpu) => Some(gpu),
        Err(e) => {
            super::skip::skip(format_args!("no CUDA device: skipped ({e})"));
            None
        }
    }
}

/// The test kernels (`spin`, `axpb`, `add_u32`, `poke`), from the prebuilt image or compiled.
pub fn module(gpu: &Arc<CudaGpu>) -> Option<CudaModule> {
    let module = if gpu.driver_version() >= 13010 {
        CudaModule::from_image(gpu, OPS_PTX)
    } else {
        CudaModule::from_source(gpu, OPS, &CompileOptions::default())
    };
    match module {
        Ok(module) => Some(module),
        Err(e) => {
            super::skip::skip(format_args!(
                "no way to load the test kernels: skipped ({e})"
            ));
            None
        }
    }
}

pub fn wait_until(limit: Duration, mut condition: impl FnMut() -> bool) -> bool {
    let start = Instant::now();
    while !condition() {
        if start.elapsed() > limit {
            return false;
        }
        std::thread::sleep(Duration::from_micros(100));
    }
    true
}

/// Zeroes `bytes` at `addr` on a stream of its own and waits for it from the test thread.
pub fn zero(gpu: &Arc<CudaGpu>, addr: u64, bytes: usize) {
    let (pool, mut s) = gpu.open_lanes(&["zero"], StreamOptions::default()).unwrap();
    s[0].submit(|q| {
        // SAFETY: a live device allocation that nothing else uses yet.
        unsafe { q.memset(addr, 0, bytes) }
    })
    .unwrap();
    let marker = Stream::mark(&mut s[0]).unwrap();
    assert!(wait_until(Duration::from_secs(5), || pool.reached(marker)));
}

/// A zeroed device allocation of 256 bytes.
pub fn device_word(gpu: &Arc<CudaGpu>) -> (DeviceMemory, Block) {
    let mem = DeviceMemory {
        device: gpu.device().clone(),
        location: LocationId(0),
    };
    let block = mem.alloc(256).unwrap();
    zero(gpu, block.addr, 256);
    (mem, block)
}

/// A pinned host word, for a copy out of the device. Freed on drop: drop it after the lanes that copy into it.
pub struct Pinned {
    backend: PinnedHost,
    block: Block,
}

impl Pinned {
    pub fn new(gpu: &Arc<CudaGpu>) -> Self {
        let backend = PinnedHost::new(gpu.device().clone(), LocationId(1), 0);
        let block = backend.alloc(4096).unwrap();
        // SAFETY: a pinned block of 4096 bytes, owned by this value.
        unsafe { std::ptr::write_bytes(block.addr as *mut u8, 0, 4096) };
        Self { backend, block }
    }

    pub fn word(&self) -> HostWord {
        // SAFETY: the block is page aligned, 4096 bytes, and lives until this value drops, which the tests do after
        // the lanes that use the word.
        unsafe { HostWord::from_raw(self.block.addr as *mut u32) }
    }
}

impl Drop for Pinned {
    fn drop(&mut self) {
        // SAFETY: the block came from this backend; the lanes that copied into it are gone.
        unsafe { self.backend.free(self.block) };
    }
}

/// Lane a faults on the device; lane b's item waits for lane a's marker and asks for a retirement. With
/// `retire_steps` the faulting item asks for one as well. The health check is the user's: it runs with every request
/// of the pool, asks each lane's queue whether its work completed and declares the device dead once it is poisoned,
/// which ends a retirement whose callback never comes.
///
/// Run it once per process: the fault is sticky.
pub fn fault_run(retire_steps: bool) {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("a", StreamOptions::default()),
            ("b", StreamOptions::default()),
        ],
    )
    .unwrap();
    let check = health_check(&gpu, &lanes.queues);
    // The check starts once lane a's own retirement has arrived (nothing orders its callback before a declaration
    // otherwise); with no retirement asked of lane a there is nothing to wait for.
    let armed = Arc::new(AtomicBool::new(!retire_steps));
    let switch = armed.clone();
    let work = work_pool::<<CudaStream as Stream>::Lane>(2, move || {
        if switch.load(Ordering::Acquire) {
            check();
        }
    });
    let (spin, poke) = (
        module.kernel("spin").unwrap(),
        module.kernel("poke").unwrap(),
    );
    // Step 0 (lane a) spins, then writes through an unmapped address: the deliberate fault. Step 1 (lane b) copies the
    // word out behind step 0's marker and asks for a retirement.
    let mut plan = Plan::new(
        &lanes.pool,
        &work,
        1,
        |step| step as usize,
        move |_| {
            vec![
                (spin.clone(), Args::new().arg(125_000_000u64)),
                (poke.clone(), Args::new().device(0x10)),
            ]
        },
        block.addr,
        pinned.word(),
    );
    plan.retire_steps = retire_steps;
    let plan = Arc::new(plan);
    let offered = work.offer(0, work.take_frame(Item::first(&plan)));
    assert!(offered.is_ok(), "the pool refused the item");
    let expected = if retire_steps { 2 } else { 1 };
    assert!(
        wait_until(Duration::from_secs(30), || {
            pump(&work);
            let retired = lock(&plan.probe.retired);
            if retired.iter().any(|(_, step, _)| *step == 0) {
                armed.store(true, Ordering::Release);
            }
            retired.len() >= expected
        }),
        "a retirement was stranded: {:?}",
        lock(&plan.probe.retired)
    );
    let retired = lock(&plan.probe.retired).clone();
    let step = |n: u32| retired.iter().find(|(_, step, _)| *step == n).map(|r| &r.2);
    // The recorded fault is the device's: `Poisoned` of it is what a retirement that the driver answered reports.
    let cause = gpu.poisoned().expect("the failure poisoned the device");
    assert!(
        matches!(
            &cause,
            GpuError::Fault {
                call: "device work",
                code: 700,
                ..
            }
        ),
        "{cause:?}"
    );
    let expected = ControlError::Failed(GpuError::Poisoned(Box::new(cause)).to_string());
    // Step 1 ended because of the fault: the driver's answer carried it, or the health check declared the device dead
    // before the answer came, whichever came first (a real race in the product, so either is right).
    assert!(
        matches!(step(1), Some(Retirement::Unanswered))
            || step(1) == Some(&Retirement::Failed(expected.clone())),
        "{retired:?}"
    );
    if retire_steps {
        assert_eq!(step(0), Some(&Retirement::Failed(expected)), "{retired:?}");
    } else {
        assert!(step(0).is_none(), "{retired:?}");
    }
    assert!(
        lock(&plan.probe.failed).is_empty(),
        "no submission was refused before the fault: {:?}",
        lock(&plan.probe.failed)
    );

    // Later work fails fast: an item's submission on the poisoned device ends it with `failed`.
    let mut late = Item::first(&plan);
    late.tag = 9;
    let offered = work.offer(0, work.take_frame(late));
    assert!(offered.is_ok(), "the pool refused the item");
    assert!(wait_until(Duration::from_secs(10), || {
        pump(&work);
        !lock(&plan.probe.failed).is_empty()
    }));
    let failed = lock(&plan.probe.failed).clone();
    assert_eq!(failed.len(), 1, "{failed:?}");
    assert_eq!((failed[0].0, failed[0].1), (9, 0));
    assert!(
        matches!(failed[0].2, GpuError::Poisoned(_)),
        "{:?}",
        failed[0].2
    );
    // The device is lost: nothing frees its memory or waits for it again in this process.
    std::mem::forget(pinned);
    std::mem::forget(lanes);
    std::mem::forget(work);
}
