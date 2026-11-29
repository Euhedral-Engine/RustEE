//! A repeated launch, a graph update and a replay allocate nothing once warm, and a timed span reads its duration without waiting.
//! This binary counts every allocation of the process, so it holds the one test that counts and runs alone; it skips, passing,
//! when no driver or device is present.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_methods,
    reason = "the test thread is not a lattice worker: it polls and sleeps"
)]

#[path = "common/skip.rs"]
mod skip;

use std::alloc::{GlobalAlloc, Layout, System};
use std::ffi::{c_uint, c_void};
use std::mem::{offset_of, transmute};
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use euhedral_gpu::cuda::{CudaGpu, CudaModule};
use euhedral_gpu::{
    Args, Enqueue, Gpu, GpuError, Graph, LaneEnqueue, Launch, Module, Sequence, Stream,
    StreamOptions,
};
use euhedral_memory::cuda::{CuDevicePtr, CuResult, Device};

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; the counter is an atomic.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const OPS: &str = include_str!("kernels/ops.cu");
const OPS_PTX: &[u8] = include_bytes!("kernels/ops.ptx");

fn module(gpu: &std::sync::Arc<CudaGpu>) -> Option<CudaModule> {
    if gpu.driver_version() >= 13010 {
        Some(
            CudaModule::from_image(gpu, OPS_PTX)
                .expect("the prebuilt test kernels load on a 13.1 driver"),
        )
    } else {
        match CudaModule::from_source(gpu, OPS, &Default::default()) {
            Ok(module) => Some(module),
            Err(e) => {
                skip::skip(format_args!("no way to compile the test kernels ({e})"));
                None
            }
        }
    }
}

fn allocations() -> usize {
    ALLOCATIONS.load(Ordering::Relaxed)
}

const CU_MEMHOSTALLOC_DEVICEMAP: c_uint = 0x02;

/// Host-mapped flags shared between the test thread and `wait_flag` on the device.
/// Separate cache lines avoid false sharing between the device write to `started` and the host write to `release`.
#[repr(C, align(64))]
struct GateFlags {
    started: AtomicU32,
    _pad: [u8; 60],
    release: AtomicU32,
}

/// Pinned host memory mapped into the CUDA device address space for gating a test kernel.
/// Must outlive every stream that launches a kernel referencing its device pointers.
struct MappedGate {
    device: Arc<Device>,
    host: *mut GateFlags,
    dev_started: CuDevicePtr,
    dev_release: CuDevicePtr,
}

/// Releases a [`MappedGate`] on drop (including panic unwind) so a gated kernel cannot hang stream teardown.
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
            // referencing it has already dropped and synchronized.
            unsafe {
                (self.device.driver.fns.mem_free_host)(self.host.cast());
            }
        }
    }
}

#[test]
fn warm_launches_updates_and_replays_allocate_nothing_and_a_span_reads_without_waiting() {
    let Ok(gpu) = CudaGpu::open(0) else {
        skip::skip(format_args!("no CUDA device: skipped"));
        return;
    };
    let Some(module) = module(&gpu) else {
        skip::skip(format_args!("no kernel module: skipped"));
        return;
    };
    // Declared before `stream` so `stream` drops (and synchronizes) before `gate` frees mapped host memory.
    let gate = MappedGate::new(gpu.device().clone());
    let (pool, mut streams) = gpu
        .open_lanes(
            &["a"],
            StreamOptions {
                spans: 4,
                ..StreamOptions::default()
            },
        )
        .unwrap();
    let mut stream = streams.remove(0);
    let add = module.kernel("add_u32").unwrap();
    let wait_flag = module.kernel("wait_flag").unwrap();
    let launch = Launch::linear(256, 128);
    let mem = euhedral_memory::cuda::DeviceMemory {
        device: gpu.device().clone(),
        location: euhedral_memory::LocationId(0),
    };
    let buf = euhedral_memory::Backend::alloc(&mem, 4096).unwrap();

    // A reused `Args`: rewritten in place for each launch.
    let mut args = Args::new();
    let mut direct =
        |stream: &mut euhedral_gpu::cuda::CudaStream, round: u32| -> Result<(), GpuError> {
            args.clear();
            args.push_device(buf.addr)
                .push_device(buf.addr)
                .push(round)
                .push(256u32);
            // SAFETY: matching arguments over a live block of 4 KiB, waited for below.
            stream.submit(|q| unsafe { q.launch(&add, launch, &args) })
        };
    for round in 0..8 {
        direct(&mut stream, round).unwrap();
    }
    let before = allocations();
    for round in 0..200 {
        direct(&mut stream, round).unwrap();
    }
    let direct_allocs = allocations() - before;

    // A recorded graph of three launches, updated and replayed with the same reused arguments.
    let mut a = [Args::new(), Args::new(), Args::new()];
    let fill = |a: &mut [Args; 3], round: u32| {
        for (i, args) in a.iter_mut().enumerate() {
            args.clear();
            args.push_device(buf.addr)
                .push_device(buf.addr)
                .push(round + i as u32)
                .push(256u32);
        }
    };
    fill(&mut a, 0);
    let body =
        |q: &mut euhedral_gpu::cuda::CudaSequence<'_>, a: &[Args; 3]| -> Result<(), GpuError> {
            q.submit(0, |e| {
                for args in a {
                    // SAFETY: as above.
                    unsafe { e.launch(&add, launch, args)? };
                }
                Ok(())
            })
        };
    let mut graph = gpu.record(&mut [&mut stream], |q| body(q, &a)).unwrap();
    for round in 1..8 {
        fill(&mut a, round);
        gpu.update(&mut graph, |q| body(q, &a)).unwrap();
        graph.replay(&mut stream).unwrap();
    }
    let before = allocations();
    for round in 8..208 {
        fill(&mut a, round);
        gpu.update(&mut graph, |q| body(q, &a)).unwrap();
        graph.replay(&mut stream).unwrap();
    }
    let graph_allocs = allocations() - before;

    // The same through a lane's graph cache: a warm hit (update and replay) allocates nothing either.
    struct Triple<'a> {
        add: &'a euhedral_gpu::cuda::CudaKernel,
        args: [Args; 3],
    }
    impl euhedral_gpu::GraphBody<CudaGpu> for Triple<'_> {
        fn enqueue<E: Enqueue<Kernel = euhedral_gpu::cuda::CudaKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            for args in &self.args {
                // SAFETY: matching arguments over a live block of 4 KiB, waited for below.
                unsafe { enq.launch(self.add, Launch::linear(256, 128), args)? };
            }
            Ok(())
        }
    }
    let mut cache = euhedral_gpu::GraphCache::<CudaGpu, u32>::new();
    let mut triple = Triple {
        add: &add,
        args: a.clone(),
    };
    assert_eq!(
        cache.warm(&gpu, &mut stream, 7, &mut triple).unwrap(),
        euhedral_gpu::Ran::Recorded
    );
    for round in 0..8 {
        for (i, args) in triple.args.iter_mut().enumerate() {
            args.set(2, round + i as u32).unwrap();
        }
        assert_eq!(
            cache.run(&gpu, &mut stream, 7, &mut triple).unwrap(),
            euhedral_gpu::Ran::Replayed
        );
    }
    let before = allocations();
    for round in 8..208 {
        for (i, args) in triple.args.iter_mut().enumerate() {
            args.set(2, round + i as u32).unwrap();
        }
        cache.run(&gpu, &mut stream, 7, &mut triple).unwrap();
    }
    let cache_allocs = allocations() - before;

    let marker = stream.mark().unwrap();
    let start = Instant::now();
    while !pool.reached(marker) {
        assert!(start.elapsed() < Duration::from_secs(20), "the work ends");
        std::thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(
        direct_allocs, 0,
        "200 direct launches of a reused Args allocated"
    );
    assert_eq!(graph_allocs, 0, "200 updates and replays allocated");
    assert_eq!(
        cache_allocs, 0,
        "200 warm hits of the graph cache allocated"
    );

    // A span around a host-gated kernel: not ready while held, then its duration once released.
    // Declared after `stream` so unwinding releases the kernel before `stream` drops and waits.
    let _release = gate.release_guard();
    let span = stream.span_begin().unwrap();
    // SAFETY: `wait_flag` takes two mapped-host u32 device pointers that stay live until after `stream` drops.
    stream
        .submit(|q| unsafe {
            q.launch(
                &wait_flag,
                Launch::linear(1, 1),
                &Args::new()
                    .device(gate.started_device_ptr())
                    .device(gate.release_device_ptr()),
            )
        })
        .unwrap();
    stream.span_end(span).unwrap();
    let wait_started = Instant::now();
    while !gate.is_started() {
        assert!(
            wait_started.elapsed() < Duration::from_secs(30),
            "the gated kernel starts"
        );
        std::thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(
        stream.span_poll(span).unwrap(),
        None,
        "the end is not reached while the gate is held: nothing is waited for"
    );
    gate.release();
    let released_at = Instant::now();
    let duration = loop {
        if let Some(d) = stream.span_poll(span).unwrap() {
            break d;
        }
        assert!(
            released_at.elapsed() < Duration::from_secs(30),
            "the span ends"
        );
        std::thread::sleep(Duration::from_millis(2));
    };
    assert!(
        duration > Duration::ZERO,
        "the completed span reports a positive duration, got {duration:?}"
    );
    assert!(
        stream.span_poll(span).is_err(),
        "a read span is freed: its handle is stale"
    );

    // ... and the ring is bounded: four open spans fill it, a fifth is busy, a cancel frees one.
    let open: Vec<_> = (0..4).map(|_| stream.span_begin().unwrap()).collect();
    assert_eq!(stream.span_begin(), Err(GpuError::Busy));
    stream.span_cancel(open[0]).unwrap();
    assert!(stream.span_begin().is_ok());
}
