//! The device's limits read from a real card: a multiprocessor count and a shared-memory opt-in limit that a card
//! has. Skips, passing, with no driver or device.
#![cfg(feature = "cuda")]

#[path = "common/skip.rs"]
mod skip;

use euhedral_gpu::cuda::{CudaGpu, CudaModule, Nvrtc};
use euhedral_gpu::{CompileOptions, Gpu, GpuError, Kernel, KernelOptions, Module};

#[test]
fn a_card_reports_its_multiprocessors_and_shared_memory_optin() {
    let gpu = match CudaGpu::open(0) {
        Ok(gpu) => gpu,
        Err(e) => {
            skip::skip(format_args!("no CUDA device: skipped ({e})"));
            return;
        }
    };
    let attributes = gpu.attributes();
    eprintln!("device attributes: {attributes:?}");
    assert!(attributes.multiprocessors >= 1);
    // Every card that opts in at all allows at least the 48 KiB a block gets without opting in.
    assert!(attributes.max_shared_memory_per_block_optin >= 48 * 1024);
    assert!(attributes.max_threads_per_multiprocessor >= 1);
    assert_eq!(
        attributes.max_resident_threads(),
        u64::from(attributes.multiprocessors)
            * u64::from(attributes.max_threads_per_multiprocessor)
    );
}

#[test]
fn a_card_reports_kernel_occupancy_across_block_sizes_and_dynamic_shared_memory() {
    let gpu = match CudaGpu::open(0) {
        Ok(gpu) => gpu,
        Err(e) => {
            skip::skip(format_args!("no CUDA device: skipped ({e})"));
            return;
        }
    };
    if Nvrtc::shared(None).is_err() {
        skip::skip(format_args!("no NVRTC: skipped"));
        return;
    }

    let attrs = gpu.attributes();
    let src = r#"
        extern "C" __global__ void dyn_shared(float* out) {
            extern __shared__ float smem[];
            unsigned int tid = threadIdx.x;
            smem[tid] = (float)tid;
            __syncthreads();
            out[tid] = smem[tid];
        }
    "#;
    let module = CudaModule::from_source(&gpu, src, &CompileOptions::default()).unwrap();
    let kernel = module.kernel("dyn_shared").unwrap();

    let b64 = kernel.occupancy(64, 0).unwrap();
    let b256 = kernel.occupancy(256, 0).unwrap();
    let b1024 = kernel.occupancy(1024, 0).unwrap();
    eprintln!(
        "cuda occupancy (0 shared): b64={b64}, b256={b256}, b1024={b1024}, max_threads_per_sm={}",
        attrs.max_threads_per_multiprocessor
    );
    assert!(b64 >= 1);
    assert!(b256 >= 1);
    assert!(b1024 >= 1);
    assert!(b64 * 64 <= attrs.max_threads_per_multiprocessor);
    assert!(b256 * 256 <= attrs.max_threads_per_multiprocessor);
    assert!(b1024 * 1024 <= attrs.max_threads_per_multiprocessor);
    assert!(b64 >= b256 && b256 >= b1024);

    // Increasing dynamic shared memory lowers active blocks per multiprocessor.
    let s48k = kernel.occupancy(256, 48 * 1024).unwrap();
    eprintln!("cuda occupancy (256 threads, 48 KiB shared): {s48k}");
    assert!(s48k >= 1);
    assert!(s48k <= b256);

    // Oversized block_threads cannot reside on a multiprocessor.
    let oversized = kernel.occupancy(2048, 0).unwrap();
    eprintln!("cuda occupancy (2048 threads, 0 shared): {oversized}");
    assert_eq!(oversized, 0);

    // Dynamic shared memory above 48 KiB before and after kernel_with opt-in.
    if attrs.max_shared_memory_per_block_optin > 48 * 1024 {
        let large_shared = (64 * 1024).min(attrs.max_shared_memory_per_block_optin as usize);
        let before_optin = kernel.occupancy(256, large_shared);
        eprintln!(
            "cuda occupancy (256 threads, {large_shared} B shared) before opt-in: {before_optin:?}"
        );
        if kernel
            .max_dynamic_shared_bytes()
            .is_some_and(|limit| large_shared > limit as usize)
        {
            assert_eq!(before_optin.unwrap(), 0);
        }
        let opted = module
            .kernel_with(
                "dyn_shared",
                KernelOptions {
                    max_dynamic_shared_bytes: large_shared as u32,
                },
            )
            .unwrap();
        let after_optin = opted.occupancy(256, large_shared).unwrap();
        eprintln!(
            "cuda occupancy (256 threads, {large_shared} B shared) after opt-in: {after_optin}"
        );
        assert!(after_optin >= 1);
        assert!(after_optin <= s48k);
    }

    // Entry validation refuses 0 and values above i32::MAX without touching the driver.
    match kernel.occupancy(0, 0) {
        Err(GpuError::Invalid(msg)) => {
            assert!(msg.contains("dyn_shared"), "{msg}");
            assert!(msg.contains('0'), "{msg}");
        }
        other => panic!("expected Invalid for 0 threads, got {other:?}"),
    }
    match kernel.occupancy(u32::MAX, 0) {
        Err(GpuError::Invalid(msg)) => {
            assert!(msg.contains("dyn_shared"), "{msg}");
            assert!(msg.contains(&u32::MAX.to_string()), "{msg}");
        }
        other => panic!("expected Invalid for u32::MAX threads, got {other:?}"),
    }
}
