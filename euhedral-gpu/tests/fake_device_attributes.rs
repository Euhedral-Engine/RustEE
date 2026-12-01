//! The device's limits a launch planner sizes work by: the fake reports settable values.
#![cfg(feature = "fake")]

use euhedral_gpu::fake::{
    DEFAULT_ATTRIBUTES, DEFAULT_DYNAMIC_SHARED_BYTES, FakeContext, FakeFault, FakeGpu, FakeModule,
};
use euhedral_gpu::{
    Args, CompileOptions, DeviceAttributes, Gpu, GpuError, Kernel, KernelOptions, Lane,
    LaneEnqueue, Launch, Module, Stream, StreamOptions,
};

#[test]
fn a_new_fake_reports_its_defaults() {
    let gpu = FakeGpu::new();
    let attrs = gpu.attributes();
    assert_eq!(attrs, DEFAULT_ATTRIBUTES);
    assert!(attrs.max_threads_per_multiprocessor > 0);
    assert_eq!(
        attrs.max_resident_threads(),
        u64::from(attrs.multiprocessors) * u64::from(attrs.max_threads_per_multiprocessor)
    );
}

#[test]
fn the_fake_reports_what_was_set() {
    let gpu = FakeGpu::new();
    let set = DeviceAttributes {
        multiprocessors: 132,
        max_shared_memory_per_block_optin: 227 * 1024,
        max_threads_per_multiprocessor: 2048,
    };
    gpu.set_attributes(set);
    assert_eq!(gpu.attributes(), set);
    assert_eq!(gpu.attributes().max_resident_threads(), 132 * 2048);
    assert_ne!(set, DEFAULT_ATTRIBUTES);
}

#[test]
fn max_resident_threads_widens_to_u64_without_overflow() {
    let attrs = DeviceAttributes {
        multiprocessors: u32::MAX,
        max_shared_memory_per_block_optin: 48 * 1024,
        max_threads_per_multiprocessor: 2048,
    };
    assert_eq!(attrs.max_resident_threads(), u64::from(u32::MAX) * 2048);
}

#[test]
fn a_kernel_opt_in_above_the_devices_limit_is_refused_and_one_at_it_succeeds() {
    let gpu = FakeGpu::new();
    gpu.define("k", |_, _, _| Ok(()));
    gpu.set_attributes(DeviceAttributes {
        multiprocessors: 4,
        max_shared_memory_per_block_optin: 64 * 1024,
        max_threads_per_multiprocessor: 1024,
    });
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let at = KernelOptions {
        max_dynamic_shared_bytes: 64 * 1024,
    };
    assert!(module.kernel_with("k", at).is_ok());
    let above = KernelOptions {
        max_dynamic_shared_bytes: 64 * 1024 + 1,
    };
    assert!(matches!(
        module.kernel_with("k", above),
        Err(GpuError::Invalid(_))
    ));
}

#[test]
fn fake_module_reports_image_bytes_for_source_and_image() {
    let gpu = FakeGpu::new();
    let source = "extern \"C\" __global__ void k() {}";
    let from_src = FakeModule::from_source(&gpu, source, &CompileOptions::default()).unwrap();
    assert_eq!(from_src.image_bytes(), source.len() as u64);

    let empty_src = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    assert_eq!(empty_src.image_bytes(), 0);

    let image = [0x7fu8, b'E', b'L', b'F', 1, 2, 3, 4, 5];
    let from_img = FakeModule::from_image(&gpu, &image).unwrap();
    assert_eq!(from_img.image_bytes(), image.len() as u64);
}

#[test]
fn fake_kernel_reports_default_and_configured_local_bytes_per_thread() {
    let gpu = FakeGpu::new();
    gpu.define("plain", |_, _, _| Ok(()));
    gpu.define_with_local_bytes("spilling", 512, |_, _, _| Ok(()));

    let module = FakeModule::from_source(&gpu, "src", &CompileOptions::default()).unwrap();
    let plain = module.kernel("plain").unwrap();
    let spilling = module.kernel("spilling").unwrap();
    assert_eq!(plain.local_bytes_per_thread(), 0);
    assert_eq!(spilling.local_bytes_per_thread(), 512);
}

#[derive(Clone, Debug)]
struct StubKernel;

impl Kernel for StubKernel {
    fn name(&self) -> &str {
        "stub_kernel"
    }

    fn id(&self) -> u64 {
        42
    }
}

#[test]
fn default_kernel_occupancy_returns_invalid_naming_kernel() {
    let err = StubKernel.occupancy(256, 0).unwrap_err();
    match err {
        GpuError::Invalid(msg) => assert!(msg.contains("stub_kernel"), "{msg}"),
        other => panic!("expected GpuError::Invalid, got {other:?}"),
    }
}

#[test]
fn fake_occupancy_decreases_monotonically_with_threads_and_shared_memory() {
    let gpu = FakeGpu::new();
    gpu.define("k", |_, _, _| Ok(()));
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let k = module.kernel("k").unwrap();

    let b64 = k.occupancy(64, 0).unwrap();
    let b256 = k.occupancy(256, 0).unwrap();
    let b512 = k.occupancy(512, 0).unwrap();
    let b1024 = k.occupancy(1024, 0).unwrap();
    assert!(b64 >= b256 && b256 >= b512 && b512 >= b1024 && b1024 >= 1);
    assert_eq!(b64, DEFAULT_ATTRIBUTES.max_threads_per_multiprocessor / 64);
    assert_eq!(
        b256,
        DEFAULT_ATTRIBUTES.max_threads_per_multiprocessor / 256
    );
    assert_eq!(
        b512,
        DEFAULT_ATTRIBUTES.max_threads_per_multiprocessor / 512
    );
    assert_eq!(
        b1024,
        DEFAULT_ATTRIBUTES.max_threads_per_multiprocessor / 1024
    );

    let s0 = k.occupancy(64, 0).unwrap();
    let s16k = k.occupancy(64, 16 * 1024).unwrap();
    let s32k = k.occupancy(64, 32 * 1024).unwrap();
    let s48k = k.occupancy(64, 48 * 1024).unwrap();
    assert!(s0 >= s16k && s16k >= s32k && s32k >= s48k && s48k >= 1);
}

#[test]
fn fake_occupancy_respects_dynamic_shared_opt_in_limit() {
    let gpu = FakeGpu::new();
    gpu.define("k", |_, _, _| Ok(()));
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let k = module.kernel("k").unwrap();

    let above_default = DEFAULT_DYNAMIC_SHARED_BYTES as usize + 1024;
    assert_eq!(k.occupancy(256, above_default).unwrap(), 0);

    let opted = module
        .kernel_with(
            "k",
            KernelOptions {
                max_dynamic_shared_bytes: 96 * 1024,
            },
        )
        .unwrap();
    let blocks_after = opted.occupancy(256, above_default).unwrap();
    assert!(blocks_after >= 1);
    // The limit is shared by handles of the same kernel in the module.
    assert_eq!(k.occupancy(256, above_default).unwrap(), blocks_after);
    assert_eq!(opted.occupancy(256, 96 * 1024 + 1).unwrap(), 0);
}

#[test]
fn fake_occupancy_returns_zero_for_oversized_blocks() {
    let gpu = FakeGpu::new();
    gpu.define("k", |_, _, _| Ok(()));
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let k = module.kernel("k").unwrap();

    assert_eq!(k.occupancy(1025, 0).unwrap(), 0);
    assert_eq!(k.occupancy(2048, 0).unwrap(), 0);

    gpu.set_attributes(DeviceAttributes {
        multiprocessors: 4,
        max_shared_memory_per_block_optin: 64 * 1024,
        max_threads_per_multiprocessor: 512,
    });
    assert_eq!(k.occupancy(512, 0).unwrap(), 1);
    assert_eq!(k.occupancy(513, 0).unwrap(), 0);
    assert_eq!(k.occupancy(1024, 0).unwrap(), 0);
}

#[test]
fn fake_occupancy_refuses_zero_and_i32_overflow_block_threads() {
    let gpu = FakeGpu::new();
    gpu.define("bad_threads_kernel", |_, _, _| Ok(()));
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let k = module.kernel("bad_threads_kernel").unwrap();

    match k.occupancy(0, 0) {
        Err(GpuError::Invalid(msg)) => {
            assert!(msg.contains("bad_threads_kernel"), "{msg}");
            assert!(msg.contains('0'), "{msg}");
        }
        other => panic!("expected Invalid for 0 threads, got {other:?}"),
    }

    let overflow = i32::MAX as u32 + 1;
    match k.occupancy(overflow, 0) {
        Err(GpuError::Invalid(msg)) => {
            assert!(msg.contains("bad_threads_kernel"), "{msg}");
            assert!(msg.contains(&overflow.to_string()), "{msg}");
        }
        other => panic!("expected Invalid for {overflow} threads, got {other:?}"),
    }

    match k.occupancy(u32::MAX, 0) {
        Err(GpuError::Invalid(msg)) => {
            assert!(msg.contains("bad_threads_kernel"), "{msg}");
            assert!(msg.contains(&u32::MAX.to_string()), "{msg}");
        }
        other => panic!("expected Invalid for u32::MAX threads, got {other:?}"),
    }
}

#[test]
fn fake_set_attributes_updates_modeled_occupancy() {
    let gpu = FakeGpu::new();
    gpu.define("k", |_, _, _| Ok(()));
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let k = module.kernel("k").unwrap();

    assert_eq!(k.occupancy(256, 0).unwrap(), 6);
    gpu.set_attributes(DeviceAttributes {
        multiprocessors: 16,
        max_shared_memory_per_block_optin: 128 * 1024,
        max_threads_per_multiprocessor: 2048,
    });
    assert_eq!(k.occupancy(256, 0).unwrap(), 8);
    assert_eq!(k.occupancy(256, 32 * 1024).unwrap(), 4);
}

#[test]
fn fake_set_kernel_occupancy_overrides_before_and_after_define() {
    let gpu = FakeGpu::new();
    // Register override before define.
    gpu.set_kernel_occupancy(
        "before",
        |threads, shared| {
            if shared > 0 { 1 } else { 1024 / threads }
        },
    );
    gpu.define("before", |_, _, _| Ok(()));

    // Register override after define.
    gpu.define("after", |_, _, _| Ok(()));
    gpu.set_kernel_occupancy("after", |threads, shared| {
        u32::from(threads == 128 && shared == 4096) * 7
    });

    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let before = module.kernel("before").unwrap();
    let after = module.kernel("after").unwrap();

    assert_eq!(before.occupancy(256, 0).unwrap(), 4);
    assert_eq!(before.occupancy(256, 1024).unwrap(), 1);
    assert_eq!(after.occupancy(128, 4096).unwrap(), 7);
    assert_eq!(after.occupancy(256, 0).unwrap(), 0);

    // Entry validation still holds with custom override.
    assert!(matches!(before.occupancy(0, 0), Err(GpuError::Invalid(_))));
    assert!(matches!(
        after.occupancy(u32::MAX, 0),
        Err(GpuError::Invalid(_))
    ));
}

#[test]
fn fake_occupancy_returns_poisoned_on_poisoned_device() {
    let gpu = FakeGpu::new();
    gpu.define("boom", |_, _, _| Err(FakeFault::IllegalAddress));
    gpu.define("custom", |_, _, _| Ok(()));
    gpu.set_kernel_occupancy("custom", |_, _| 5);
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let boom = module.kernel("boom").unwrap();
    let custom = module.kernel("custom").unwrap();

    let (_pool, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    streams[0]
        .submit(|q| {
            // SAFETY: fake kernel performs no memory access and returns a fault.
            unsafe { q.launch(&boom, Launch::linear(1, 1), &Args::new()) }
        })
        .unwrap();
    gpu.run_until_idle();
    gpu.observe_fault();
    assert!(gpu.poisoned().is_some());

    assert!(matches!(boom.occupancy(256, 0), Err(GpuError::Poisoned(_))));
    assert!(matches!(
        custom.occupancy(256, 0),
        Err(GpuError::Poisoned(_))
    ));
    // Entry validation still rejects invalid block_threads before poison check.
    assert!(matches!(boom.occupancy(0, 0), Err(GpuError::Invalid(_))));
}

#[test]
fn unstepped_launch_does_not_leak_fake_gpu_context() {
    let ctx = FakeContext::new();
    let gpu = ctx.open();
    gpu.define("noop", |_, _, _| Ok(()));
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let kernel = module.kernel("noop").unwrap();

    let (pool, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    let shared = streams[0].shared();
    streams[0]
        .submit(|q| {
            // SAFETY: fake kernel performs no memory access.
            unsafe { q.launch(&kernel, Launch::linear(1, 1), &Args::new()) }
        })
        .unwrap();
    shared
        .submit(|q| {
            // SAFETY: fake kernel performs no memory access.
            unsafe { q.launch(&kernel, Launch::linear(1, 1), &Args::new()) }
        })
        .unwrap();

    // Drop every handle except the kernel without stepping the queued launches.
    drop(shared);
    drop(streams);
    drop(pool);
    drop(module);
    drop(gpu);
    assert!(ctx.active(), "live kernel handle keeps fake context active");
    assert_eq!(ctx.released(), 0);

    // Dropping the last kernel handle releases the context with no reference cycle.
    drop(kernel);
    assert!(!ctx.active(), "unstepped launch must not leak FakeGpu");
    assert_eq!(ctx.released(), 1);
}

#[test]
fn fake_occupancy_handles_zero_device_attributes_without_panicking() {
    let gpu = FakeGpu::new();
    gpu.define("k", |_, _, _| Ok(()));
    let module = FakeModule::from_source(&gpu, "", &CompileOptions::default()).unwrap();
    let k = module.kernel("k").unwrap();

    gpu.set_attributes(DeviceAttributes {
        multiprocessors: 4,
        max_shared_memory_per_block_optin: 64 * 1024,
        max_threads_per_multiprocessor: 0,
    });
    assert_eq!(k.occupancy(256, 0).unwrap(), 0);
    assert_eq!(k.occupancy(256, 4096).unwrap(), 0);

    gpu.set_attributes(DeviceAttributes {
        multiprocessors: 4,
        max_shared_memory_per_block_optin: 0,
        max_threads_per_multiprocessor: 1024,
    });
    assert_eq!(k.occupancy(256, 0).unwrap(), 4);
    assert_eq!(k.occupancy(256, 1).unwrap(), 0);
    assert_eq!(k.occupancy(256, 4096).unwrap(), 0);

    gpu.set_attributes(DeviceAttributes {
        multiprocessors: 4,
        max_shared_memory_per_block_optin: 0,
        max_threads_per_multiprocessor: 0,
    });
    assert_eq!(k.occupancy(256, 0).unwrap(), 0);
    assert_eq!(k.occupancy(256, 4096).unwrap(), 0);
}
