//! The device's limits a launch planner sizes work by: the fake reports settable values.
#![cfg(feature = "fake")]

use euhedral_gpu::fake::{DEFAULT_ATTRIBUTES, FakeGpu, FakeModule};
use euhedral_gpu::{
    CompileOptions, DeviceAttributes, Gpu, GpuError, Kernel, KernelOptions, Module,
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
