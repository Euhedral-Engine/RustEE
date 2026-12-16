//! Live-device integration tests for the Vulkan 1.2+ device backend (skipped, passing, when no
//! Vulkan loader, ICD, or Vulkan 1.2+ device is present unless `EUHEDRAL_VULKAN_REQUIRED` is set).
#![cfg(feature = "vulkan")]

use std::array;
use std::ffi::CString;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(debug_assertions)]
use euhedral_data_structures::sync::HotScope;
use euhedral_memory::vulkan::{
    StagingRing, StagingRingOptions, VulkanDevice, VulkanDeviceMemory, VulkanDeviceOptions,
    VulkanError, VulkanMemoryOptions, VulkanPinnedHost, VulkanRawDevice, vk,
};
use euhedral_memory::{Backend, LocationId};

fn skip(reason: &str) {
    eprintln!("DEVICE-TEST-SKIPPED: {reason}");
    assert!(
        std::env::var_os("EUHEDRAL_VULKAN_REQUIRED").is_none(),
        "EUHEDRAL_VULKAN_REQUIRED is set and the test would have skipped: {reason}"
    );
}

fn open_device(options: &VulkanDeviceOptions) -> Option<Arc<VulkanDevice>> {
    match VulkanDevice::open(0, options) {
        Ok(device) => Some(device),
        Err(VulkanError::Load(reason)) => {
            skip(&format!("no Vulkan loader ({reason})"));
            None
        }
        Err(VulkanError::NoDevice { count: 0, .. }) => {
            skip("no Vulkan physical devices found");
            None
        }
        Err(VulkanError::Call {
            call: "vkCreateInstance",
            code: vk::Result::ERROR_INCOMPATIBLE_DRIVER,
        }) => {
            skip("Vulkan loader has no compatible ICD (VK_ERROR_INCOMPATIBLE_DRIVER)");
            None
        }
        Err(VulkanError::Call {
            call: "vkEnumeratePhysicalDevices",
            code: vk::Result::ERROR_INITIALIZATION_FAILED,
        }) => {
            skip("Vulkan physical device enumeration failed (no ICD)");
            None
        }
        Err(VulkanError::Unsupported(reason)) => {
            skip(&format!("Vulkan 1.2+ baseline unsupported ({reason})"));
            None
        }
        Err(err) => panic!("unexpected VulkanDevice::open failure: {err}"),
    }
}

#[test]
fn open_device_zero_exposes_properties_queues_and_raw_handles() {
    let options = VulkanDeviceOptions::default()
        .with_application_name(CString::new("euhedral-memory-vulkan-test").unwrap());
    let Some(dev) = open_device(&options) else {
        return;
    };

    let count = VulkanDevice::device_count().unwrap();
    assert!(count >= 1);

    assert!(dev.is_owned());
    assert_ne!(dev.raw_physical_device(), vk::PhysicalDevice::null());
    assert_ne!(dev.raw_device().handle(), vk::Device::null());
    assert_ne!(dev.raw_instance().handle(), vk::Instance::null());
    let _entry = dev.raw_entry();

    let props = dev.properties();
    assert!(!props.device_name.is_empty());
    assert!(props.api_version >= vk::API_VERSION_1_2);
    assert!(props.max_push_constants_size >= 128);
    assert!(props.max_compute_work_group_invocations > 0);
    assert!(!props.memory_types.is_empty());
    assert!(!props.memory_heaps.is_empty());
    assert!(!dev.queue_families().is_empty());

    assert_eq!(dev.compute_queue_count(), 1);
    let q0 = dev.compute_queue(0).expect("compute queue 0");
    assert_ne!(q0, vk::Queue::null());
    assert_eq!(dev.raw_queue(dev.compute_queue_family(), 0), Some(q0));
    assert_eq!(dev.compute_queue(1), None);
    assert_eq!(dev.transfer_queue_family(), None);
    assert_eq!(dev.transfer_queue_count(), 0);
    assert_eq!(dev.transfer_queue(0), None);

    assert!(
        dev.find_memory_type(
            u32::MAX,
            vk::MemoryPropertyFlags::DEVICE_LOCAL,
            vk::MemoryPropertyFlags::empty(),
        )
        .is_some()
    );
    assert!(
        dev.find_memory_type(
            u32::MAX,
            vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT,
            vk::MemoryPropertyFlags::HOST_CACHED,
        )
        .is_some()
    );

    let debug = format!("{dev:?}");
    assert!(debug.contains("VulkanDevice"));

    #[cfg(debug_assertions)]
    {
        let locks = HotScope::count_lifecycle_locks(|| {
            let _ = dev.raw_entry();
            let _ = dev.raw_instance();
            let _ = dev.raw_physical_device();
            let _ = dev.raw_device();
            let _ = dev.is_owned();
            let _ = dev.compute_queue_family();
            let _ = dev.compute_queue_count();
            let _ = dev.compute_queue(0);
            let _ = dev.transfer_queue_family();
            let _ = dev.transfer_queue_count();
            let _ = dev.transfer_queue(0);
            let _ = dev.raw_queue(dev.compute_queue_family(), 0);
            let _ = dev.queue_families();
            let _ = dev.properties();
            let _ = dev.find_memory_type(
                u32::MAX,
                vk::MemoryPropertyFlags::DEVICE_LOCAL,
                vk::MemoryPropertyFlags::empty(),
            );
            let _ = dev.device_buffers();
            let _ = dev.host_buffers();
        });
        assert_eq!(
            locks, 0,
            "hot-path VulkanDevice accessors must take no lifecycle locks"
        );
    }
}

#[test]
fn open_rejects_zero_compute_queues_and_out_of_range_ordinal() {
    let invalid = VulkanDevice::open(0, &VulkanDeviceOptions::default().with_compute_queues(0));
    assert!(matches!(invalid, Err(VulkanError::Invalid(_))));

    let Some(_probe) = open_device(&VulkanDeviceOptions::default()) else {
        return;
    };

    let out_of_range = VulkanDevice::open(usize::MAX, &VulkanDeviceOptions::default());
    assert!(matches!(
        out_of_range,
        Err(VulkanError::NoDevice {
            ordinal: usize::MAX,
            count,
        }) if count >= 1
    ));
}

#[test]
fn open_rejects_nonexistent_extensions() {
    let Some(_probe) = open_device(&VulkanDeviceOptions::default()) else {
        return;
    };

    let bad_dev_ext = VulkanDeviceOptions::default()
        .with_device_extension(CString::new("VK_EUHEDRAL_nonexistent_device_ext").unwrap());
    assert!(matches!(
        VulkanDevice::open(0, &bad_dev_ext),
        Err(VulkanError::Unsupported(_))
    ));

    let bad_inst_ext = VulkanDeviceOptions::default()
        .with_instance_extension(CString::new("VK_EUHEDRAL_nonexistent_instance_ext").unwrap());
    assert!(matches!(
        VulkanDevice::open(0, &bad_inst_ext),
        Err(VulkanError::Unsupported(_))
    ));
}

#[test]
fn from_raw_adopts_handles_without_destroying_owned_device() {
    let options = VulkanDeviceOptions::default()
        .with_compute_queues(1)
        .with_transfer_queues(1);
    let Some(owned) = open_device(&options) else {
        return;
    };

    let compute_queues: Vec<vk::Queue> = (0..owned.compute_queue_count())
        .map(|i| owned.compute_queue(i).unwrap())
        .collect();
    let transfer_queues: Vec<vk::Queue> = (0..owned.transfer_queue_count())
        .map(|i| owned.transfer_queue(i).unwrap())
        .collect();

    // Empty compute_queues is rejected before adopting.
    let bad_raw = VulkanRawDevice {
        entry: owned.raw_entry().clone(),
        instance: owned.raw_instance().clone(),
        physical_device: owned.raw_physical_device(),
        device: owned.raw_device().clone(),
        compute_family: owned.compute_queue_family(),
        compute_queues: Vec::new(),
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: owned.properties().features,
        buffer_table_capacity: None,
    };
    // SAFETY: handles are valid and `owned` outlives this call, which returns `Err` immediately.
    let bad_result = unsafe { VulkanDevice::from_raw(bad_raw) };
    assert!(matches!(bad_result, Err(VulkanError::Invalid(_))));

    // Out-of-range compute_family is rejected against queried queue families.
    let bad_family = VulkanRawDevice {
        entry: owned.raw_entry().clone(),
        instance: owned.raw_instance().clone(),
        physical_device: owned.raw_physical_device(),
        device: owned.raw_device().clone(),
        compute_family: owned.queue_families().len() as u32 + 4,
        compute_queues: compute_queues.clone(),
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: owned.properties().features,
        buffer_table_capacity: None,
    };
    // SAFETY: handles are valid and `owned` outlives this call, which returns `Err` on validation.
    let bad_family_result = unsafe { VulkanDevice::from_raw(bad_family) };
    assert!(matches!(bad_family_result, Err(VulkanError::Invalid(_))));

    // Excessive compute_queues count is rejected against queried family queue_count.
    let compute_fam_count = owned
        .queue_families()
        .iter()
        .find(|f| f.family_index == owned.compute_queue_family())
        .unwrap()
        .queue_count as usize;
    let too_many_queues = VulkanRawDevice {
        entry: owned.raw_entry().clone(),
        instance: owned.raw_instance().clone(),
        physical_device: owned.raw_physical_device(),
        device: owned.raw_device().clone(),
        compute_family: owned.compute_queue_family(),
        compute_queues: vec![compute_queues[0]; compute_fam_count + 1],
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: owned.properties().features,
        buffer_table_capacity: None,
    };
    // SAFETY: handles are valid and `owned` outlives this call, which returns `Err` on validation.
    let too_many_result = unsafe { VulkanDevice::from_raw(too_many_queues) };
    assert!(matches!(too_many_result, Err(VulkanError::Invalid(_))));

    // Non-compute family passed as compute_family is rejected when such a family exists on the device.
    if let Some(non_compute) = owned
        .queue_families()
        .iter()
        .find(|f| !f.flags.contains(vk::QueueFlags::COMPUTE))
    {
        let wrong_flags = VulkanRawDevice {
            entry: owned.raw_entry().clone(),
            instance: owned.raw_instance().clone(),
            physical_device: owned.raw_physical_device(),
            device: owned.raw_device().clone(),
            compute_family: non_compute.family_index,
            compute_queues: compute_queues.clone(),
            transfer_family: None,
            transfer_queues: Vec::new(),
            features: owned.properties().features,
            buffer_table_capacity: None,
        };
        // SAFETY: handles are valid and `owned` outlives this call, which returns `Err` on validation.
        let wrong_flags_result = unsafe { VulkanDevice::from_raw(wrong_flags) };
        assert!(matches!(wrong_flags_result, Err(VulkanError::Invalid(_))));
    }

    let raw = VulkanRawDevice {
        entry: owned.raw_entry().clone(),
        instance: owned.raw_instance().clone(),
        physical_device: owned.raw_physical_device(),
        device: owned.raw_device().clone(),
        compute_family: owned.compute_queue_family(),
        compute_queues: compute_queues.clone(),
        transfer_family: owned.transfer_queue_family(),
        transfer_queues: transfer_queues.clone(),
        features: owned.properties().features,
        buffer_table_capacity: Some(64),
    };

    // SAFETY: `owned` holds valid handles with baseline features enabled and outlives `adopted`.
    let adopted = unsafe { VulkanDevice::from_raw(raw) }.unwrap();
    assert!(!adopted.is_owned());
    assert_eq!(adopted.device_buffers().capacity(), 64);
    assert_eq!(adopted.host_buffers().capacity(), 64);
    assert_eq!(adopted.properties(), owned.properties());
    assert_eq!(adopted.compute_queue_family(), owned.compute_queue_family());
    assert_eq!(adopted.compute_queue(0), owned.compute_queue(0));
    assert_eq!(
        adopted.transfer_queue_family(),
        owned.transfer_queue_family()
    );
    assert_eq!(adopted.transfer_queue(0), owned.transfer_queue(0));
    assert_eq!(
        adopted.raw_queue(adopted.compute_queue_family(), 0),
        owned.compute_queue(0)
    );

    // Dropping the adopted wrapper must not destroy the underlying owned VkDevice or VkInstance,
    // and both `from_raw` and adopted `Drop` must remain lock-free.
    #[cfg(debug_assertions)]
    {
        let raw_check = VulkanRawDevice {
            entry: owned.raw_entry().clone(),
            instance: owned.raw_instance().clone(),
            physical_device: owned.raw_physical_device(),
            device: owned.raw_device().clone(),
            compute_family: owned.compute_queue_family(),
            compute_queues: compute_queues.clone(),
            transfer_family: owned.transfer_queue_family(),
            transfer_queues: transfer_queues.clone(),
            features: owned.properties().features,
            buffer_table_capacity: Some(16),
        };
        let locks = HotScope::count_lifecycle_locks(|| {
            // SAFETY: `owned` holds valid handles with baseline features enabled and outlives this scope.
            let adopted_hot = unsafe { VulkanDevice::from_raw(raw_check) }.unwrap();
            drop(adopted_hot);
        });
        assert_eq!(
            locks, 0,
            "VulkanDevice::from_raw and adopted Drop must take no lifecycle locks"
        );
    }

    drop(adopted);

    let buf_info = vk::BufferCreateInfo::default()
        .size(256)
        .usage(vk::BufferUsageFlags::STORAGE_BUFFER);
    // SAFETY: `owned` is still alive and its `VkDevice` was not destroyed by dropping `adopted`.
    let buf = unsafe { owned.raw_device().create_buffer(&buf_info, None) }.unwrap();
    // SAFETY: `buf` was just created on `owned` and is unused.
    unsafe { owned.raw_device().destroy_buffer(buf, None) };
}

struct AbortOnPanic<'a>(&'a AtomicBool);

impl Drop for AbortOnPanic<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.store(true, Ordering::Release);
        }
    }
}

#[allow(
    clippy::disallowed_methods,
    reason = "test-only deadline-bounded gate helper yields while waiting for sibling threads"
)]
fn wait_until(deadline: Instant, stop: &AtomicBool, what: &str, pred: impl Fn() -> bool) {
    while !pred() {
        assert!(
            !stop.load(Ordering::Acquire),
            "aborted while waiting for {what}"
        );
        assert!(
            Instant::now() < deadline,
            "hang guard expired waiting for {what}"
        );
        thread::yield_now();
    }
}

#[test]
fn repeated_open_and_device_count_reuses_shared_instance_with_stable_ordinal_zero() {
    let options = VulkanDeviceOptions::default();
    let Some(first) = open_device(&options) else {
        return;
    };
    let expected_instance = first.raw_instance().handle();
    let expected_name = first.properties().device_name.clone();
    assert!(first.is_owned());
    drop(first);

    for round in 0..6 {
        let count = VulkanDevice::device_count().expect("VulkanDevice::device_count");
        assert!(count >= 1, "expected at least one Vulkan physical device");

        let dev = VulkanDevice::open(0, &options).expect("VulkanDevice::open");
        assert!(dev.is_owned());
        assert_eq!(
            dev.raw_instance().handle(),
            expected_instance,
            "round {round}: default open must reuse process-wide VkInstance"
        );
        assert_eq!(
            dev.properties().device_name,
            expected_name,
            "round {round}: ordinal 0 device name must stay stable"
        );
        assert!(dev.compute_queue(0).is_some());
        drop(dev);
    }
}

#[test]
fn dedicated_instance_extension_opens_and_cleans_up_without_breaking_shared_instance() {
    let default_opts = VulkanDeviceOptions::default();
    let Some(first) = open_device(&default_opts) else {
        return;
    };
    let shared_instance = first.raw_instance().handle();
    // SAFETY: `first.raw_entry()` holds the loaded Vulkan entry points and no layer filter is passed.
    let available = unsafe {
        first
            .raw_entry()
            .enumerate_instance_extension_properties(None)
    }
    .expect("vkEnumerateInstanceExtensionProperties");
    let preferred = [
        c"VK_KHR_get_physical_device_properties2",
        c"VK_KHR_external_memory_capabilities",
        c"VK_KHR_external_semaphore_capabilities",
    ];
    let chosen_ext = preferred
        .iter()
        .find(|&&name| {
            available
                .iter()
                .any(|ext| ext.extension_name_as_c_str().ok() == Some(name))
        })
        .map(|&name| CString::from(name))
        .or_else(|| {
            available
                .iter()
                .find_map(|ext| ext.extension_name_as_c_str().ok().map(CString::from))
        });
    drop(first);

    let Some(ext_name) = chosen_ext else {
        return;
    };

    // Dedicated open with an available instance extension creates and destroys its own VkInstance.
    let dedicated_opts = VulkanDeviceOptions::default()
        .with_application_name(CString::new("euhedral-dedicated-instance-test").unwrap())
        .with_instance_extension(ext_name.clone());
    let dedicated = VulkanDevice::open(0, &dedicated_opts).expect("dedicated VulkanDevice::open");
    assert!(dedicated.is_owned());
    assert_ne!(
        dedicated.raw_instance().handle(),
        shared_instance,
        "non-empty extra_instance_extensions must create a dedicated VkInstance"
    );
    drop(dedicated);

    assert!(VulkanDevice::device_count().expect("device_count after dedicated drop") >= 1);
    let after_dedicated =
        VulkanDevice::open(0, &default_opts).expect("shared open after dedicated drop");
    assert_eq!(after_dedicated.raw_instance().handle(), shared_instance);
    drop(after_dedicated);

    // Out-of-range ordinal after dedicated vkCreateInstance exercises InstanceGuard::drop under VULKAN_LIFECYCLE.
    let guard_opts = VulkanDeviceOptions::default().with_instance_extension(ext_name);
    let err = VulkanDevice::open(usize::MAX, &guard_opts);
    assert!(matches!(
        err,
        Err(VulkanError::NoDevice {
            ordinal: usize::MAX,
            count,
        }) if count >= 1
    ));

    assert!(VulkanDevice::device_count().expect("device_count after InstanceGuard drop") >= 1);
    let after_guard =
        VulkanDevice::open(0, &default_opts).expect("shared open after InstanceGuard drop");
    assert_eq!(after_guard.raw_instance().handle(), shared_instance);
}

#[test]
fn concurrent_device_count_and_shared_device_use_across_threads() {
    let Some(dev) = open_device(&VulkanDeviceOptions::default()) else {
        return;
    };
    let expected_name = dev.properties().device_name.clone();

    const THREADS: usize = 6;
    const ROUNDS: usize = 4;
    let deadline = Instant::now() + Duration::from_secs(30);
    let stop = AtomicBool::new(false);
    let round_ready: [AtomicUsize; ROUNDS] = array::from_fn(|_| AtomicUsize::new(0));
    let completed = AtomicUsize::new(0);

    thread::scope(|scope| {
        for tid in 0..THREADS {
            let dev = Arc::clone(&dev);
            let stop = &stop;
            let round_ready = &round_ready;
            let completed = &completed;
            let expected_name = &expected_name;
            scope.spawn(move || {
                let _abort = AbortOnPanic(stop);
                let mem_opts = VulkanMemoryOptions::default()
                    .with_slab_bytes(1 << 20)
                    .with_alignment(256);
                let ring_opts = StagingRingOptions::default()
                    .with_chunk_bytes(4096)
                    .with_chunk_count(2);

                for (round, gate) in round_ready.iter().enumerate() {
                    gate.fetch_add(1, Ordering::AcqRel);
                    wait_until(
                        deadline,
                        stop,
                        &format!("thread {tid} round {round} start gate"),
                        || gate.load(Ordering::Acquire) == THREADS,
                    );

                    let count = VulkanDevice::device_count().expect("VulkanDevice::device_count");
                    assert!(count >= 1, "expected at least one Vulkan physical device");
                    assert_eq!(dev.properties().device_name, *expected_name);
                    assert!(dev.compute_queue(0).is_some());

                    if (tid + round) % 2 == 0 {
                        let backend = VulkanDeviceMemory::new(
                            Arc::clone(&dev),
                            LocationId(tid as u16),
                            mem_opts,
                        )
                        .expect("VulkanDeviceMemory::new");
                        let block = backend.alloc(4096).expect("device alloc");
                        assert!(
                            dev.device_buffers()
                                .lookup(block.addr, block.bytes)
                                .is_some()
                        );
                        // SAFETY: block came from `backend` and was never submitted to the GPU.
                        unsafe { backend.free(block) };
                        backend.trim();
                    } else {
                        let backend = VulkanPinnedHost::new(
                            Arc::clone(&dev),
                            LocationId(tid as u16),
                            mem_opts,
                        )
                        .expect("VulkanPinnedHost::new");
                        let block = backend.alloc(4096).expect("host alloc");
                        assert!(dev.host_buffers().lookup(block.addr, block.bytes).is_some());
                        // SAFETY: block came from `backend` and was never submitted to the GPU.
                        unsafe { backend.free(block) };
                        backend.trim();
                    }

                    let mut ring =
                        StagingRing::new(Arc::clone(&dev), ring_opts).expect("StagingRing::new");
                    let mut chunk = ring.try_acquire().expect("staging chunk");
                    chunk.as_mut_slice().fill((tid + round) as u8);
                    assert!(chunk.as_slice().iter().all(|&b| b == (tid + round) as u8));
                    ring.release_now(chunk).expect("release_now");

                    completed.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
    });

    assert_eq!(completed.load(Ordering::Acquire), THREADS * ROUNDS);
    assert!(dev.device_buffers().is_empty());
    assert!(dev.host_buffers().is_empty());
}
