//! Live-device integration tests for the Vulkan 1.2+ device backend (skipped, passing, when no
//! Vulkan loader or device is present unless `EUHEDRAL_DEVICE_REQUIRED` is set).
#![cfg(feature = "vulkan")]

use std::ffi::CString;
use std::sync::Arc;

use euhedral_memory::vulkan::{
    VulkanDevice, VulkanDeviceOptions, VulkanError, VulkanRawDevice, vk,
};

fn skip(reason: &str) {
    eprintln!("DEVICE-TEST-SKIPPED: {reason}");
    assert!(
        std::env::var_os("EUHEDRAL_DEVICE_REQUIRED").is_none(),
        "EUHEDRAL_DEVICE_REQUIRED is set and the test would have skipped: {reason}"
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
    };
    // SAFETY: handles are valid and `owned` outlives this call, which returns `Err` immediately.
    let bad_result = unsafe { VulkanDevice::from_raw(bad_raw) };
    assert!(matches!(bad_result, Err(VulkanError::Invalid(_))));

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
    };

    // SAFETY: `owned` holds valid handles with baseline features enabled and outlives `adopted`.
    let adopted = unsafe { VulkanDevice::from_raw(raw) }.unwrap();
    assert!(!adopted.is_owned());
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

    // Dropping the adopted wrapper must not destroy the underlying owned VkDevice or VkInstance.
    drop(adopted);

    let buf_info = vk::BufferCreateInfo::default()
        .size(256)
        .usage(vk::BufferUsageFlags::STORAGE_BUFFER);
    // SAFETY: `owned` is still alive and its `VkDevice` was not destroyed by dropping `adopted`.
    let buf = unsafe { owned.raw_device().create_buffer(&buf_info, None) }.unwrap();
    // SAFETY: `buf` was just created on `owned` and is unused.
    unsafe { owned.raw_device().destroy_buffer(buf, None) };
}
