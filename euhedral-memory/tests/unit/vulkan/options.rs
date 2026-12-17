use std::ffi::CString;

use ash::vk;

use super::*;
use crate::vulkan::alloc::granted_bytes;
use crate::vulkan::{
    BufferTable, DEFAULT_ALIGNMENT, DEFAULT_BUFFER_TABLE_CAPACITY, DEFAULT_MAX_CACHED_BYTES,
    DEFAULT_SLAB_BYTES, DEFAULT_STAGING_CHUNK_BYTES, DEFAULT_STAGING_CHUNK_COUNT,
    ExportableVulkanTimelineSemaphore, ExternalVulkanBuffer, StagingChunk, StagingRing,
    StagingRingOptions, VulkanDevice, VulkanDeviceMemory, VulkanError, VulkanMemoryOptions,
    VulkanPinnedHost, classify,
};

const _: fn() = || {
    fn assert_send<T: Send>() {}
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<VulkanDevice>();
    assert_send_sync::<BufferTable>();
    assert_send_sync::<VulkanDeviceMemory>();
    assert_send_sync::<VulkanPinnedHost>();
    assert_send_sync::<ExternalVulkanBuffer>();
    assert_send_sync::<ExportableVulkanTimelineSemaphore>();
    assert_send::<StagingRing>();
    assert_send::<StagingChunk>();
};

fn sample_properties(memory_types: Vec<VulkanMemoryType>) -> VulkanDeviceProperties {
    VulkanDeviceProperties {
        device_name: "Test GPU".into(),
        api_version: vk::API_VERSION_1_3,
        vendor_id: 0x10de,
        device_id: 0x1234,
        max_push_constants_size: 256,
        timestamp_period: 1.0,
        max_compute_shared_memory_size: 49_152,
        max_compute_work_group_invocations: 1024,
        max_compute_work_group_size: [1024, 1024, 64],
        max_compute_work_group_count: [65_535, 65_535, 65_535],
        subgroup_size: 32,
        min_memory_map_alignment: 64,
        memory_types,
        memory_heaps: vec![VulkanMemoryHeap {
            index: 0,
            size: 1 << 30,
            flags: vk::MemoryHeapFlags::DEVICE_LOCAL,
        }],
        features: VulkanFeatureSupport::default(),
    }
}

fn dummy_entry() -> ash::Entry {
    ash::Entry::from_parts_1_1(
        ash::StaticFn::load(|_| std::ptr::null()),
        ash::EntryFnV1_0::load(|_| std::ptr::null()),
        ash::EntryFnV1_1::load(|_| std::ptr::null()),
    )
}

fn dummy_instance(handle: vk::Instance) -> ash::Instance {
    // SAFETY: dummy function pointers are never invoked when `from_raw` rejects invalid handles at entry.
    unsafe { ash::Instance::load_with(|_| std::ptr::null(), handle) }
}

fn dummy_device(handle: vk::Device) -> ash::Device {
    // SAFETY: dummy function pointers are never invoked when `from_raw` rejects invalid handles at entry.
    unsafe { ash::Device::load_with(|_| std::ptr::null(), handle) }
}

#[test]
fn options_default_and_builders_populate_expected_fields() {
    let default = VulkanDeviceOptions::default();
    assert_eq!(default.compute_queues, 1);
    assert_eq!(default.transfer_queues, 0);
    assert_eq!(default.buffer_table_capacity, DEFAULT_BUFFER_TABLE_CAPACITY);
    assert!(default.extra_instance_extensions.is_empty());
    assert!(default.extra_device_extensions.is_empty());
    assert!(default.application_name.is_none());
    assert!(default.validate().is_ok());

    let built = VulkanDeviceOptions::default()
        .with_compute_queues(3)
        .with_transfer_queues(2)
        .with_buffer_table_capacity(128)
        .with_instance_extension(CString::new("VK_EXT_debug_utils").unwrap())
        .with_device_extension(CString::new("VK_KHR_push_descriptor").unwrap())
        .with_application_name(CString::new("euhedral-test").unwrap());

    assert_eq!(built.compute_queues, 3);
    assert_eq!(built.transfer_queues, 2);
    assert_eq!(built.buffer_table_capacity, 128);
    assert_eq!(
        built.extra_instance_extensions,
        vec![CString::new("VK_EXT_debug_utils").unwrap()]
    );
    assert_eq!(
        built.extra_device_extensions,
        vec![CString::new("VK_KHR_push_descriptor").unwrap()]
    );
    assert_eq!(
        built.application_name,
        Some(CString::new("euhedral-test").unwrap())
    );
    assert!(built.validate().is_ok());
}

#[test]
fn options_reject_zero_compute_queues_with_rejected_value() {
    let err = VulkanDeviceOptions::default()
        .with_compute_queues(0)
        .validate()
        .unwrap_err();
    match err {
        VulkanError::Invalid(msg) => {
            assert!(msg.contains('0'), "message names rejected value: {msg}")
        }
        other => panic!("expected Invalid, got {other:?}"),
    }
}

#[test]
fn options_reject_zero_buffer_table_capacity_with_rejected_value() {
    let err = VulkanDeviceOptions::default()
        .with_buffer_table_capacity(0)
        .validate()
        .unwrap_err();
    match err {
        VulkanError::Invalid(msg) => {
            assert!(
                msg.contains("buffer_table_capacity") && msg.contains('0'),
                "message names rejected value: {msg}"
            )
        }
        other => panic!("expected Invalid, got {other:?}"),
    }
}

#[test]
fn memory_options_defaults_builders_and_validation() {
    let default = VulkanMemoryOptions::default();
    assert_eq!(default.slab_bytes, DEFAULT_SLAB_BYTES);
    assert_eq!(default.alignment, DEFAULT_ALIGNMENT);
    assert_eq!(default.max_cached_bytes, DEFAULT_MAX_CACHED_BYTES);
    assert!(default.validate().is_ok());

    let built = VulkanMemoryOptions::default()
        .with_slab_bytes(4 << 20)
        .with_alignment(512)
        .with_max_cached_bytes(16 << 20);
    assert_eq!(built.slab_bytes, 4 << 20);
    assert_eq!(built.alignment, 512);
    assert_eq!(built.max_cached_bytes, 16 << 20);
    assert!(built.validate().is_ok());

    // Zero cache cap is allowed (disables retention in pool).
    assert!(
        VulkanMemoryOptions::default()
            .with_max_cached_bytes(0)
            .validate()
            .is_ok()
    );

    // Zero slab_bytes rejected.
    let err = VulkanMemoryOptions::default()
        .with_slab_bytes(0)
        .validate()
        .unwrap_err();
    assert!(
        matches!(err, VulkanError::Invalid(ref m) if m.contains("slab_bytes") && m.contains('0'))
    );

    // Zero or non-power-of-two alignment rejected.
    for bad_align in [0u64, 3, 255, 300] {
        let err = VulkanMemoryOptions::default()
            .with_alignment(bad_align)
            .validate()
            .unwrap_err();
        assert!(
            matches!(err, VulkanError::Invalid(ref m) if m.contains("alignment") && m.contains(&bad_align.to_string())),
            "expected Invalid for alignment {bad_align}, got {err:?}"
        );
    }

    // slab_bytes < alignment rejected.
    let err = VulkanMemoryOptions::default()
        .with_slab_bytes(128)
        .with_alignment(256)
        .validate()
        .unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("128") && m.contains("256")));
}

#[test]
fn granted_bytes_handles_zero_non_power_of_two_slab_and_u64_max() {
    let opts = VulkanMemoryOptions::default()
        .with_slab_bytes(48 << 20)
        .with_alignment(256);
    assert!(opts.validate().is_ok());

    // Zero rounds up to alignment.
    assert_eq!(granted_bytes(&opts, 0), 256);
    assert_eq!(granted_bytes(&opts, 1), 256);
    assert_eq!(granted_bytes(&opts, 257), 512);

    // Largest power-of-two class <= 48 MiB is 32 MiB.
    assert_eq!(granted_bytes(&opts, 20 << 20), 32 << 20);
    assert_eq!(granted_bytes(&opts, 32 << 20), 32 << 20);

    // Above 32 MiB, next power-of-two (64 MiB) exceeds 48 MiB slab_bytes -> dedicated rounded to alignment.
    assert_eq!(granted_bytes(&opts, (32 << 20) + 1), (32 << 20) + 256);
    assert_eq!(granted_bytes(&opts, (40 << 20) + 17), (40 << 20) + 256);

    // Overflowing u64 saturates cleanly to u64::MAX without panicking.
    assert_eq!(granted_bytes(&opts, u64::MAX), u64::MAX);
    assert_eq!(granted_bytes(&opts, u64::MAX - 10), u64::MAX);
}

#[test]
fn staging_ring_options_defaults_builders_and_validation() {
    let default = StagingRingOptions::default();
    assert_eq!(default.chunk_bytes, DEFAULT_STAGING_CHUNK_BYTES);
    assert_eq!(default.chunk_count, DEFAULT_STAGING_CHUNK_COUNT);
    assert!(default.with_device_address);
    assert!(default.validate().is_ok());

    let built = StagingRingOptions::default()
        .with_chunk_bytes(4096)
        .with_chunk_count(8)
        .with_device_address(false);
    assert_eq!(built.chunk_bytes, 4096);
    assert_eq!(built.chunk_count, 8);
    assert!(!built.with_device_address);
    assert!(built.validate().is_ok());

    let err = StagingRingOptions::default()
        .with_chunk_bytes(0)
        .validate()
        .unwrap_err();
    assert!(
        matches!(err, VulkanError::Invalid(ref m) if m.contains("chunk_bytes") && m.contains('0'))
    );

    let err = StagingRingOptions::default()
        .with_chunk_count(0)
        .validate()
        .unwrap_err();
    assert!(
        matches!(err, VulkanError::Invalid(ref m) if m.contains("chunk_count") && m.contains('0'))
    );

    let err = StagingRingOptions::default()
        .with_chunk_bytes(u64::MAX / 2)
        .with_chunk_count(4)
        .validate()
        .unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(_)));

    let err = StagingRingOptions::default()
        .with_chunk_bytes(u64::MAX)
        .with_chunk_count(1)
        .validate()
        .unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(_)));
}

#[test]
fn find_memory_type_prefers_preferred_flags_and_falls_back_to_required() {
    let props = sample_properties(vec![
        VulkanMemoryType {
            index: 0,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::HOST_VISIBLE,
        },
        VulkanMemoryType {
            index: 1,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::HOST_VISIBLE
                | vk::MemoryPropertyFlags::HOST_COHERENT,
        },
        VulkanMemoryType {
            index: 2,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::HOST_VISIBLE
                | vk::MemoryPropertyFlags::HOST_COHERENT
                | vk::MemoryPropertyFlags::HOST_CACHED,
        },
        VulkanMemoryType {
            index: 3,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::DEVICE_LOCAL,
        },
    ]);

    // Full match on required + preferred chooses index 2 over 0 and 1.
    assert_eq!(
        props.find_memory_type(
            0b1111,
            vk::MemoryPropertyFlags::HOST_VISIBLE,
            vk::MemoryPropertyFlags::HOST_COHERENT | vk::MemoryPropertyFlags::HOST_CACHED,
        ),
        Some(2)
    );

    // Masking out index 2 falls back to index 1 (matches more preferred flags than index 0).
    assert_eq!(
        props.find_memory_type(
            0b0011,
            vk::MemoryPropertyFlags::HOST_VISIBLE,
            vk::MemoryPropertyFlags::HOST_COHERENT | vk::MemoryPropertyFlags::HOST_CACHED,
        ),
        Some(1)
    );

    // Masking out indices 1 and 2 falls back to index 0 (required only).
    assert_eq!(
        props.find_memory_type(
            0b0001,
            vk::MemoryPropertyFlags::HOST_VISIBLE,
            vk::MemoryPropertyFlags::HOST_CACHED,
        ),
        Some(0)
    );

    // Type bits exclude the only DEVICE_LOCAL memory type (index 3) -> None.
    assert_eq!(
        props.find_memory_type(
            0b0111,
            vk::MemoryPropertyFlags::DEVICE_LOCAL,
            vk::MemoryPropertyFlags::empty(),
        ),
        None
    );

    // Zero type_bits always yields None.
    assert_eq!(
        props.find_memory_type(
            0,
            vk::MemoryPropertyFlags::empty(),
            vk::MemoryPropertyFlags::empty(),
        ),
        None
    );
}

#[test]
fn find_memory_type_breaks_ties_by_lowest_index_even_when_unsorted() {
    let unsorted = sample_properties(vec![
        VulkanMemoryType {
            index: 5,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::HOST_VISIBLE
                | vk::MemoryPropertyFlags::HOST_COHERENT,
        },
        VulkanMemoryType {
            index: 2,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::HOST_VISIBLE
                | vk::MemoryPropertyFlags::HOST_COHERENT,
        },
        VulkanMemoryType {
            index: 4,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::DEVICE_LOCAL,
        },
        VulkanMemoryType {
            index: 1,
            heap_index: 0,
            property_flags: vk::MemoryPropertyFlags::DEVICE_LOCAL,
        },
    ]);

    // Full match tie: index 2 beats index 5 even though index 5 appears first.
    assert_eq!(
        unsorted.find_memory_type(
            u32::MAX,
            vk::MemoryPropertyFlags::HOST_VISIBLE,
            vk::MemoryPropertyFlags::HOST_COHERENT,
        ),
        Some(2)
    );
    // Partial/required-only tie: index 1 beats index 4 even though index 4 appears first.
    assert_eq!(
        unsorted.find_memory_type(
            u32::MAX,
            vk::MemoryPropertyFlags::DEVICE_LOCAL,
            vk::MemoryPropertyFlags::HOST_VISIBLE,
        ),
        Some(1)
    );
}

#[test]
fn find_memory_type_ignores_indices_above_31_without_overflow() {
    let props = sample_properties(vec![VulkanMemoryType {
        index: 32,
        heap_index: 0,
        property_flags: vk::MemoryPropertyFlags::DEVICE_LOCAL,
    }]);
    assert_eq!(
        props.find_memory_type(
            u32::MAX,
            vk::MemoryPropertyFlags::DEVICE_LOCAL,
            vk::MemoryPropertyFlags::empty(),
        ),
        None
    );
}

#[test]
fn select_queue_families_prefers_dedicated_compute_and_dedicated_transfer() {
    let families = vec![
        VulkanQueueFamily {
            family_index: 0,
            queue_count: 16,
            flags: vk::QueueFlags::GRAPHICS | vk::QueueFlags::COMPUTE | vk::QueueFlags::TRANSFER,
            timestamp_valid_bits: 64,
        },
        VulkanQueueFamily {
            family_index: 1,
            queue_count: 2,
            flags: vk::QueueFlags::TRANSFER,
            timestamp_valid_bits: 64,
        },
        VulkanQueueFamily {
            family_index: 2,
            queue_count: 8,
            flags: vk::QueueFlags::COMPUTE | vk::QueueFlags::TRANSFER,
            timestamp_valid_bits: 64,
        },
    ];

    let default_sel = select_queue_families(&families, &VulkanDeviceOptions::default()).unwrap();
    assert_eq!(
        default_sel,
        VulkanQueueSelection {
            compute_family: 2,
            compute_count: 1,
            transfer_family: None,
            transfer_count: 0,
        }
    );

    let both = select_queue_families(
        &families,
        &VulkanDeviceOptions::default()
            .with_compute_queues(12)
            .with_transfer_queues(4),
    )
    .unwrap();
    assert_eq!(
        both,
        VulkanQueueSelection {
            compute_family: 2,
            compute_count: 8,
            transfer_family: Some(1),
            transfer_count: 2,
        }
    );
}

#[test]
fn select_queue_families_handles_single_family_and_missing_compute() {
    let single_multi = vec![VulkanQueueFamily {
        family_index: 0,
        queue_count: 4,
        flags: vk::QueueFlags::GRAPHICS | vk::QueueFlags::COMPUTE | vk::QueueFlags::TRANSFER,
        timestamp_valid_bits: 64,
    }];
    let sel = select_queue_families(
        &single_multi,
        &VulkanDeviceOptions::default()
            .with_compute_queues(2)
            .with_transfer_queues(3),
    )
    .unwrap();
    assert_eq!(
        sel,
        VulkanQueueSelection {
            compute_family: 0,
            compute_count: 2,
            transfer_family: Some(0),
            transfer_count: 2,
        }
    );

    // Single family with a single queue leaves no distinct transfer queue.
    let single_one = vec![VulkanQueueFamily {
        family_index: 0,
        queue_count: 1,
        flags: vk::QueueFlags::GRAPHICS | vk::QueueFlags::COMPUTE | vk::QueueFlags::TRANSFER,
        timestamp_valid_bits: 64,
    }];
    let sel_one = select_queue_families(
        &single_one,
        &VulkanDeviceOptions::default()
            .with_compute_queues(1)
            .with_transfer_queues(1),
    )
    .unwrap();
    assert_eq!(
        sel_one,
        VulkanQueueSelection {
            compute_family: 0,
            compute_count: 1,
            transfer_family: None,
            transfer_count: 0,
        }
    );

    // Transfer-only families fail cleanly with Unsupported.
    let no_compute = vec![VulkanQueueFamily {
        family_index: 0,
        queue_count: 2,
        flags: vk::QueueFlags::TRANSFER,
        timestamp_valid_bits: 64,
    }];
    assert!(matches!(
        select_queue_families(&no_compute, &VulkanDeviceOptions::default()),
        Err(VulkanError::Unsupported(_))
    ));
}

#[test]
fn validate_raw_queue_families_rejects_out_of_range_wrong_flags_and_overflow() {
    let families = vec![
        VulkanQueueFamily {
            family_index: 0,
            queue_count: 4,
            flags: vk::QueueFlags::GRAPHICS | vk::QueueFlags::COMPUTE | vk::QueueFlags::TRANSFER,
            timestamp_valid_bits: 64,
        },
        VulkanQueueFamily {
            family_index: 1,
            queue_count: 2,
            flags: vk::QueueFlags::TRANSFER,
            timestamp_valid_bits: 64,
        },
        VulkanQueueFamily {
            family_index: 2,
            queue_count: 1,
            flags: vk::QueueFlags::SPARSE_BINDING,
            timestamp_valid_bits: 0,
        },
    ];

    // Valid separate and valid shared families succeed.
    assert!(validate_raw_queue_families(&families, 0, 2, Some(1), 2).is_ok());
    assert!(validate_raw_queue_families(&families, 0, 2, Some(0), 2).is_ok());
    assert!(validate_raw_queue_families(&families, 0, 4, None, 0).is_ok());

    // Out-of-range compute family.
    let err = validate_raw_queue_families(&families, 9, 1, None, 0).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains('9')));

    // Compute family without COMPUTE flag.
    let err = validate_raw_queue_families(&families, 1, 1, None, 0).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("COMPUTE")));

    // Compute queue count exceeds family queue_count.
    let err = validate_raw_queue_families(&families, 0, 5, None, 0).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains('5') && m.contains('4')));

    // Out-of-range transfer family.
    let err = validate_raw_queue_families(&families, 0, 1, Some(7), 1).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains('7')));

    // Transfer family without TRANSFER/COMPUTE/GRAPHICS flag.
    let err = validate_raw_queue_families(&families, 0, 1, Some(2), 1).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("TRANSFER")));

    // Transfer queue count exceeds family queue_count.
    let err = validate_raw_queue_families(&families, 0, 1, Some(1), 3).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains('3') && m.contains('2')));

    // Combined shared compute + transfer queues exceed shared family queue_count.
    let err = validate_raw_queue_families(&families, 0, 3, Some(0), 2).unwrap_err();
    assert!(
        matches!(err, VulkanError::Invalid(ref m) if m.contains('3') && m.contains('2') && m.contains('4'))
    );
}

#[test]
fn from_raw_rejects_null_handles_before_calling_vulkan() {
    use vk::Handle;

    let fake_instance = vk::Instance::from_raw(1);
    let fake_device = vk::Device::from_raw(1);
    let fake_pdev = vk::PhysicalDevice::from_raw(1);
    let fake_queue = vk::Queue::from_raw(1);

    // Null VkInstance rejected before any Vulkan API call.
    let raw_null_inst = VulkanRawDevice {
        entry: dummy_entry(),
        instance: dummy_instance(vk::Instance::null()),
        physical_device: fake_pdev,
        device: dummy_device(fake_device),
        compute_family: 0,
        compute_queues: vec![fake_queue],
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: VulkanFeatureSupport::default(),
        buffer_table_capacity: None,
    };
    // SAFETY: `from_raw` checks null handles before invoking any Vulkan function.
    let err = unsafe { VulkanDevice::from_raw(raw_null_inst) }.unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("instance")));

    // Null VkDevice rejected before any Vulkan API call.
    let raw_null_dev = VulkanRawDevice {
        entry: dummy_entry(),
        instance: dummy_instance(fake_instance),
        physical_device: fake_pdev,
        device: dummy_device(vk::Device::null()),
        compute_family: 0,
        compute_queues: vec![fake_queue],
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: VulkanFeatureSupport::default(),
        buffer_table_capacity: None,
    };
    // SAFETY: `from_raw` checks null handles before invoking any Vulkan function.
    let err = unsafe { VulkanDevice::from_raw(raw_null_dev) }.unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("device")));

    // Null VkPhysicalDevice rejected before any Vulkan API call.
    let raw_null_pdev = VulkanRawDevice {
        entry: dummy_entry(),
        instance: dummy_instance(fake_instance),
        physical_device: vk::PhysicalDevice::null(),
        device: dummy_device(fake_device),
        compute_family: 0,
        compute_queues: vec![fake_queue],
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: VulkanFeatureSupport::default(),
        buffer_table_capacity: None,
    };
    // SAFETY: `from_raw` checks null handles before invoking any Vulkan function.
    let err = unsafe { VulkanDevice::from_raw(raw_null_pdev) }.unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("physical_device")));

    // Null VkQueue inside compute_queues rejected before any Vulkan API call.
    let raw_null_queue = VulkanRawDevice {
        entry: dummy_entry(),
        instance: dummy_instance(fake_instance),
        physical_device: fake_pdev,
        device: dummy_device(fake_device),
        compute_family: 0,
        compute_queues: vec![vk::Queue::null()],
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: VulkanFeatureSupport::default(),
        buffer_table_capacity: None,
    };
    // SAFETY: `from_raw` checks null handles before invoking any Vulkan function.
    let err = unsafe { VulkanDevice::from_raw(raw_null_queue) }.unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("compute_queues[0]")));

    // Zero buffer_table_capacity rejected before any Vulkan API call.
    let raw_zero_cap = VulkanRawDevice {
        entry: dummy_entry(),
        instance: dummy_instance(fake_instance),
        physical_device: fake_pdev,
        device: dummy_device(fake_device),
        compute_family: 0,
        compute_queues: vec![fake_queue],
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: VulkanFeatureSupport::default(),
        buffer_table_capacity: Some(0),
    };
    // SAFETY: `from_raw` validates buffer_table_capacity before invoking any Vulkan function.
    let err = unsafe { VulkanDevice::from_raw(raw_zero_cap) }.unwrap_err();
    assert!(
        matches!(err, VulkanError::Invalid(ref m) if m.contains("buffer_table_capacity") && m.contains('0'))
    );
}

#[test]
fn vulkan_error_display_classify_and_is_device_lost() {
    let lost = classify("vkQueueSubmit2", vk::Result::ERROR_DEVICE_LOST);
    assert_eq!(
        lost,
        VulkanError::Call {
            call: "vkQueueSubmit2",
            code: vk::Result::ERROR_DEVICE_LOST,
        }
    );
    assert!(lost.is_device_lost());
    assert!(lost.to_string().contains("vkQueueSubmit2"));
    assert!(lost.to_string().contains("ERROR_DEVICE_LOST"));

    let oom = VulkanError::classify("vkAllocateMemory", vk::Result::ERROR_OUT_OF_DEVICE_MEMORY);
    assert!(!oom.is_device_lost());
    assert!(oom.to_string().contains("vkAllocateMemory"));

    let load = VulkanError::Load("libvulkan.so.1 missing".into());
    assert!(!load.is_device_lost());
    assert!(load.to_string().contains("libvulkan.so.1 missing"));

    let no_dev = VulkanError::NoDevice {
        ordinal: 3,
        count: 1,
    };
    assert!(!no_dev.is_device_lost());
    assert!(no_dev.to_string().contains("3"));
    assert!(no_dev.to_string().contains("1"));

    let unsupported = VulkanError::Unsupported("missing timelineSemaphore".into());
    assert!(!unsupported.is_device_lost());
    assert!(unsupported.to_string().contains("timelineSemaphore"));

    let invalid = VulkanError::Invalid("compute_queues must be >= 1, got 0".into());
    assert!(!invalid.is_device_lost());
    assert!(invalid.to_string().contains("compute_queues"));
}
