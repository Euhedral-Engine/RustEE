use std::ffi::CString;

use ash::vk;

use super::*;
use crate::vulkan::{VulkanDevice, VulkanError, classify};

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<VulkanDevice>();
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
        memory_types,
        memory_heaps: vec![VulkanMemoryHeap {
            index: 0,
            size: 1 << 30,
            flags: vk::MemoryHeapFlags::DEVICE_LOCAL,
        }],
        features: VulkanFeatureSupport::default(),
    }
}

#[test]
fn options_default_and_builders_populate_expected_fields() {
    let default = VulkanDeviceOptions::default();
    assert_eq!(default.compute_queues, 1);
    assert_eq!(default.transfer_queues, 0);
    assert!(default.extra_instance_extensions.is_empty());
    assert!(default.extra_device_extensions.is_empty());
    assert!(default.application_name.is_none());
    assert!(default.validate().is_ok());

    let built = VulkanDeviceOptions::default()
        .with_compute_queues(3)
        .with_transfer_queues(2)
        .with_instance_extension(CString::new("VK_EXT_debug_utils").unwrap())
        .with_device_extension(CString::new("VK_KHR_push_descriptor").unwrap())
        .with_application_name(CString::new("euhedral-test").unwrap());

    assert_eq!(built.compute_queues, 3);
    assert_eq!(built.transfer_queues, 2);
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
        QueueSelection {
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
        QueueSelection {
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
        QueueSelection {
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
        QueueSelection {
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
