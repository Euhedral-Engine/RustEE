//! Live-device integration tests for Vulkan buffer tables, slab allocators, staging rings, and
//! CUDA VMM external memory interop (skipped, passing, when no Vulkan 1.2+ device is present
//! unless `EUHEDRAL_VULKAN_REQUIRED` is set).
#![cfg(feature = "vulkan")]

use std::env;
use std::sync::Arc;

use euhedral_memory::vulkan::{
    StagingRing, StagingRingOptions, VulkanDevice, VulkanDeviceMemory, VulkanDeviceOptions,
    VulkanError, VulkanMemoryOptions, VulkanPinnedHost, vk,
};
use euhedral_memory::{
    Allocation, Backend, HostAllocation, IoMemory, LocationId, LocationKind, LocationSpec,
    OwnerSpec, Planner, Priority, Scope,
};

fn skip_vulkan(reason: &str) {
    eprintln!("DEVICE-TEST-SKIPPED: {reason}");
    assert!(
        env::var_os("EUHEDRAL_VULKAN_REQUIRED").is_none(),
        "EUHEDRAL_VULKAN_REQUIRED is set and the test would have skipped: {reason}"
    );
}

fn open_vulkan_device() -> Option<Arc<VulkanDevice>> {
    match VulkanDevice::open(0, &VulkanDeviceOptions::default()) {
        Ok(device) => Some(device),
        Err(VulkanError::Load(reason)) => {
            skip_vulkan(&format!("no Vulkan loader ({reason})"));
            None
        }
        Err(VulkanError::NoDevice { count: 0, .. }) => {
            skip_vulkan("no Vulkan physical devices found");
            None
        }
        Err(VulkanError::Call {
            call: "vkCreateInstance",
            code: vk::Result::ERROR_INCOMPATIBLE_DRIVER,
        }) => {
            skip_vulkan("Vulkan loader has no compatible ICD (VK_ERROR_INCOMPATIBLE_DRIVER)");
            None
        }
        Err(VulkanError::Call {
            call: "vkEnumeratePhysicalDevices",
            code: vk::Result::ERROR_INITIALIZATION_FAILED,
        }) => {
            skip_vulkan("Vulkan physical device enumeration failed (no ICD)");
            None
        }
        Err(VulkanError::Unsupported(reason)) => {
            skip_vulkan(&format!("Vulkan 1.2+ baseline unsupported ({reason})"));
            None
        }
        Err(err) => panic!("unexpected VulkanDevice::open failure: {err}"),
    }
}

#[test]
fn device_memory_planner_buffer_table_reuse_dedicated_trim_and_drop() {
    let Some(dev) = open_vulkan_device() else {
        return;
    };

    let planner = Planner::new([LocationSpec {
        kind: LocationKind::Device { ordinal: 0 },
        capacity: 64 << 20,
        reserve: 0,
    }]);
    let loc = planner
        .location(LocationKind::Device { ordinal: 0 })
        .unwrap();
    let owner = planner.open_owner(OwnerSpec::new("vk-dev", Priority(100), Scope::Plan(1)));

    let opts = VulkanMemoryOptions::default()
        .with_slab_bytes(2 << 20)
        .with_alignment(256)
        .with_max_cached_bytes(8 << 20);
    let backend = VulkanDeviceMemory::new(Arc::clone(&dev), loc, opts).unwrap();
    assert!(!backend.free_blocks());
    assert_eq!(backend.location(), loc);
    assert_eq!(backend.options(), &opts);
    assert_eq!(backend.slab_count(), 0);
    assert_eq!(backend.cached_bytes(), 0);
    assert!(Arc::ptr_eq(backend.device(), &dev));

    // Claim via Planner, allocate, wrap in Allocation, and verify BufferTable resolution.
    let granted = backend.granted(1000);
    assert_eq!(granted, 1024);
    let claim = planner.claim(owner, loc, granted, "buf0").unwrap();
    let block = backend.alloc(1000).unwrap();
    assert_ne!(block.addr, 0);
    assert_eq!(block.addr % opts.alignment, 0);
    assert_eq!(block.bytes, granted);
    assert_eq!(backend.slab_count(), 1);
    let alloc = Allocation::new(block, claim);

    let region = dev
        .device_buffers()
        .lookup(alloc.block.addr, alloc.block.bytes)
        .expect("slab registered in device_buffers");
    assert_ne!(region.buffer, vk::Buffer::null());
    assert!(region.remaining >= alloc.block.bytes);

    let sub = dev
        .device_buffers()
        .lookup(alloc.block.addr + 128, 256)
        .expect("sub-range resolves within slab");
    assert_eq!(sub.buffer, region.buffer);
    assert_eq!(sub.offset, region.offset + 128);
    assert_eq!(sub.remaining, region.remaining - 128);

    let first_addr = alloc.block.addr;
    // SAFETY: `alloc` came from `backend` and was never submitted to the GPU.
    unsafe { alloc.free_now(&backend) };
    assert_eq!(backend.cached_bytes(), 1024);
    assert!(planner.end_owner(owner).is_clean());

    // Steady-state reuse through SizeClassPool returns the exact cached address.
    let reused = backend.alloc(700).unwrap();
    assert_eq!(reused.addr, first_addr);
    assert_eq!(reused.bytes, 1024);
    assert_eq!(backend.cached_bytes(), 0);
    assert_eq!(backend.slab_count(), 1);
    // SAFETY: unused block.
    unsafe { backend.free(reused) };
    assert_eq!(backend.cached_bytes(), 1024);

    // Oversized request (> slab_bytes) allocates a dedicated slab and destroys it on free.
    let big_req = (3 << 20) + 17;
    let big_granted = backend.granted(big_req);
    assert_eq!(big_granted, (3 << 20) + 256);
    let big = backend.alloc(big_req).unwrap();
    assert_eq!(big.bytes, big_granted);
    assert_eq!(backend.slab_count(), 2);
    let big_region = dev
        .device_buffers()
        .lookup(big.addr, big.bytes)
        .expect("dedicated slab registered");
    assert_ne!(big_region.buffer, region.buffer);

    // SAFETY: unused dedicated block.
    unsafe { backend.free(big) };
    assert_eq!(backend.slab_count(), 1);
    assert_eq!(dev.device_buffers().lookup(big.addr, 256), None);

    // Trimming destroys the now-idle pooled slab and unregisters it.
    backend.trim();
    assert_eq!(backend.slab_count(), 0);
    assert_eq!(backend.cached_bytes(), 0);
    assert_eq!(dev.device_buffers().lookup(first_addr, 256), None);

    // Allocate again and drop backend to verify Drop cleans up and unregisters all slabs.
    let final_block = backend.alloc(512).unwrap();
    assert_eq!(backend.slab_count(), 1);
    // SAFETY: unused block.
    unsafe { backend.free(final_block) };
    drop(backend);
    assert!(dev.device_buffers().is_empty());
}

#[test]
fn device_memory_trim_preserves_live_slab_and_zero_cache_reuses_overflow() {
    let Some(dev) = open_vulkan_device() else {
        return;
    };

    // Two slabs: one stays partially live, the other becomes completely idle.
    let opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256)
        .with_max_cached_bytes(4 << 20);
    let backend = VulkanDeviceMemory::new(Arc::clone(&dev), LocationId(0), opts).unwrap();

    let live_a = backend.alloc(512 << 10).unwrap();
    let freed_a = backend.alloc(512 << 10).unwrap();
    assert_eq!(backend.slab_count(), 1);

    // Third 512 KiB allocation forces a second 1 MiB slab.
    let freed_b = backend.alloc(512 << 10).unwrap();
    assert_eq!(backend.slab_count(), 2);

    // Free one block on slab 0 and the only block on slab 1.
    // SAFETY: unused blocks.
    unsafe {
        backend.free(freed_a);
        backend.free(freed_b);
    }

    // trim() must destroy idle slab 1 while keeping live slab 0 and its BufferTable entry intact.
    backend.trim();
    assert_eq!(backend.slab_count(), 1);
    assert!(
        dev.device_buffers()
            .lookup(live_a.addr, live_a.bytes)
            .is_some()
    );
    assert_eq!(dev.device_buffers().lookup(freed_b.addr, 256), None);
    // Freed block on the preserved slab remains reusable.
    let reused_a = backend.alloc(512 << 10).unwrap();
    assert_eq!(reused_a.addr, freed_a.addr);
    assert_eq!(backend.slab_count(), 1);
    // SAFETY: unused blocks.
    unsafe {
        backend.free(live_a);
        backend.free(reused_a);
    }
    backend.trim();
    assert_eq!(backend.slab_count(), 0);
    drop(backend);

    // max_cached_bytes == 0 routes freed blocks through cold overflow reuse without slab growth.
    let zero_cache_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256)
        .with_max_cached_bytes(0);
    let zero_cache =
        VulkanDeviceMemory::new(Arc::clone(&dev), LocationId(0), zero_cache_opts).unwrap();

    let first = zero_cache.alloc(512 << 10).unwrap();
    let first_addr = first.addr;
    assert_eq!(zero_cache.slab_count(), 1);
    // SAFETY: unused block.
    unsafe { zero_cache.free(first) };
    assert_eq!(zero_cache.cached_bytes(), 0);

    for _ in 0..8 {
        let next = zero_cache.alloc(512 << 10).unwrap();
        assert_eq!(next.addr, first_addr);
        assert_eq!(zero_cache.slab_count(), 1);
        // SAFETY: unused block.
        unsafe { zero_cache.free(next) };
        assert_eq!(zero_cache.cached_bytes(), 0);
    }

    zero_cache.trim();
    assert_eq!(zero_cache.slab_count(), 0);
    assert!(dev.device_buffers().is_empty());
}

#[test]
fn pinned_host_host_allocation_cpu_rw_buffer_table_reuse_and_drop() {
    let Some(dev) = open_vulkan_device() else {
        return;
    };

    let planner = Planner::new([LocationSpec {
        kind: LocationKind::HostPinned,
        capacity: 32 << 20,
        reserve: 0,
    }]);
    let loc = planner.location(LocationKind::HostPinned).unwrap();
    let owner = planner.open_owner(OwnerSpec::new("vk-host", Priority(100), Scope::Plan(1)));

    let opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256)
        .with_max_cached_bytes(4 << 20);
    let backend = VulkanPinnedHost::new(Arc::clone(&dev), loc, opts).unwrap();
    assert!(!backend.free_blocks());
    assert_eq!(backend.location(), loc);
    assert_eq!(backend.options(), &opts);
    assert!(Arc::ptr_eq(backend.device(), &dev));

    let granted = backend.granted(4096);
    assert_eq!(granted, 4096);
    let claim = planner.claim(owner, loc, granted, "host0").unwrap();
    let block = backend.alloc(4096).unwrap();
    assert_ne!(block.addr, 0);
    assert_eq!(block.bytes, 4096);
    assert_eq!(backend.slab_count(), 1);

    let host_region = dev
        .host_buffers()
        .lookup(block.addr, block.bytes)
        .expect("host slab registered in host_buffers");
    assert_ne!(host_region.buffer, vk::Buffer::null());
    assert!(host_region.remaining >= 4096);

    let alloc = Allocation::new(block, claim);
    // SAFETY: `VulkanPinnedHost` returns persistently mapped, host-coherent memory exclusively owned by `alloc`.
    let mut host_alloc = unsafe { HostAllocation::from_allocation(alloc, 4096) }.unwrap();
    assert_eq!(IoMemory::len(&host_alloc), 4096);
    assert_eq!(IoMemory::as_mut_ptr(&mut host_alloc) as u64, block.addr);

    for (i, byte) in host_alloc.as_mut_slice().iter_mut().enumerate() {
        *byte = (i as u8).wrapping_mul(31).wrapping_add(7);
    }
    for (i, &byte) in host_alloc.as_slice().iter().enumerate() {
        assert_eq!(byte, (i as u8).wrapping_mul(31).wrapping_add(7));
    }

    let first_addr = host_alloc.address();
    let inner = host_alloc.into_inner();
    // SAFETY: `inner` is unused and no `HostAllocation` borrow remains.
    unsafe { inner.free_now(&backend) };
    assert_eq!(backend.cached_bytes(), 4096);
    assert!(planner.end_owner(owner).is_clean());

    // SizeClassPool reuses the same mapped block without creating another slab.
    let reused = backend.alloc(3000).unwrap();
    assert_eq!(reused.addr, first_addr);
    assert_eq!(reused.bytes, 4096);
    assert_eq!(backend.slab_count(), 1);
    assert_eq!(backend.cached_bytes(), 0);
    // SAFETY: unused block.
    unsafe { backend.free(reused) };

    drop(backend);
    assert!(dev.host_buffers().is_empty());
}

#[test]
fn staging_ring_acquire_exhaustion_release_now_retire_and_timeline_semaphore_reclaim() {
    let Some(dev) = open_vulkan_device() else {
        return;
    };

    let opts = StagingRingOptions::default()
        .with_chunk_bytes(4096)
        .with_chunk_count(3)
        .with_device_address(true);
    let mut ring = StagingRing::new(Arc::clone(&dev), opts).unwrap();
    assert_eq!(ring.chunk_bytes(), 4096);
    assert_eq!(ring.chunk_count(), 3);
    assert_eq!(ring.free_chunks(), 3);
    assert_eq!(ring.in_flight_chunks(), 0);
    assert_ne!(ring.raw_buffer(), vk::Buffer::null());
    let base_bda = ring.device_addr().expect("device address enabled");
    assert_ne!(base_bda, 0);
    assert!(format!("{ring:?}").contains("StagingRing"));

    // Acquire all 3 chunks and verify disjoint offsets, device addresses, and CPU read/write.
    let mut c0 = ring.try_acquire().expect("chunk 0");
    let mut c1 = ring.try_acquire().expect("chunk 1");
    let mut c2 = ring.try_acquire().expect("chunk 2");
    assert_eq!(ring.free_chunks(), 0);
    assert!(
        ring.try_acquire().is_none(),
        "exhausted ring refuses without blocking"
    );

    assert_eq!(c0.chunk_index(), 0);
    assert_eq!(c1.chunk_index(), 1);
    assert_eq!(c2.chunk_index(), 2);
    assert_eq!(c0.offset(), 0);
    assert_eq!(c1.offset(), 4096);
    assert_eq!(c2.offset(), 8192);
    assert_eq!(c0.device_addr(), Some(base_bda));
    assert_eq!(c1.device_addr(), Some(base_bda + 4096));
    assert_eq!(c2.device_addr(), Some(base_bda + 8192));
    assert_eq!(c0.len(), 4096);
    assert!(!c0.is_empty());

    c0.as_mut_slice().fill(0x11);
    c1.as_mut_slice().fill(0x22);
    c2.as_mut_slice().fill(0x33);
    assert!(c0.as_slice().iter().all(|&b| b == 0x11));
    assert!(c1.as_slice().iter().all(|&b| b == 0x22));
    assert!(c2.as_slice().iter().all(|&b| b == 0x33));

    // release_now immediately returns an unused chunk to the free queue.
    ring.release_now(c2).unwrap();
    assert_eq!(ring.free_chunks(), 1);
    assert_eq!(ring.in_flight_chunks(), 0);
    let c2_again = ring.try_acquire().expect("re-acquired chunk");
    assert_eq!(c2_again.chunk_index(), 2);
    assert_eq!(ring.free_chunks(), 0);

    // Retire chunks at monotonically non-decreasing sequences.
    ring.release_on_retire(10, c0).unwrap();
    // Non-monotonic sequence is refused untouched without mutating ring state.
    let (c1, err) = ring.release_on_retire(5, c1).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains('5') && m.contains("10")));
    assert_eq!(ring.in_flight_chunks(), 1);
    assert_eq!(ring.free_chunks(), 0);

    ring.release_on_retire(20, c1).unwrap();
    ring.release_on_retire(20, c2_again).unwrap();
    assert_eq!(ring.free_chunks(), 0);
    assert_eq!(ring.in_flight_chunks(), 3);
    assert!(ring.try_acquire().is_none());

    // Direct seq reclamation.
    assert_eq!(ring.reclaim(9), 0);
    assert_eq!(ring.reclaim(10), 1);
    assert_eq!(ring.free_chunks(), 1);
    assert_eq!(ring.in_flight_chunks(), 2);

    // Null semaphore rejected cleanly.
    // SAFETY: null semaphore is explicitly validated and refused before calling Vulkan.
    let null_res = unsafe { ring.reclaim_from_semaphore(vk::Semaphore::null()) };
    assert!(matches!(null_res, Err(VulkanError::Invalid(_))));

    // Real Vulkan timeline semaphore reclamation driven deterministically via vkSignalSemaphore.
    struct SemGuard {
        dev: Arc<VulkanDevice>,
        sem: vk::Semaphore,
    }
    impl Drop for SemGuard {
        fn drop(&mut self) {
            // SAFETY: `sem` belongs to `dev` and no GPU work references it.
            unsafe { self.dev.raw_device().destroy_semaphore(self.sem, None) };
        }
    }

    let mut type_info = vk::SemaphoreTypeCreateInfo::default()
        .semaphore_type(vk::SemaphoreType::TIMELINE)
        .initial_value(15);
    let create_info = vk::SemaphoreCreateInfo::default().push_next(&mut type_info);
    // SAFETY: `dev` is live with `timelineSemaphore` enabled.
    let sem = unsafe { dev.raw_device().create_semaphore(&create_info, None) }.unwrap();
    let _sem_guard = SemGuard {
        dev: Arc::clone(&dev),
        sem,
    };

    // Counter is 15 < 20, so nothing is reclaimed yet.
    // SAFETY: `sem` is a live timeline semaphore belonging to `dev`.
    assert_eq!(unsafe { ring.reclaim_from_semaphore(sem) }.unwrap(), 0);
    assert_eq!(ring.in_flight_chunks(), 2);

    // Advance the timeline semaphore deterministically from the host to 20.
    let signal_info = vk::SemaphoreSignalInfo::default().semaphore(sem).value(20);
    // SAFETY: `sem` is a live timeline semaphore and 20 > 15.
    unsafe { dev.raw_device().signal_semaphore(&signal_info) }.unwrap();

    // SAFETY: `sem` is a live timeline semaphore belonging to `dev`.
    assert_eq!(unsafe { ring.reclaim_from_semaphore(sem) }.unwrap(), 2);
    assert_eq!(ring.free_chunks(), 3);
    assert_eq!(ring.in_flight_chunks(), 0);

    // Once in_flight drains, last_retire_seq resets so a lower timeline sequence is accepted.
    let c_fresh = ring.try_acquire().expect("chunk after drain");
    ring.release_on_retire(1, c_fresh).unwrap();
    assert_eq!(ring.reclaim(1), 1);
}

#[test]
fn staging_ring_refuses_foreign_chunks_and_survives_drop_while_chunk_is_held() {
    let Some(dev) = open_vulkan_device() else {
        return;
    };

    let opts = StagingRingOptions::default()
        .with_chunk_bytes(4096)
        .with_chunk_count(2)
        .with_device_address(false);
    let mut ring_a = StagingRing::new(Arc::clone(&dev), opts).unwrap();
    let mut ring_b = StagingRing::new(Arc::clone(&dev), opts).unwrap();

    let mut chunk_a = ring_a.try_acquire().expect("chunk from ring_a");
    chunk_a.as_mut_slice().fill(0x5A);

    // ring_b refuses chunk_a on both release_now and release_on_retire, returning it untouched.
    let (chunk_a, err) = ring_b.release_now(chunk_a).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(_)));
    assert_eq!(ring_b.free_chunks(), 2);
    assert_eq!(ring_a.free_chunks(), 1);

    let (mut chunk_a, err) = ring_b.release_on_retire(1, chunk_a).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(_)));
    assert_eq!(ring_b.in_flight_chunks(), 0);
    assert_eq!(ring_b.free_chunks(), 2);

    // Dropping ring_a while chunk_a is still held keeps the mapping alive for safe CPU R/W.
    drop(ring_a);
    assert!(chunk_a.as_slice().iter().all(|&b| b == 0x5A));
    chunk_a.as_mut_slice().fill(0xA5);
    assert!(chunk_a.as_slice().iter().all(|&b| b == 0xA5));
    drop(chunk_a);
}

#[cfg(all(feature = "cuda", feature = "vulkan"))]
#[test]
fn cuda_vmm_exports_into_vulkan_external_memory() {
    use euhedral_memory::cuda::{Device as CudaDevice, Driver as CudaDriver, Vmm};
    use euhedral_memory::vulkan::{BufferRegion, import_external_memory};

    fn skip_cuda(reason: &str) {
        eprintln!("DEVICE-TEST-SKIPPED: {reason}");
        assert!(
            env::var_os("EUHEDRAL_DEVICE_REQUIRED").is_none(),
            "EUHEDRAL_DEVICE_REQUIRED is set and the test would have skipped: {reason}"
        );
    }

    let Some(vk_dev) = open_vulkan_device() else {
        return;
    };

    #[cfg(unix)]
    let has_ext = vk_dev.properties().features.external_memory_fd;
    #[cfg(windows)]
    let has_ext = vk_dev.properties().features.external_memory_win32;
    if !has_ext {
        skip_vulkan("Vulkan device lacks platform external memory extension");
        return;
    }

    let driver = match CudaDriver::load() {
        Ok(driver) => driver,
        Err(err) => {
            skip_cuda(&format!("no CUDA driver ({err})"));
            return;
        }
    };
    let cuda_dev = match CudaDevice::open(driver, 0) {
        Ok(dev) => dev,
        Err(err) => {
            skip_cuda(&format!("no CUDA device ({err:?})"));
            return;
        }
    };

    let vmm = Vmm::new(cuda_dev, LocationId(0), true).unwrap();
    let block = vmm.alloc_vmm(2 << 20).unwrap();

    // Zero-size import is refused before touching Vulkan and closes the handle cleanly.
    let zero_handle = vmm.export_fd(&block).unwrap();
    let err = import_external_memory(&vk_dev, zero_handle, 0).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(_)));

    // Real import maps the CUDA VMM allocation into Vulkan and registers it in device_buffers.
    let handle = vmm.export_fd(&block).unwrap();
    let imported = import_external_memory(&vk_dev, handle, block.size).unwrap();
    let imported_addr = imported.addr();
    assert_ne!(imported_addr, 0);
    assert_eq!(imported.bytes(), block.size);
    assert_ne!(imported.raw_buffer(), vk::Buffer::null());
    assert_ne!(imported.raw_memory(), vk::DeviceMemory::null());
    assert!(format!("{imported:?}").contains("ExternalVulkanBuffer"));

    assert_eq!(
        vk_dev.device_buffers().lookup(imported_addr, block.size),
        Some(BufferRegion {
            buffer: imported.raw_buffer(),
            offset: 0,
            remaining: block.size,
        })
    );

    drop(imported);
    assert_eq!(vk_dev.device_buffers().lookup(imported_addr, 256), None);

    // SAFETY: `imported` has been destroyed and no work uses `block`.
    unsafe { vmm.free_vmm(block) };
}

#[test]
fn external_timeline_semaphore_host_signal_wait_and_unsupported_refusal() {
    use euhedral_memory::vulkan::{
        ExportableVulkanTimelineSemaphore, VulkanFeatureSupport, VulkanRawDevice,
    };

    let Some(vk_dev) = open_vulkan_device() else {
        return;
    };

    // Adopting a device without external semaphore support refuses creation cleanly.
    let compute_queues: Vec<vk::Queue> = (0..vk_dev.compute_queue_count())
        .map(|i| vk_dev.compute_queue(i).unwrap())
        .collect();
    let raw_without_ext = VulkanRawDevice {
        entry: vk_dev.raw_entry().clone(),
        instance: vk_dev.raw_instance().clone(),
        physical_device: vk_dev.raw_physical_device(),
        device: vk_dev.raw_device().clone(),
        compute_family: vk_dev.compute_queue_family(),
        compute_queues,
        transfer_family: None,
        transfer_queues: Vec::new(),
        features: VulkanFeatureSupport {
            external_semaphore_fd: false,
            external_semaphore_win32: false,
            ..vk_dev.properties().features
        },
        buffer_table_capacity: Some(16),
    };
    // SAFETY: `vk_dev` owns live handles with baseline features and outlives `adopted`.
    let adopted = unsafe { VulkanDevice::from_raw(raw_without_ext) }.unwrap();
    let err = ExportableVulkanTimelineSemaphore::new(&adopted, 0).unwrap_err();
    assert!(matches!(err, VulkanError::Unsupported(_)));
    drop(adopted);

    #[cfg(unix)]
    let has_ext = vk_dev.properties().features.external_semaphore_fd;
    #[cfg(windows)]
    let has_ext = vk_dev.properties().features.external_semaphore_win32;
    if !has_ext {
        skip_vulkan("Vulkan device lacks platform external semaphore extension");
        return;
    }

    let sem = ExportableVulkanTimelineSemaphore::new(&vk_dev, 5).unwrap();
    assert_ne!(sem.raw_semaphore(), vk::Semaphore::null());
    assert!(Arc::ptr_eq(sem.device(), &vk_dev));
    assert!(format!("{sem:?}").contains("ExportableVulkanTimelineSemaphore"));
    assert_eq!(sem.value().unwrap(), 5);
    assert!(sem.wait_host(5, 0).unwrap());
    assert!(!sem.wait_host(6, 0).unwrap());

    sem.signal_host(9).unwrap();
    assert_eq!(sem.value().unwrap(), 9);
    assert!(sem.wait_host(9, 0).unwrap());
    assert!(!sem.wait_host(10, 0).unwrap());

    let exported = sem.export_handle().unwrap();
    drop(exported);
    drop(sem);
}

#[cfg(all(feature = "cuda", feature = "vulkan"))]
#[test]
fn external_timeline_semaphore_vulkan_to_cuda_round_trip() {
    use euhedral_memory::cuda::{
        CuStream, Device as CudaDevice, Driver as CudaDriver, ExternalSemaphore,
        STREAM_NON_BLOCKING,
    };
    use euhedral_memory::vulkan::ExportableVulkanTimelineSemaphore;
    use euhedral_memory::{Bounds, DeferredCalls};

    fn skip_cuda(reason: &str) {
        eprintln!("DEVICE-TEST-SKIPPED: {reason}");
        assert!(
            env::var_os("EUHEDRAL_DEVICE_REQUIRED").is_none(),
            "EUHEDRAL_DEVICE_REQUIRED is set and the test would have skipped: {reason}"
        );
    }

    struct StreamGuard<'a> {
        dev: &'a CudaDevice,
        stream: CuStream,
    }
    impl Drop for StreamGuard<'_> {
        fn drop(&mut self) {
            if let Ok(_c) = self.dev.enter() {
                // SAFETY: `self.stream` was created on `self.dev` and is unused after drop.
                unsafe {
                    (self.dev.driver.fns.stream_synchronize)(self.stream);
                    (self.dev.driver.fns.stream_destroy)(self.stream);
                }
            }
        }
    }

    let Some(vk_dev) = open_vulkan_device() else {
        return;
    };

    #[cfg(unix)]
    let has_ext = vk_dev.properties().features.external_semaphore_fd;
    #[cfg(windows)]
    let has_ext = vk_dev.properties().features.external_semaphore_win32;
    if !has_ext {
        skip_vulkan("Vulkan device lacks platform external semaphore extension");
        return;
    }

    let driver = match CudaDriver::load() {
        Ok(driver) => driver,
        Err(err) => {
            skip_cuda(&format!("no CUDA driver ({err})"));
            return;
        }
    };
    let cuda_dev = match CudaDevice::open(driver, 0) {
        Ok(dev) => dev,
        Err(err) => {
            skip_cuda(&format!("no CUDA device ({err:?})"));
            return;
        }
    };

    // On Unix, a failed import must close the passed fd rather than leaking it.
    #[cfg(unix)]
    {
        use std::io::Read;
        use std::os::fd::OwnedFd;
        use std::os::unix::net::UnixStream;

        let (bad_end, mut peer) = UnixStream::pair().unwrap();
        let bad_fd: OwnedFd = bad_end.into();
        let err = ExternalSemaphore::import_timeline(cuda_dev.clone(), bad_fd).unwrap_err();
        assert_ne!(err.code, 0);
        let mut buf = [0u8; 1];
        assert_eq!(
            peer.read(&mut buf).unwrap(),
            0,
            "failed cuImportExternalSemaphore must close the caller's fd"
        );
    }

    let vk_sem = ExportableVulkanTimelineSemaphore::new(&vk_dev, 0).unwrap();
    let handle = vk_sem.export_handle().unwrap();
    let cuda_sem = ExternalSemaphore::import_timeline(cuda_dev.clone(), handle).unwrap();
    assert!(!cuda_sem.raw().is_null());
    assert!(Arc::ptr_eq(cuda_sem.device(), &cuda_dev));
    assert!(format!("{cuda_sem:?}").contains("ExternalSemaphore"));

    let mut stream: CuStream = std::ptr::null_mut();
    {
        let _c = cuda_dev.enter().unwrap();
        // SAFETY: out pointer; primary context is current.
        cuda_dev
            .check("cuStreamCreate", unsafe {
                (cuda_dev.driver.fns.stream_create)(&mut stream, STREAM_NON_BLOCKING)
            })
            .unwrap();
    }
    let guard = StreamGuard {
        dev: &cuda_dev,
        stream,
    };

    // Step 1: Vulkan host signals 1, CUDA stream waits on 1 and signals 2, Vulkan reads 2.
    vk_sem.signal_host(1).unwrap();
    assert_eq!(vk_sem.value().unwrap(), 1);
    // SAFETY: `guard.stream` is a live CUDA stream on `cuda_dev`.
    unsafe {
        cuda_sem.wait_async(guard.stream, 1).unwrap();
        cuda_sem.signal_async(guard.stream, 2).unwrap();
    }
    {
        let _c = cuda_dev.enter().unwrap();
        // SAFETY: `guard.stream` is live on the current context.
        cuda_dev
            .check("cuStreamSynchronize", unsafe {
                (cuda_dev.driver.fns.stream_synchronize)(guard.stream)
            })
            .unwrap();
    }
    assert_eq!(vk_sem.value().unwrap(), 2);
    assert!(vk_sem.wait_host(2, 0).unwrap());

    // Step 2: Advance again (3 -> 4) to confirm monotonic reuse of the same semaphore pair.
    vk_sem.signal_host(3).unwrap();
    // SAFETY: `guard.stream` is a live CUDA stream on `cuda_dev`.
    unsafe {
        cuda_sem.wait_async(guard.stream, 3).unwrap();
        cuda_sem.signal_async(guard.stream, 4).unwrap();
    }
    {
        let _c = cuda_dev.enter().unwrap();
        // SAFETY: `guard.stream` is live on the current context.
        cuda_dev
            .check("cuStreamSynchronize", unsafe {
                (cuda_dev.driver.fns.stream_synchronize)(guard.stream)
            })
            .unwrap();
    }
    assert_eq!(vk_sem.value().unwrap(), 4);
    assert!(vk_sem.wait_host(4, 0).unwrap());

    drop(guard);

    // Dropping ExternalSemaphore with a deferral attached queues cuDestroyExternalSemaphore.
    let calls = DeferredCalls::new(Bounds::default());
    cuda_dev
        .attach_deferral(calls.handle())
        .expect("attach deferral to fresh device");
    drop(cuda_sem);
    assert_eq!(calls.pending(), 1);
    assert_eq!(calls.drain(), 1);
    assert_eq!(calls.pending(), 0);
    drop(vk_sem);
}
