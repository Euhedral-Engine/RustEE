//! Live-device integration tests for Vulkan transfers, staging rings, `memset`, explicit barriers,
//! `raw_stream` lending, deferred drop, and CUDA VMM interop (skipped, passing, when no Vulkan
//! loader, ICD, or Vulkan 1.2+ device is present unless `EUHEDRAL_VULKAN_REQUIRED` is set).
#![cfg(feature = "vulkan")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration test fixtures use bounded hang guards and synchronization primitives"
)]

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::time::{Duration, Instant};

use euhedral_gpu::vulkan::{MemoryBarrier, VulkanGpu, VulkanGpuOptions, vk};
use euhedral_gpu::{
    Gpu, GpuError, Lane, LaneEnqueue, LaneStream, RetireNotify, RetireTicket, Stream,
    StreamOptions, open_shared_lanes,
};
use euhedral_graph::{LaneId, RetireSlot};
use euhedral_memory::vulkan::{
    StagingRingOptions, VulkanDevice, VulkanDeviceMemory, VulkanDeviceOptions, VulkanError,
    VulkanMemoryOptions, VulkanPinnedHost,
};
use euhedral_memory::{Backend, LocationId};

const HANG_GUARD: Duration = Duration::from_secs(10);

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

fn open_gpu(options: &VulkanGpuOptions) -> Option<Arc<VulkanGpu>> {
    let device = open_device(&options.device_options)?;
    Some(VulkanGpu::from_device(device, options).expect("VulkanGpu::from_device"))
}

fn wait_until(what: &str, mut cond: impl FnMut() -> bool) {
    let deadline = Instant::now() + HANG_GUARD;
    while !cond() {
        assert!(Instant::now() < deadline, "hang guard expired: {what}");
        std::thread::yield_now();
    }
}

fn pattern_bytes(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| (i as u8).wrapping_mul(31).wrapping_add(seed))
        .collect()
}

#[test]
fn pinned_host_copy_round_trip_bypasses_staging_ring() {
    // Configure a 64-byte staging ring so any 8 KiB transfer that touches the staging ring would
    // fail with GpuError::Invalid, proving pinned transfers use direct zero-copy vkCmdCopyBuffer.
    let opts = VulkanGpuOptions::default().with_default_staging_options(
        StagingRingOptions::default()
            .with_chunk_bytes(64)
            .with_chunk_count(1),
    );
    let Some(gpu) = open_gpu(&opts) else {
        return;
    };

    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();
    let host_mem = VulkanPinnedHost::new(gpu.device().clone(), LocationId(1), mem_opts).unwrap();

    const LEN: usize = 8192;
    let dev_block = dev_mem.alloc(LEN as u64 + 256).unwrap();
    let src_block = host_mem.alloc(LEN as u64 + 256).unwrap();
    let dst_block = host_mem.alloc(LEN as u64 + 256).unwrap();

    let expected = pattern_bytes(LEN, 17);
    let src_ptr = (src_block.addr + 13) as *mut u8;
    let dst_ptr = (dst_block.addr + 29) as *mut u8;
    // SAFETY: `src_block` and `dst_block` are persistently mapped host-coherent slabs >= LEN + 256.
    unsafe {
        std::ptr::copy_nonoverlapping(expected.as_ptr(), src_ptr, LEN);
        std::ptr::write_bytes(dst_ptr, 0, LEN);
    }

    let (lanes, mut streams) = gpu.open_lanes(&["copy"], StreamOptions::default()).unwrap();
    streams[0]
        .submit(|q| {
            // Zero-length copies are no-ops even with null pointers or unregistered addresses.
            // SAFETY: zero-length transfer accesses zero bytes.
            unsafe {
                q.copy_to_device(0, std::ptr::null(), 0)?;
                q.copy_to_host(std::ptr::null_mut(), 0, 0)?;
                q.copy_on_device(0, 0, 0)?;
                q.memset(0, 0xFF, 0)?;
            }
            // SAFETY: pinned host ranges and device sub-range are live until `done` retires.
            unsafe {
                q.copy_to_device(dev_block.addr + 37, src_ptr, LEN)?;
                q.memory_barrier(MemoryBarrier::transfer_to_transfer())?;
                q.copy_to_host(dst_ptr, dev_block.addr + 37, LEN)?;
            }
            Ok(())
        })
        .unwrap();

    let done = streams[0].mark().unwrap();
    wait_until("pinned round-trip completion", || lanes.reached(done));

    // SAFETY: `done` has retired; `dst_ptr..dst_ptr+LEN` holds the completed DMA output.
    let actual = unsafe { std::slice::from_raw_parts(dst_ptr, LEN) };
    assert_eq!(actual, expected.as_slice());

    // SAFETY: GPU work has retired.
    unsafe {
        dev_mem.free(dev_block);
        host_mem.free(src_block);
        host_mem.free(dst_block);
    }
}

#[test]
fn unpinned_copy_single_multi_chunk_visibility_exhaustion_and_rollback() {
    // 4 chunks of 256 bytes = 1024 bytes total staging capacity.
    let opts = VulkanGpuOptions::default().with_default_staging_options(
        StagingRingOptions::default()
            .with_chunk_bytes(256)
            .with_chunk_count(4),
    );
    let Some(gpu) = open_gpu(&opts) else {
        return;
    };

    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();
    let dev_block = dev_mem.alloc(4096).unwrap();

    let (lanes, mut streams) = gpu
        .open_lanes(&["staging"], StreamOptions::default())
        .unwrap();

    // 1. Single-chunk unpinned round-trip verified immediately upon `reached(marker)`.
    let src_small = pattern_bytes(173, 5);
    let mut dst_small = vec![0u8; src_small.len()];
    streams[0]
        .submit(|q| {
            // SAFETY: `src_small` and `dst_small` stay live until `m1` retires.
            unsafe {
                q.copy_to_device(dev_block.addr, src_small.as_ptr(), src_small.len())?;
                q.barrier()?;
                q.copy_to_host(dst_small.as_mut_ptr(), dev_block.addr, dst_small.len())?;
            }
            Ok(())
        })
        .unwrap();
    let m1 = streams[0].mark().unwrap();
    wait_until("single-chunk unpinned copy reached", || lanes.reached(m1));
    assert_eq!(dst_small, src_small);

    // 2. Multi-chunk unpinned copy (> chunk_bytes, 900 bytes across 4 chunks) verified inside
    // RetireNotify callback, upon RetireSlot arrival, and after confirm_retired.
    let src_multi = pattern_bytes(900, 91);
    let mut dst_multi = vec![0xAAu8; src_multi.len()];
    streams[0]
        .submit(|q| {
            // SAFETY: `src_multi` stays live until `m_htod` retires.
            unsafe { q.copy_to_device(dev_block.addr, src_multi.as_ptr(), src_multi.len()) }
        })
        .unwrap();
    let m_htod = streams[0].mark().unwrap();
    wait_until("multi-chunk htod retired", || lanes.reached(m_htod));

    let expected_arc = Arc::new(src_multi.clone());
    let dst_addr = dst_multi.as_mut_ptr() as usize;
    let notify_checked = Arc::new(AtomicBool::new(false));
    let notify_status = Arc::new(AtomicI32::new(-99));

    #[derive(Debug)]
    struct VerifyBytesNotify {
        dst_addr: usize,
        expected: Arc<Vec<u8>>,
        checked: Arc<AtomicBool>,
        status: Arc<AtomicI32>,
    }

    impl RetireNotify for VerifyBytesNotify {
        fn notify(&self, status: i32) {
            self.status.store(status, Ordering::Release);
            assert_eq!(status, 0);
            // SAFETY: `CopyBackQueue` finished writing every byte before `RetireQueue` fired.
            let slice = unsafe {
                std::slice::from_raw_parts(self.dst_addr as *const u8, self.expected.len())
            };
            assert_eq!(slice, self.expected.as_slice());
            self.checked.store(true, Ordering::Release);
        }
    }

    streams[0]
        .submit(|q| {
            // SAFETY: `dst_multi` remains live until `slot` and `notify` retire.
            unsafe { q.copy_to_host(dst_multi.as_mut_ptr(), dev_block.addr, dst_multi.len()) }
        })
        .unwrap();

    let slot = Arc::new(RetireSlot::new());
    let ticket_seq = streams[0].arm_retirement_into(&slot).unwrap();
    streams[0]
        .arm_retirement_notify(Arc::new(VerifyBytesNotify {
            dst_addr,
            expected: expected_arc,
            checked: notify_checked.clone(),
            status: notify_status.clone(),
        }))
        .unwrap();

    wait_until("multi-chunk dtoh RetireSlot and RetireNotify", || {
        gpu.poll_retirements();
        slot.arrived() && notify_checked.load(Ordering::Acquire)
    });
    assert_eq!(slot.status(), Some(0));
    assert_eq!(notify_status.load(Ordering::Acquire), 0);
    let ticket = RetireTicket::new(
        streams[0].id(),
        streams[0].lane(),
        ticket_seq,
        slot.status().unwrap(),
    );
    assert_eq!(streams[0].confirm_retired(ticket), None);
    assert_eq!(dst_multi, src_multi);

    // 3. Refusal: > ring.total_bytes() returns GpuError::Invalid; null pointer / unregistered
    // device address return GpuError::Invalid.
    let huge = vec![0u8; 1025];
    let mut huge_out = vec![0u8; 1025];
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: oversized copy is validated and refused before accessing device memory.
            unsafe { q.copy_to_device(dev_block.addr, huge.as_ptr(), huge.len()) }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: oversized copy is validated and refused before accessing device memory.
            unsafe { q.copy_to_host(huge_out.as_mut_ptr(), dev_block.addr, huge_out.len()) }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: null source pointer is validated and refused before dereferencing.
            unsafe { q.copy_to_device(dev_block.addr, std::ptr::null(), 16) }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: null destination pointer is validated and refused before dereferencing.
            unsafe { q.copy_to_host(std::ptr::null_mut(), dev_block.addr, 16) }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: unregistered device address is rejected by `BufferTable::lookup`.
            unsafe { q.copy_to_device(0xDEAD_BEEF, src_small.as_ptr(), 16) }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: unregistered device address is rejected by `BufferTable::lookup`.
            unsafe { q.copy_to_host(dst_small.as_mut_ptr(), 0xDEAD_BEEF, 16) }
        }),
        Err(GpuError::Invalid(_))
    ));

    // 4. Exhaustion within a submission returns GpuError::Busy and rolls back cleanly (both
    // partial chunks from the refused op and earlier chunks when the closure returns Err).
    let chunk3 = pattern_bytes(700, 3); // 3 chunks
    let chunk2 = pattern_bytes(500, 7); // 2 chunks (3 + 2 > 4 chunks!)
    let chunk1 = pattern_bytes(200, 9); // 1 chunk (fits in the 1 remaining chunk after rollback)
    let busy_err = streams[0]
        .submit(|q| {
            // SAFETY: buffers live for this submission.
            unsafe {
                q.copy_to_device(dev_block.addr, chunk3.as_ptr(), chunk3.len())?;
                let op2_err = q
                    .copy_to_device(dev_block.addr + 1024, chunk2.as_ptr(), chunk2.len())
                    .unwrap_err();
                assert!(matches!(op2_err, GpuError::Busy));
                // Op 2 rolled back its 1 acquired chunk, so 1 chunk is still free right now.
                q.copy_to_device(dev_block.addr + 2048, chunk1.as_ptr(), chunk1.len())?;
                // Return Busy so ActiveCmd::drop rolls back all 4 chunks from ops 1 and 3.
                Err::<(), GpuError>(op2_err)
            }
        })
        .unwrap_err();
    assert!(matches!(busy_err, GpuError::Busy));

    // 5. Panic inside submit also rolls back acquired chunks without leaking them.
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        let _ = streams[0].submit::<()>(|q| {
            // SAFETY: `chunk3` is live for the closure.
            unsafe { q.copy_to_device(dev_block.addr, chunk3.as_ptr(), chunk3.len())? };
            panic!("intentional recording panic");
        });
    }));
    assert!(panicked.is_err());

    // After both refusal and panic rollback, all 4 chunks (1024 bytes) are immediately available!
    let full_ring_in = pattern_bytes(1024, 42);
    let mut full_ring_out = vec![0u8; 1024];
    streams[0]
        .submit(|q| {
            // SAFETY: `full_ring_in` and `dev_block` stay live until `m_rec_in` retires.
            unsafe { q.copy_to_device(dev_block.addr, full_ring_in.as_ptr(), full_ring_in.len()) }
        })
        .unwrap();
    let m_rec_in = streams[0].mark().unwrap();
    wait_until("post-rollback full-ring htod", || lanes.reached(m_rec_in));

    streams[0]
        .submit(|q| {
            // SAFETY: `full_ring_out` and `dev_block` stay live until `m_rec_out` retires.
            unsafe {
                q.copy_to_host(
                    full_ring_out.as_mut_ptr(),
                    dev_block.addr,
                    full_ring_out.len(),
                )
            }
        })
        .unwrap();
    let m_rec_out = streams[0].mark().unwrap();
    wait_until("post-rollback full-ring dtoh", || lanes.reached(m_rec_out));
    assert_eq!(full_ring_out, full_ring_in);

    // SAFETY: all GPU work has retired.
    unsafe { dev_mem.free(dev_block) };
}

#[test]
fn copy_on_device_and_pitched_copies_handle_contiguous_strided_batched_and_refusals() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();
    let src_block = dev_mem.alloc(32 * 1024).unwrap();
    let dst_block = dev_mem.alloc(32 * 1024).unwrap();

    let (lanes, mut streams) = gpu
        .open_lanes(&["pitched"], StreamOptions::default())
        .unwrap();

    // 1. copy_on_device between distinct blocks and disjoint sub-ranges.
    let input = pattern_bytes(2048, 11);
    let mut output = vec![0u8; input.len()];
    streams[0]
        .submit(|q| {
            // SAFETY: host and device buffers are valid, disjoint, and live until `m_d2d` retires.
            unsafe {
                q.copy_to_device(src_block.addr + 19, input.as_ptr(), input.len())?;
                q.memory_barrier(MemoryBarrier::transfer_to_transfer())?;
                q.copy_on_device(dst_block.addr + 53, src_block.addr + 19, input.len())?;
                q.memory_barrier(MemoryBarrier::transfer_to_transfer())?;
                q.copy_to_host(output.as_mut_ptr(), dst_block.addr + 53, output.len())
            }
        })
        .unwrap();
    let m_d2d = streams[0].mark().unwrap();
    wait_until("copy_on_device round-trip", || lanes.reached(m_d2d));
    assert_eq!(output, input);

    // 2. Contiguous pitched fast path (src_pitch == dst_pitch == row_bytes).
    let contig_in = pattern_bytes(16 * 32, 23);
    let mut contig_out = vec![0u8; contig_in.len()];
    streams[0]
        .submit(|q| {
            // SAFETY: host and device buffers are valid, disjoint, and live until `m_contig` retires.
            unsafe {
                q.copy_to_device(src_block.addr, contig_in.as_ptr(), contig_in.len())?;
                q.barrier()?;
                q.copy_pitched_on_device(dst_block.addr, 32, src_block.addr, 32, 32, 16)?;
                q.barrier()?;
                q.copy_to_host(contig_out.as_mut_ptr(), dst_block.addr, contig_out.len())
            }
        })
        .unwrap();
    let m_contig = streams[0].mark().unwrap();
    wait_until("contiguous pitched copy", || lanes.reached(m_contig));
    assert_eq!(contig_out, contig_in);

    // 3. Non-trivial 2D pitched copy with > 64 rows (exercises multi-batch COPY_REGION_BATCH path)
    // and verifies padding bytes in dst remain untouched.
    const ROWS: usize = 96;
    const ROW_BYTES: usize = 37;
    const SRC_PITCH: usize = 48;
    const DST_PITCH: usize = 64;

    let mut src_2d = vec![0x11u8; ROWS * SRC_PITCH];
    for r in 0..ROWS {
        for c in 0..ROW_BYTES {
            src_2d[r * SRC_PITCH + c] = ((r * 13 + c * 7) & 0xFF) as u8;
        }
    }
    let mut dst_2d = vec![0u8; ROWS * DST_PITCH];
    let dst_span = (ROWS - 1) * DST_PITCH + ROW_BYTES;
    streams[0]
        .submit(|q| {
            // SAFETY: host and device buffers are valid, disjoint, and live until `m_2d` retires.
            unsafe {
                q.copy_to_device(src_block.addr, src_2d.as_ptr(), src_2d.len())?;
                q.memset(dst_block.addr, 0xCC, ROWS * DST_PITCH)?;
                q.barrier()?;
                q.copy_pitched_on_device(
                    dst_block.addr,
                    DST_PITCH,
                    src_block.addr,
                    SRC_PITCH,
                    ROW_BYTES,
                    ROWS,
                )?;
                // Zero rows / zero row_bytes are valid no-ops.
                q.copy_pitched_on_device(
                    dst_block.addr,
                    DST_PITCH,
                    src_block.addr,
                    SRC_PITCH,
                    0,
                    ROWS,
                )?;
                q.copy_pitched_on_device(
                    dst_block.addr,
                    DST_PITCH,
                    src_block.addr,
                    SRC_PITCH,
                    ROW_BYTES,
                    0,
                )?;
                q.barrier()?;
                q.copy_to_host(dst_2d.as_mut_ptr(), dst_block.addr, dst_2d.len())
            }
        })
        .unwrap();
    let m_2d = streams[0].mark().unwrap();
    wait_until("strided multi-batch pitched copy", || lanes.reached(m_2d));

    for r in 0..ROWS {
        let src_row = &src_2d[r * SRC_PITCH..r * SRC_PITCH + ROW_BYTES];
        let dst_row = &dst_2d[r * DST_PITCH..r * DST_PITCH + ROW_BYTES];
        assert_eq!(dst_row, src_row, "row {r} mismatch");
        let pad_end = (r * DST_PITCH + DST_PITCH).min(dst_2d.len());
        let pad = &dst_2d[r * DST_PITCH + ROW_BYTES..pad_end];
        assert!(
            pad.iter().all(|&b| b == 0xCC),
            "row {r} padding overwritten"
        );
    }
    assert!(dst_span <= dst_2d.len());

    // 4. Refusals: short pitch, overflow, OOB device range, unregistered address.
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: short destination pitch is rejected by `check_pitched`.
            unsafe { q.copy_pitched_on_device(dst_block.addr, 16, src_block.addr, 32, 32, 4) }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: short source pitch is rejected by `check_pitched`.
            unsafe { q.copy_pitched_on_device(dst_block.addr, 32, src_block.addr, 16, 32, 4) }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: overflowing pitch span is rejected by `check_pitched`.
            unsafe {
                q.copy_pitched_on_device(dst_block.addr, usize::MAX, src_block.addr, 32, 32, 4)
            }
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: unregistered destination address is rejected by `BufferTable::lookup`.
            unsafe { q.copy_on_device(0x1234, src_block.addr, 16) }
        }),
        Err(GpuError::Invalid(_))
    ));

    // SAFETY: GPU work has retired.
    unsafe {
        dev_mem.free(src_block);
        dev_mem.free(dst_block);
    }
}

#[test]
fn memset_handles_aligned_unaligned_head_tail_tiny_and_multikib_spans() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();
    const BUF_LEN: usize = 8192;
    let dev_block = dev_mem.alloc(BUF_LEN as u64).unwrap();

    let (lanes, mut streams) = gpu
        .open_lanes(&["memset"], StreamOptions::default())
        .unwrap();

    let cases: &[(usize, usize, u8)] = &[
        (0, 1, 0xA1),
        (1, 1, 0xB2),
        (2, 2, 0xC3),
        (1, 3, 0xD4),
        (3, 3, 0xE5),
        (0, 4, 0x12),
        (1, 4, 0x34),
        (2, 5, 0x56),
        (3, 6, 0x78),
        (4, 7, 0x9A),
        (1, 8, 0x00),
        (3, 19, 0xFF),
        (5, 4097, 0x6B),
        (16, 4096, 0x94),
    ];

    let mut readback = vec![0u8; BUF_LEN];
    for &(offset, len, value) in cases {
        let canary = value ^ 0x5A;
        let region_end = (offset + len + 16).min(BUF_LEN);
        streams[0]
            .submit(|q| {
                // SAFETY: `dev_block` and `readback` stay live until `done` retires.
                unsafe {
                    q.memset(dev_block.addr, canary, region_end)?;
                    q.memory_barrier(MemoryBarrier::transfer_to_transfer())?;
                    q.memset(dev_block.addr + offset as u64, value, len)?;
                    q.memory_barrier(MemoryBarrier::transfer_to_transfer())?;
                    q.copy_to_host(readback.as_mut_ptr(), dev_block.addr, region_end)
                }
            })
            .unwrap();
        let done = streams[0].mark().unwrap();
        wait_until("memset verification", || lanes.reached(done));

        assert!(
            readback[..offset].iter().all(|&b| b == canary),
            "prefix canary clobbered for offset={offset}, len={len}"
        );
        assert!(
            readback[offset..offset + len].iter().all(|&b| b == value),
            "memset fill mismatch for offset={offset}, len={len}, value={value:#x}"
        );
        assert!(
            readback[offset + len..region_end]
                .iter()
                .all(|&b| b == canary),
            "suffix canary clobbered for offset={offset}, len={len}"
        );
    }

    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: unregistered device address is rejected by `BufferTable::lookup`.
            unsafe { q.memset(0xBAD0, 0x42, 8) }
        }),
        Err(GpuError::Invalid(_))
    ));

    // SAFETY: GPU work has retired.
    unsafe { dev_mem.free(dev_block) };
}

#[test]
fn cross_lane_submit_marked_after_and_raw_stream_lending_transfers() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();
    let buf_a = dev_mem.alloc(4096).unwrap();
    let buf_b = dev_mem.alloc(4096).unwrap();

    let shared = open_shared_lanes(
        &gpu,
        &[
            ("producer", StreamOptions::default()),
            ("consumer", StreamOptions::default()),
        ],
    )
    .unwrap();
    let lane0 = shared.pool.lane(LaneId(0)).unwrap();
    let lane1 = shared.pool.lane(LaneId(1)).unwrap();

    // 1. Cross-lane ordering: lane0 uploads and copies A -> B, lane1 waits on marker and reads B.
    let src = pattern_bytes(1500, 61);
    let mut dst = vec![0u8; src.len()];
    let ((), m0) = lane0
        .submit_marked(|q| {
            // SAFETY: `src`, `buf_a`, and `buf_b` stay live until `m1` retires.
            unsafe {
                q.copy_to_device(buf_a.addr, src.as_ptr(), src.len())?;
                q.barrier()?;
                q.copy_on_device(buf_b.addr, buf_a.addr, src.len())
            }
        })
        .unwrap();

    let ((), m1) = lane1
        .submit_marked_after(&[m0], |q| {
            // SAFETY: `dst` and `buf_b` stay live until `m1` retires.
            unsafe { q.copy_to_host(dst.as_mut_ptr(), buf_b.addr, dst.len()) }
        })
        .unwrap();

    wait_until("cross-lane transfer completion", || {
        shared.queues.reached(m1)
    });
    assert!(shared.queues.reached(m0));
    assert_eq!(dst, src);

    // 2. raw_stream lending: record vkCmdFillBuffer directly on the lent vk::CommandBuffer,
    // followed by an explicit transfer barrier and copy_to_host.
    let region = gpu
        .device()
        .device_buffers()
        .lookup(buf_a.addr, 256)
        .expect("buf_a registered in device_buffers");
    let fill_word: u32 = 0xCAFE_BABE;
    let mut raw_out = vec![0u8; 256];
    let ((), m_raw) = lane0
        .submit_marked(|q| {
            let cmd = q
                .raw_stream()
                .expect("VulkanLaneEnqueue lends vk::CommandBuffer")
                .as_raw();
            // SAFETY: `cmd` is recording on `gpu.raw_device()`; `region` is 4-byte aligned and 256 bytes.
            unsafe {
                gpu.raw_device()
                    .cmd_fill_buffer(cmd, region.buffer, region.offset, 256, fill_word);
            }
            q.memory_barrier(MemoryBarrier::transfer_to_transfer())?;
            // SAFETY: `raw_out` stays live until `m_raw` retires.
            unsafe { q.copy_to_host(raw_out.as_mut_ptr(), buf_a.addr, raw_out.len()) }
        })
        .unwrap();
    wait_until("raw_stream fill + copy_to_host", || {
        shared.queues.reached(m_raw)
    });
    let expected_word_bytes = fill_word.to_ne_bytes();
    for chunk in raw_out.as_chunks::<4>().0 {
        assert_eq!(chunk, &expected_word_bytes);
    }

    // SAFETY: GPU work has retired.
    unsafe {
        dev_mem.free(buf_a);
        dev_mem.free(buf_b);
    }
}

#[test]
fn deferred_drop_with_in_flight_unpinned_transfers_completes_cleanly() {
    let opts = VulkanGpuOptions::default().with_default_staging_options(
        StagingRingOptions::default()
            .with_chunk_bytes(256)
            .with_chunk_count(8),
    );
    let Some(gpu) = open_gpu(&opts) else {
        return;
    };

    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();
    let dev_block = dev_mem.alloc(4096).unwrap();

    let src = pattern_bytes(768, 77);
    let mut dst = vec![0u8; src.len()];
    let slot = Arc::new(RetireSlot::new());

    // Submit unpinned HtoD + DtoH, arm retirement, and immediately drop stream + lane pool so
    // VulkanQueue::drop moves the StagingRing and CopyBackQueue into DeferredDestroy.
    {
        let (_lanes, mut streams) = gpu
            .open_lanes(&["deferred-xfer"], StreamOptions::default())
            .unwrap();
        streams[0]
            .submit(|q| {
                // SAFETY: `src`, `dst`, and `dev_block` stay live until `slot` arrives.
                unsafe {
                    q.copy_to_device(dev_block.addr, src.as_ptr(), src.len())?;
                    q.barrier()?;
                    q.copy_to_host(dst.as_mut_ptr(), dev_block.addr, dst.len())
                }
            })
            .unwrap();
        streams[0].arm_retirement_into(&slot).unwrap();
    }

    wait_until(
        "deferred unpinned transfer retires via gpu.poll_retirements",
        || {
            gpu.poll_retirements();
            slot.arrived()
        },
    );
    assert_eq!(slot.status(), Some(0));
    assert_eq!(dst, src);

    // SAFETY: `slot` arrived so all GPU work using `dev_block` has retired.
    unsafe { dev_mem.free(dev_block) };
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_vmm_imported_into_vulkan_supports_memset_and_transfers() {
    use euhedral_gpu::cuda::CudaGpu;
    use euhedral_memory::cuda::{Device as CudaDevice, Driver as CudaDriver, Vmm};
    use euhedral_memory::vulkan::import_external_memory;

    let Some(vk_gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    #[cfg(unix)]
    let has_ext = vk_gpu.device().properties().features.external_memory_fd;
    #[cfg(windows)]
    let has_ext = vk_gpu.device().properties().features.external_memory_win32;
    if !has_ext {
        skip("Vulkan device lacks platform external memory extension");
        return;
    }

    let driver = match CudaDriver::load() {
        Ok(driver) => driver,
        Err(err) => {
            skip(&format!("no CUDA driver ({err})"));
            return;
        }
    };
    let cuda_dev = match CudaDevice::open(driver, 0) {
        Ok(dev) => dev,
        Err(err) => {
            skip(&format!("no CUDA device ({err:?})"));
            return;
        }
    };

    let vmm = Vmm::new(cuda_dev.clone(), LocationId(0), true).unwrap();
    let vmm_block = vmm.alloc_vmm(2 << 20).unwrap();
    let handle = vmm.export_fd(&vmm_block).unwrap();
    let imported = import_external_memory(vk_gpu.device(), handle, vmm_block.size).unwrap();

    let (vk_lanes, mut vk_streams) = vk_gpu
        .open_lanes(&["vk-interop"], StreamOptions::default())
        .unwrap();
    let cuda_gpu = CudaGpu::from_device(cuda_dev).unwrap();
    let (cu_lanes, mut cu_streams) = cuda_gpu
        .open_lanes(&["cu-interop"], StreamOptions::default())
        .unwrap();

    // 1. Vulkan memset + copy_to_device into the imported CUDA VMM buffer, verified by both
    // Vulkan copy_to_host and CUDA copy_to_host.
    let payload = pattern_bytes(1024, 123);
    let mut vk_readback = vec![0u8; 2048];
    vk_streams[0]
        .submit(|q| {
            // SAFETY: `imported`, `payload`, and `vk_readback` stay live until `m_vk` retires.
            unsafe {
                q.memset(imported.addr(), 0x5A, 2048)?;
                q.barrier()?;
                q.copy_to_device(imported.addr() + 512, payload.as_ptr(), payload.len())?;
                q.barrier()?;
                q.copy_to_host(vk_readback.as_mut_ptr(), imported.addr(), vk_readback.len())
            }
        })
        .unwrap();
    let m_vk = vk_streams[0].mark().unwrap();
    wait_until("Vulkan writes to imported CUDA VMM buffer", || {
        vk_lanes.reached(m_vk)
    });

    assert!(vk_readback[..512].iter().all(|&b| b == 0x5A));
    assert_eq!(&vk_readback[512..1536], payload.as_slice());
    assert!(vk_readback[1536..].iter().all(|&b| b == 0x5A));

    let mut cu_readback = vec![0u8; 2048];
    cu_streams[0]
        .submit(|q| {
            // SAFETY: `cu_readback` and `vmm_block` stay live until `m_cu` retires.
            unsafe { q.copy_to_host(cu_readback.as_mut_ptr(), vmm_block.ptr, cu_readback.len()) }
        })
        .unwrap();
    let m_cu = cu_streams[0].mark().unwrap();
    wait_until("CUDA reads Vulkan-written VMM bytes", || {
        cu_lanes.reached(m_cu)
    });
    assert_eq!(cu_readback, vk_readback);

    // 2. CUDA writes a fresh pattern into the VMM buffer; Vulkan reads it back cleanly.
    let cuda_payload = pattern_bytes(2048, 201);
    cu_streams[0]
        .submit(|q| {
            // SAFETY: `cuda_payload` and `vmm_block` stay live until `m_cu_write` retires.
            unsafe { q.copy_to_device(vmm_block.ptr, cuda_payload.as_ptr(), cuda_payload.len()) }
        })
        .unwrap();
    let m_cu_write = cu_streams[0].mark().unwrap();
    wait_until("CUDA writes VMM buffer", || cu_lanes.reached(m_cu_write));

    let mut vk_from_cuda = vec![0u8; 2048];
    vk_streams[0]
        .submit(|q| {
            // SAFETY: `vk_from_cuda` and `imported` stay live until `m_vk_read` retires.
            unsafe {
                q.copy_to_host(
                    vk_from_cuda.as_mut_ptr(),
                    imported.addr(),
                    vk_from_cuda.len(),
                )
            }
        })
        .unwrap();
    let m_vk_read = vk_streams[0].mark().unwrap();
    wait_until("Vulkan reads CUDA-written VMM bytes", || {
        vk_lanes.reached(m_vk_read)
    });
    assert_eq!(vk_from_cuda, cuda_payload);

    drop(vk_streams);
    drop(vk_lanes);
    drop(cu_streams);
    drop(cu_lanes);
    drop(imported);
    // SAFETY: all Vulkan and CUDA work retired and `imported` has been dropped.
    unsafe { vmm.free_vmm(vmm_block) };
}
