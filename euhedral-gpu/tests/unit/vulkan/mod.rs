use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_graph::RetireSlot;
use euhedral_memory::vulkan::{StagingRingOptions, VulkanDeviceOptions, VulkanError, vk};

use super::error::{note_fault, note_unrecoverable};
use super::module::parse_compute_entry_points;
use super::stream::ticks_to_duration;
use super::*;
use crate::{Dim3, GpuError, POISONED_STATUS, Poison, RetireNotify};

#[derive(Debug)]
struct TestChunk {
    id: usize,
    data: Vec<u8>,
}

impl CopyBackSource for TestChunk {
    fn as_bytes(&self) -> &[u8] {
        &self.data
    }
}

#[derive(Debug)]
struct RecordNotify {
    id: usize,
    log: Arc<Mutex<Vec<(usize, i32)>>>,
}

impl RetireNotify for RecordNotify {
    fn notify(&self, status: i32) {
        self.log.lock().unwrap().push((self.id, status));
    }
}

#[derive(Debug)]
struct PanicNotify;

impl RetireNotify for PanicNotify {
    fn notify(&self, _status: i32) {
        panic!("intentional callback panic");
    }
}

fn assert_send<T: Send>() {}
fn assert_send_sync<T: Send + Sync>() {}

#[test]
fn vulkan_types_have_expected_thread_safety_bounds() {
    assert_send_sync::<VulkanGpu>();
    assert_send_sync::<VulkanGpuOptions>();
    assert_send_sync::<VulkanQueue>();
    assert_send_sync::<RetireQueue>();
    assert_send_sync::<MemoryBarrier>();
    assert_send_sync::<VulkanKernel>();
    assert_send_sync::<VulkanModule>();
    assert_send_sync::<VulkanArgsMode>();
    assert_send_sync::<VulkanSpecializationEntry>();
    assert_send_sync::<VulkanKernelOptions>();
    assert_send_sync::<FillPatternLut>();
    assert_send_sync::<CopyBackQueue<TestChunk>>();
    assert_send::<CopyBackProducer<TestChunk>>();
    assert_send::<CopyBackChunk<TestChunk>>();
    assert_send::<PendingCopyBack<TestChunk>>();
    assert_send::<VulkanStream>();
    assert_send::<VulkanGraph>();
    assert_send::<VulkanSequence<'_>>();
    assert_send::<VulkanSeqEnqueue<'_>>();
}

#[test]
fn vulkan_gpu_options_defaults_builders_and_validation() {
    let defaults = VulkanGpuOptions::default();
    assert_eq!(
        defaults.initial_command_buffers_per_lane,
        DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE
    );
    assert_eq!(defaults.device_options, VulkanDeviceOptions::default());
    assert_eq!(
        defaults.default_staging_options,
        StagingRingOptions::default()
    );
    assert!(defaults.validate().is_ok());

    let custom = VulkanGpuOptions::default()
        .with_device_options(VulkanDeviceOptions::default().with_compute_queues(2))
        .with_default_staging_options(
            StagingRingOptions::default()
                .with_chunk_bytes(4096)
                .with_chunk_count(4),
        )
        .with_initial_command_buffers_per_lane(16);
    assert_eq!(custom.device_options.compute_queues, 2);
    assert_eq!(custom.default_staging_options.chunk_bytes, 4096);
    assert_eq!(custom.default_staging_options.chunk_count, 4);
    assert_eq!(custom.initial_command_buffers_per_lane, 16);
    assert!(custom.validate().is_ok());

    let zero_cmds = VulkanGpuOptions::default().with_initial_command_buffers_per_lane(0);
    let err = zero_cmds.validate().unwrap_err();
    assert!(matches!(err, GpuError::Invalid(ref msg) if msg.contains('0')));

    #[cfg(target_pointer_width = "64")]
    {
        let huge_cmds = VulkanGpuOptions::default()
            .with_initial_command_buffers_per_lane((u32::MAX as usize) + 1);
        assert!(matches!(huge_cmds.validate(), Err(GpuError::Invalid(_))));
    }

    let zero_compute = VulkanGpuOptions::default()
        .with_device_options(VulkanDeviceOptions::default().with_compute_queues(0));
    assert!(matches!(zero_compute.validate(), Err(GpuError::Invalid(_))));

    let zero_staging = VulkanGpuOptions::default()
        .with_default_staging_options(StagingRingOptions::default().with_chunk_bytes(0));
    assert!(matches!(zero_staging.validate(), Err(GpuError::Invalid(_))));
}

#[test]
fn memory_barrier_presets_and_vk_conversion() {
    let full = MemoryBarrier::full();
    assert_eq!(full.src_stage, vk::PipelineStageFlags2::ALL_COMMANDS);
    assert_eq!(full.src_access, vk::AccessFlags2::MEMORY_WRITE);
    assert_eq!(full.dst_stage, vk::PipelineStageFlags2::ALL_COMMANDS);
    assert_eq!(
        full.dst_access,
        vk::AccessFlags2::MEMORY_READ | vk::AccessFlags2::MEMORY_WRITE
    );
    let raw = full.as_vk();
    assert_eq!(raw.src_stage_mask, full.src_stage);
    assert_eq!(raw.src_access_mask, full.src_access);
    assert_eq!(raw.dst_stage_mask, full.dst_stage);
    assert_eq!(raw.dst_access_mask, full.dst_access);

    let c2c = MemoryBarrier::compute_to_compute();
    assert_eq!(c2c.src_stage, vk::PipelineStageFlags2::COMPUTE_SHADER);
    assert_eq!(c2c.src_access, vk::AccessFlags2::SHADER_WRITE);
    assert_eq!(c2c.dst_stage, vk::PipelineStageFlags2::COMPUTE_SHADER);
    assert_eq!(
        c2c.dst_access,
        vk::AccessFlags2::SHADER_READ | vk::AccessFlags2::SHADER_WRITE
    );

    let t2c = MemoryBarrier::transfer_to_compute();
    assert_eq!(t2c.src_stage, vk::PipelineStageFlags2::ALL_TRANSFER);
    assert_eq!(t2c.src_access, vk::AccessFlags2::TRANSFER_WRITE);
    assert_eq!(t2c.dst_stage, vk::PipelineStageFlags2::COMPUTE_SHADER);
    assert_eq!(
        t2c.dst_access,
        vk::AccessFlags2::SHADER_READ | vk::AccessFlags2::SHADER_WRITE
    );

    let c2t = MemoryBarrier::compute_to_transfer();
    assert_eq!(c2t.src_stage, vk::PipelineStageFlags2::COMPUTE_SHADER);
    assert_eq!(c2t.src_access, vk::AccessFlags2::SHADER_WRITE);
    assert_eq!(c2t.dst_stage, vk::PipelineStageFlags2::ALL_TRANSFER);
    assert_eq!(
        c2t.dst_access,
        vk::AccessFlags2::TRANSFER_READ | vk::AccessFlags2::TRANSFER_WRITE
    );

    let t2t = MemoryBarrier::transfer_to_transfer();
    assert_eq!(t2t.src_stage, vk::PipelineStageFlags2::ALL_TRANSFER);
    assert_eq!(t2t.src_access, vk::AccessFlags2::TRANSFER_WRITE);
    assert_eq!(t2t.dst_stage, vk::PipelineStageFlags2::ALL_TRANSFER);
    assert_eq!(
        t2t.dst_access,
        vk::AccessFlags2::TRANSFER_READ | vk::AccessFlags2::TRANSFER_WRITE
    );

    let custom = MemoryBarrier::custom(
        vk::PipelineStageFlags2::COPY,
        vk::AccessFlags2::TRANSFER_WRITE,
        vk::PipelineStageFlags2::HOST,
        vk::AccessFlags2::HOST_READ,
    );
    assert_eq!(custom.src_stage, vk::PipelineStageFlags2::COPY);
    assert_eq!(custom.src_access, vk::AccessFlags2::TRANSFER_WRITE);
    assert_eq!(custom.dst_stage, vk::PipelineStageFlags2::HOST);
    assert_eq!(custom.dst_access, vk::AccessFlags2::HOST_READ);
}

#[test]
fn error_classification_and_poison_normalization() {
    assert!(is_fault(vk::Result::ERROR_DEVICE_LOST));
    assert!(!is_fault(vk::Result::SUCCESS));
    assert!(!is_fault(vk::Result::NOT_READY));
    assert!(!is_fault(vk::Result::ERROR_OUT_OF_DEVICE_MEMORY));

    let fault = classify("vkQueueSubmit2", vk::Result::ERROR_DEVICE_LOST);
    assert!(matches!(
        fault,
        GpuError::Fault {
            call: "vkQueueSubmit2",
            code,
            ..
        } if code == vk::Result::ERROR_DEVICE_LOST.as_raw()
    ));

    let call_err = classify("vkAllocateMemory", vk::Result::ERROR_OUT_OF_DEVICE_MEMORY);
    assert!(matches!(
        call_err,
        GpuError::Call {
            call: "vkAllocateMemory",
            code,
            ..
        } if code == vk::Result::ERROR_OUT_OF_DEVICE_MEMORY.as_raw()
    ));

    assert!(matches!(
        from_vulkan(VulkanError::Load("missing libvulkan".into())),
        GpuError::Load(_)
    ));
    assert!(matches!(
        from_vulkan(VulkanError::Unsupported("no sync2".into())),
        GpuError::Load(_)
    ));
    assert!(matches!(
        from_vulkan(VulkanError::NoDevice {
            ordinal: 2,
            count: 1
        }),
        GpuError::NotFound(_)
    ));
    assert!(matches!(
        from_vulkan(VulkanError::Invalid("bad arg".into())),
        GpuError::Invalid(_)
    ));
    assert!(matches!(
        from_vulkan(VulkanError::Call {
            call: "vkQueueSubmit2",
            code: vk::Result::ERROR_DEVICE_LOST,
        }),
        GpuError::Fault { .. }
    ));

    let poison = Poison::new();
    note_fault(&poison, &call_err);
    assert_eq!(poison.get(), None);
    note_fault(&poison, &fault);
    assert!(matches!(
        poison.get(),
        Some(GpuError::Fault {
            call: FAULT_CALL,
            code,
            ..
        }) if code == vk::Result::ERROR_DEVICE_LOST.as_raw()
    ));

    let unrec = Poison::new();
    note_unrecoverable(&unrec, &call_err);
    assert_eq!(unrec.get(), Some(call_err));
}

#[test]
fn retire_queue_drains_slots_and_notifications_by_sequence() {
    let queue = RetireQueue::new();
    let log = Arc::new(Mutex::new(Vec::new()));

    let slot1 = Arc::new(RetireSlot::new());
    let slot3 = Arc::new(RetireSlot::new());
    queue.arm_slot(1, slot1.clone());
    queue.arm_notify(
        2,
        Arc::new(RecordNotify {
            id: 2,
            log: log.clone(),
        }),
    );
    queue.arm_slot(3, slot3.clone());

    assert!(!slot1.arrived());
    assert!(!slot3.arrived());
    assert!(log.lock().unwrap().is_empty());

    queue.drain_completed(2);
    assert!(slot1.arrived());
    assert_eq!(slot1.status(), Some(0));
    assert_eq!(*log.lock().unwrap(), vec![(2, 0)]);
    assert!(!slot3.arrived());

    // Arming at an already-completed sequence fires immediately.
    let immediate = Arc::new(RetireSlot::new());
    queue.arm_slot(2, immediate.clone());
    assert!(immediate.arrived());
    assert_eq!(immediate.status(), Some(0));

    queue.drain_completed(3);
    assert!(slot3.arrived());
    assert_eq!(slot3.status(), Some(0));
}

#[test]
fn retire_queue_handles_out_of_order_arming_panics_and_large_batches() {
    let queue = RetireQueue::new();
    let log = Arc::new(Mutex::new(Vec::new()));

    // Arm out of order: 5, then 2, then 4; seq 2 must not be blocked behind 5.
    queue.arm_notify(
        5,
        Arc::new(RecordNotify {
            id: 5,
            log: log.clone(),
        }),
    );
    queue.arm_notify(
        2,
        Arc::new(RecordNotify {
            id: 2,
            log: log.clone(),
        }),
    );
    queue.arm_notify(
        4,
        Arc::new(RecordNotify {
            id: 4,
            log: log.clone(),
        }),
    );

    queue.drain_completed(3);
    assert_eq!(*log.lock().unwrap(), vec![(2, 0)]);

    queue.drain_completed(4);
    assert_eq!(*log.lock().unwrap(), vec![(2, 0), (4, 0)]);

    queue.drain_completed(5);
    assert_eq!(*log.lock().unwrap(), vec![(2, 0), (4, 0), (5, 0)]);

    // Panicking callback does not prevent later entries from delivering.
    let after_panic = Arc::new(RetireSlot::new());
    queue.arm_notify(6, Arc::new(PanicNotify));
    queue.arm_slot(6, after_panic.clone());
    queue.drain_completed(6);
    assert!(after_panic.arrived());
    assert_eq!(after_panic.status(), Some(0));

    // Large batch exceeding single claim batch delivers every identity exactly once.
    let batch_log = Arc::new(Mutex::new(Vec::new()));
    for id in 0..40usize {
        queue.arm_notify(
            10 + id as u64,
            Arc::new(RecordNotify {
                id,
                log: batch_log.clone(),
            }),
        );
    }
    queue.drain_completed(100);
    let entries = batch_log.lock().unwrap();
    assert_eq!(entries.len(), 40);
    let ids: HashSet<usize> = entries
        .iter()
        .map(|(id, status)| {
            assert_eq!(*status, 0);
            *id
        })
        .collect();
    assert_eq!(ids.len(), 40);
}

#[test]
fn retire_queue_fail_all_delivers_pending_and_future_entries() {
    let queue = RetireQueue::new();
    let slot_a = Arc::new(RetireSlot::new());
    let slot_b = Arc::new(RetireSlot::new());
    let log = Arc::new(Mutex::new(Vec::new()));

    queue.arm_slot(10, slot_a.clone());
    queue.arm_notify(
        20,
        Arc::new(RecordNotify {
            id: 20,
            log: log.clone(),
        }),
    );
    queue.arm_slot(30, slot_b.clone());

    // Passing 0 normalizes to POISONED_STATUS.
    queue.fail_all(0);
    assert_eq!(slot_a.status(), Some(POISONED_STATUS));
    assert_eq!(slot_b.status(), Some(POISONED_STATUS));
    assert_eq!(*log.lock().unwrap(), vec![(20, POISONED_STATUS)]);

    let late = Arc::new(RetireSlot::new());
    queue.arm_slot(99, late.clone());
    assert_eq!(late.status(), Some(POISONED_STATUS));
}

#[test]
fn retire_queue_concurrent_arm_and_drain_delivers_every_identity_once() {
    let queue = Arc::new(RetireQueue::new());
    let log = Arc::new(Mutex::new(Vec::new()));
    let ready = Arc::new(AtomicUsize::new(0));
    let go = Arc::new(AtomicBool::new(false));
    let done = Arc::new(AtomicBool::new(false));
    let delivered = Arc::new(AtomicUsize::new(0));
    let deadline = Instant::now() + Duration::from_secs(10);

    #[derive(Debug)]
    struct CountNotify {
        id: usize,
        log: Arc<Mutex<Vec<usize>>>,
        delivered: Arc<AtomicUsize>,
    }

    impl RetireNotify for CountNotify {
        fn notify(&self, status: i32) {
            assert_eq!(status, 0);
            self.log.lock().unwrap().push(self.id);
            self.delivered.fetch_add(1, Ordering::Release);
        }
    }

    struct ReleaseGo<'a>(&'a AtomicBool);
    impl Drop for ReleaseGo<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    const PRODUCERS: usize = 4;
    const PER_PRODUCER: usize = 64;
    const TOTAL: usize = PRODUCERS * PER_PRODUCER;

    std::thread::scope(|scope| {
        let _release_go = ReleaseGo(&go);
        for p in 0..PRODUCERS {
            let queue = queue.clone();
            let log = log.clone();
            let ready = ready.clone();
            let go = go.clone();
            let delivered = delivered.clone();
            scope.spawn(move || {
                ready.fetch_add(1, Ordering::AcqRel);
                while !go.load(Ordering::Acquire) {
                    assert!(
                        Instant::now() < deadline,
                        "producer thread timed out waiting for start gate"
                    );
                    std::thread::yield_now();
                }
                for i in 0..PER_PRODUCER {
                    let id = p * PER_PRODUCER + i;
                    let seq = (i + 1) as u64;
                    queue.arm_notify(
                        seq,
                        Arc::new(CountNotify {
                            id,
                            log: log.clone(),
                            delivered: delivered.clone(),
                        }),
                    );
                }
            });
        }

        let drainer_queue = queue.clone();
        let drainer_ready = ready.clone();
        let drainer_go = go.clone();
        let drainer_done = done.clone();
        scope.spawn(move || {
            drainer_ready.fetch_add(1, Ordering::AcqRel);
            while !drainer_go.load(Ordering::Acquire) {
                assert!(
                    Instant::now() < deadline,
                    "drainer thread timed out waiting for start gate"
                );
                std::thread::yield_now();
            }
            for seq in 1..=(PER_PRODUCER as u64) {
                drainer_queue.drain_completed(seq);
            }
            drainer_done.store(true, Ordering::Release);
        });

        while ready.load(Ordering::Acquire) < PRODUCERS + 1 {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for worker threads to start"
            );
            std::thread::yield_now();
        }
        go.store(true, Ordering::Release);
    });

    assert!(done.load(Ordering::Acquire));
    queue.drain_completed(PER_PRODUCER as u64);
    assert_eq!(delivered.load(Ordering::Acquire), TOTAL);

    let entries = log.lock().unwrap();
    assert_eq!(entries.len(), TOTAL);
    let unique: HashSet<usize> = entries.iter().copied().collect();
    assert_eq!(unique.len(), TOTAL);
}

#[test]
fn retire_queue_rechecks_watermark_and_fail_all_racing_active_drainer() {
    // 1. Advancing watermark from inside a callback (or concurrently while drain_ready is active)
    // must deliver entries for the higher watermark before the active drainer returns.
    let queue = Arc::new(RetireQueue::new());
    let slot2 = Arc::new(RetireSlot::new());

    #[derive(Debug)]
    struct AdvanceWatermarkNotify {
        queue: Arc<RetireQueue>,
        next_seq: u64,
    }

    impl RetireNotify for AdvanceWatermarkNotify {
        fn notify(&self, status: i32) {
            assert_eq!(status, 0);
            self.queue.drain_completed(self.next_seq);
        }
    }

    queue.arm_notify(
        1,
        Arc::new(AdvanceWatermarkNotify {
            queue: queue.clone(),
            next_seq: 2,
        }),
    );
    queue.arm_slot(2, slot2.clone());
    queue.drain_completed(1);
    assert!(slot2.arrived());
    assert_eq!(slot2.status(), Some(0));

    // 2. Concurrent `drain_completed` and `fail_all` racing an active drainer (and armers)
    // leaves zero stranded entries.
    let race_queue = Arc::new(RetireQueue::new());
    let ready = Arc::new(AtomicUsize::new(0));
    let go = Arc::new(AtomicBool::new(false));
    let deadline = Instant::now() + Duration::from_secs(10);

    struct ReleaseGo<'a>(&'a AtomicBool);
    impl Drop for ReleaseGo<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    const SLOTS: usize = 64;
    let slots: Vec<Arc<RetireSlot>> = (0..SLOTS).map(|_| Arc::new(RetireSlot::new())).collect();
    for (i, slot) in slots.iter().enumerate() {
        race_queue.arm_slot((i + 1) as u64, slot.clone());
    }

    std::thread::scope(|scope| {
        let _release = ReleaseGo(&go);
        let q1 = race_queue.clone();
        let r1 = ready.clone();
        let g1 = go.clone();
        scope.spawn(move || {
            r1.fetch_add(1, Ordering::AcqRel);
            while !g1.load(Ordering::Acquire) {
                assert!(Instant::now() < deadline, "drainer timed out at start gate");
                std::thread::yield_now();
            }
            for seq in 1..=(SLOTS as u64 / 2) {
                q1.drain_completed(seq);
            }
        });

        let q2 = race_queue.clone();
        let r2 = ready.clone();
        let g2 = go.clone();
        scope.spawn(move || {
            r2.fetch_add(1, Ordering::AcqRel);
            while !g2.load(Ordering::Acquire) {
                assert!(Instant::now() < deadline, "failer timed out at start gate");
                std::thread::yield_now();
            }
            q2.fail_all(POISONED_STATUS);
        });

        while ready.load(Ordering::Acquire) < 2 {
            assert!(
                Instant::now() < deadline,
                "main timed out waiting for threads"
            );
            std::thread::yield_now();
        }
        go.store(true, Ordering::Release);
    });

    // No extra drain call after threads join: every slot must already have arrived with 0 or
    // POISONED_STATUS.
    for (i, slot) in slots.iter().enumerate() {
        assert!(
            slot.arrived(),
            "slot {i} was stranded after drain/fail race"
        );
        let status = slot.status().unwrap();
        assert!(
            status == 0 || status == POISONED_STATUS,
            "unexpected status {status} on slot {i}"
        );
    }
}

#[test]
fn ticks_to_duration_handles_wraparound_and_periods() {
    assert_eq!(ticks_to_duration(100, 1100, 0, 1.0), Duration::ZERO);
    assert_eq!(
        ticks_to_duration(100, 1100, 64, 1.0),
        Duration::from_nanos(1000)
    );
    assert_eq!(
        ticks_to_duration(100, 200, 64, 10.0),
        Duration::from_nanos(1000)
    );
    // 32-bit timestamp wraparound: (0xFFFF_FFF0 -> 0x0000_0010) == 32 ticks.
    assert_eq!(
        ticks_to_duration(0xFFFF_FFF0, 0x0000_0010, 32, 1.0),
        Duration::from_nanos(32)
    );
    // 36-bit timestamp wraparound: 16 ticks across 2^36 boundary.
    let mask36 = (1u64 << 36) - 1;
    assert_eq!(
        ticks_to_duration(mask36 - 5, 10, 36, 2.0),
        Duration::from_nanos(32)
    );
    assert_eq!(ticks_to_duration(0, 100, 64, f32::NAN), Duration::ZERO);
    assert_eq!(ticks_to_duration(0, 100, 64, -1.0), Duration::ZERO);
    // Huge finite nanosecond count saturates cleanly to Duration::MAX instead of panicking.
    assert_eq!(ticks_to_duration(0, u64::MAX, 64, f32::MAX), Duration::MAX);
}

#[cfg(feature = "fake")]
#[test]
fn lane_enqueue_barrier_is_default_noop_on_fake_backend() {
    use crate::fake::FakeGpu;
    use crate::{Gpu, Lane, LaneEnqueue, Stream, StreamOptions, open_shared_lanes};
    use euhedral_graph::LaneId;

    let gpu = FakeGpu::new();
    let (_pool, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    streams[0].submit(|q| q.barrier()).unwrap();

    let shared = open_shared_lanes(&gpu, &[("b", StreamOptions::default())]).unwrap();
    let lane = shared.pool.lane(LaneId(0)).unwrap();
    lane.submit(|q| q.barrier()).unwrap();
    let ((), _marker) = lane.submit_marked(|q| q.barrier()).unwrap();
    gpu.run_until_idle();
}

#[test]
fn plan_memset_splits_aligned_unaligned_edges_and_rejects_overflow() {
    // Zero-length spans produce empty plans at any offset, including u64::MAX.
    for offset in [0u64, 1, 2, 3, 4, u64::MAX] {
        assert_eq!(
            plan_memset(offset, 0).unwrap(),
            MemsetPlan {
                head: None,
                body: None,
                tail: None,
            }
        );
    }

    // Overflowing offset + bytes is rejected with GpuError::Invalid.
    assert!(matches!(
        plan_memset(u64::MAX, 1),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        plan_memset(u64::MAX - 3, 4),
        Err(GpuError::Invalid(_))
    ));
    // Exact fit at u64::MAX succeeds and covers every byte without wrap.
    let top = plan_memset(u64::MAX - 9, 9).unwrap();
    assert_eq!(
        top.head.map_or(0, |s| s.size)
            + top.body.map_or(0, |s| s.size)
            + top.tail.map_or(0, |s| s.size),
        9
    );

    // Exhaustive matrix over all alignment residues (0..8) and sizes (1..24) plus large sizes.
    for offset in 0u64..8 {
        for bytes in (1u64..24).chain([64, 4095, 4096, 4097, 4099]) {
            let plan = plan_memset(offset, bytes).unwrap();
            let mut cursor = offset;
            let mut covered = 0u64;

            if let Some(head) = plan.head {
                assert_ne!(head.offset & 3, 0, "head must start unaligned");
                assert!((1..=3).contains(&head.size));
                assert_eq!(head.offset, cursor);
                cursor += head.size;
                covered += head.size;
                if plan.body.is_some() || plan.tail.is_some() {
                    assert_eq!(cursor & 3, 0, "head must align cursor for body/tail");
                }
            }
            if let Some(body) = plan.body {
                assert_eq!(body.offset & 3, 0, "body offset must be 4-byte aligned");
                assert_eq!(body.size & 3, 0, "body size must be a multiple of 4");
                assert!(body.size >= 4);
                assert_eq!(body.offset, cursor);
                cursor += body.size;
                covered += body.size;
            }
            if let Some(tail) = plan.tail {
                assert_eq!(tail.offset & 3, 0, "tail must start on a 4-byte boundary");
                assert!((1..=3).contains(&tail.size));
                assert_eq!(tail.offset, cursor);
                cursor += tail.size;
                covered += tail.size;
            }

            assert_eq!(covered, bytes, "plan must cover exact byte count");
            assert_eq!(cursor, offset + bytes);
        }
    }

    // Spot-check key boundary shapes explicitly.
    assert_eq!(
        plan_memset(0, 4).unwrap(),
        MemsetPlan {
            head: None,
            body: Some(MemsetSpan { offset: 0, size: 4 }),
            tail: None,
        }
    );
    assert_eq!(
        plan_memset(1, 3).unwrap(),
        MemsetPlan {
            head: Some(MemsetSpan { offset: 1, size: 3 }),
            body: None,
            tail: None,
        }
    );
    assert_eq!(
        plan_memset(1, 4).unwrap(),
        MemsetPlan {
            head: Some(MemsetSpan { offset: 1, size: 3 }),
            body: None,
            tail: Some(MemsetSpan { offset: 4, size: 1 }),
        }
    );
    assert_eq!(
        plan_memset(1, 8).unwrap(),
        MemsetPlan {
            head: Some(MemsetSpan { offset: 1, size: 3 }),
            body: Some(MemsetSpan { offset: 4, size: 4 }),
            tail: Some(MemsetSpan { offset: 8, size: 1 }),
        }
    );
}

#[derive(Debug)]
struct ArmedGatedChunk {
    id: usize,
    data: Vec<u8>,
    armed: Arc<AtomicBool>,
    entered: Arc<AtomicBool>,
    release: Arc<AtomicBool>,
    deadline: Instant,
}

impl CopyBackSource for ArmedGatedChunk {
    fn as_bytes(&self) -> &[u8] {
        if self.armed.load(Ordering::Acquire) {
            self.entered.store(true, Ordering::Release);
            while !self.release.load(Ordering::Acquire) {
                assert!(
                    Instant::now() < self.deadline,
                    "armed gated chunk {} timed out waiting for release",
                    self.id
                );
                std::thread::yield_now();
            }
        }
        &self.data
    }
}

#[test]
fn copy_back_chunk_new_validates_null_and_length_bounds() {
    // Zero-length chunk allows null destination pointer.
    // SAFETY: zero-length copy accesses no memory.
    let empty = unsafe {
        CopyBackChunk::new(
            TestChunk {
                id: 1,
                data: vec![1, 2, 3],
            },
            std::ptr::null_mut(),
            0,
        )
    }
    .unwrap();
    assert_eq!(empty.len(), 0);
    assert!(empty.is_empty());
    assert!(empty.dst().is_null());
    assert_eq!(empty.chunk().id, 1);
    assert_eq!(empty.into_chunk().id, 1);

    // Non-zero length with null pointer is refused.
    // SAFETY: rejected before any dereference.
    let null_err = unsafe {
        CopyBackChunk::new(
            TestChunk {
                id: 2,
                data: vec![1, 2, 3],
            },
            std::ptr::null_mut(),
            2,
        )
    }
    .unwrap_err();
    assert!(matches!(null_err, GpuError::Invalid(_)));

    // Length exceeding staging chunk capacity is refused.
    let mut dst = [0u8; 8];
    // SAFETY: `dst` is valid for 8 bytes; rejected before any dereference.
    let oob_err = unsafe {
        CopyBackChunk::new(
            TestChunk {
                id: 3,
                data: vec![1, 2, 3],
            },
            dst.as_mut_ptr(),
            4,
        )
    }
    .unwrap_err();
    assert!(
        matches!(oob_err, GpuError::Invalid(ref msg) if msg.contains('4') && msg.contains('3'))
    );

    // Valid non-zero chunk exposes exact getters.
    // SAFETY: `dst` stays live for the test and is not aliased.
    let valid = unsafe {
        CopyBackChunk::new(
            TestChunk {
                id: 4,
                data: vec![9, 8, 7],
            },
            dst.as_mut_ptr(),
            3,
        )
    }
    .unwrap();
    assert_eq!(valid.len(), 3);
    assert!(!valid.is_empty());
    assert_eq!(valid.dst(), dst.as_mut_ptr());
    assert_eq!(valid.chunk().id, 4);
    assert_eq!(valid.into_chunk().id, 4);
}

#[test]
fn copy_back_queue_ordered_and_out_of_order_completion_and_chunk_return() {
    let (mut producer, queue, mut returned_rx) = CopyBackQueue::<TestChunk>::new();
    assert_eq!(queue.visible_completed(), 0);
    assert!(!queue.has_pending());
    assert!(!queue.is_failed());

    // Fast path when empty advances visible_completed directly.
    assert_eq!(queue.drain_through(2), 2);
    assert_eq!(queue.visible_completed(), 2);

    // Multi-chunk ordered entries at seq 3 and seq 4.
    let mut dst3 = [0u8; 6];
    let mut dst4 = [0u8; 4];
    // SAFETY: `dst3` and `dst4` are live, disjoint, and remain valid until drained below.
    unsafe {
        producer.push(PendingCopyBack {
            seq: 3,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 10,
                        data: vec![1, 2, 3, 99],
                    },
                    dst3.as_mut_ptr(),
                    3,
                )
                .unwrap(),
                CopyBackChunk::new(
                    TestChunk {
                        id: 11,
                        data: vec![4, 5, 6],
                    },
                    dst3.as_mut_ptr().add(3),
                    3,
                )
                .unwrap(),
            ],
        });
        producer.push(PendingCopyBack {
            seq: 4,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 12,
                        data: vec![7, 8, 9, 10],
                    },
                    dst4.as_mut_ptr(),
                    4,
                )
                .unwrap(),
            ],
        });
    }
    assert!(queue.has_pending());

    // Partial drain through seq 3 copies only seq 3 and returns only chunks 10 and 11.
    assert_eq!(queue.drain_through(3), 3);
    assert_eq!(dst3, [1, 2, 3, 4, 5, 6]);
    assert_eq!(dst4, [0, 0, 0, 0]);
    let mut returned_ids = Vec::new();
    returned_rx.drain(|c| returned_ids.push(c.id), u64::MAX);
    assert_eq!(returned_ids, vec![10, 11]);
    assert!(queue.has_pending());

    // Drain through seq 4 completes the remaining entry.
    assert_eq!(queue.drain_through(4), 4);
    assert_eq!(dst4, [7, 8, 9, 10]);
    returned_rx.drain(|c| returned_ids.push(c.id), u64::MAX);
    assert_eq!(returned_ids, vec![10, 11, 12]);
    assert!(!queue.has_pending());

    // Out-of-order push: seq 8, then 6, then 7; seq 6 must not be blocked behind 8.
    let mut dst6 = [0u8; 2];
    let mut dst7 = [0u8; 2];
    let mut dst8 = [0u8; 2];
    // SAFETY: `dst6`, `dst7`, and `dst8` are live, disjoint, and drained before drop.
    unsafe {
        producer.push(PendingCopyBack {
            seq: 8,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 28,
                        data: vec![0x81, 0x82],
                    },
                    dst8.as_mut_ptr(),
                    2,
                )
                .unwrap(),
            ],
        });
        producer.push(PendingCopyBack {
            seq: 6,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 26,
                        data: vec![0x61, 0x62],
                    },
                    dst6.as_mut_ptr(),
                    2,
                )
                .unwrap(),
            ],
        });
        producer.push(PendingCopyBack {
            seq: 7,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 27,
                        data: vec![0x71, 0x72],
                    },
                    dst7.as_mut_ptr(),
                    2,
                )
                .unwrap(),
            ],
        });
    }

    assert_eq!(queue.drain_through(6), 6);
    assert_eq!(dst6, [0x61, 0x62]);
    assert_eq!(dst7, [0, 0]);
    assert_eq!(dst8, [0, 0]);

    assert_eq!(queue.drain_through(8), 8);
    assert_eq!(dst7, [0x71, 0x72]);
    assert_eq!(dst8, [0x81, 0x82]);
    assert!(!queue.has_pending());

    let mut ooo_ids = HashSet::new();
    returned_rx.drain(
        |c| {
            assert!(ooo_ids.insert(c.id));
        },
        u64::MAX,
    );
    assert_eq!(ooo_ids, HashSet::from([26, 27, 28]));
}

#[test]
fn copy_back_queue_fault_discard_never_overwrites_dst_and_returns_chunks() {
    let (mut producer, queue, mut returned_rx) = CopyBackQueue::<TestChunk>::new();
    let mut dst1 = [0xEEu8; 4];
    let mut dst2 = [0xEEu8; 4];
    let mut dst3 = [0xEEu8; 4];
    let mut dst4 = [0xEEu8; 4];

    // SAFETY: `dst1..dst3` are live, disjoint, and settled before drop.
    unsafe {
        producer.push(PendingCopyBack {
            seq: 1,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 1,
                        data: vec![0xAA; 4],
                    },
                    dst1.as_mut_ptr(),
                    4,
                )
                .unwrap(),
            ],
        });
        producer.push(PendingCopyBack {
            seq: 2,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 2,
                        data: vec![0xBB; 4],
                    },
                    dst2.as_mut_ptr(),
                    4,
                )
                .unwrap(),
            ],
        });
        producer.push(PendingCopyBack {
            seq: 3,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 3,
                        data: vec![0xCC; 4],
                    },
                    dst3.as_mut_ptr(),
                    4,
                )
                .unwrap(),
            ],
        });
    }

    // Complete seq 1 normally before the fault.
    assert_eq!(queue.drain_through(1), 1);
    assert_eq!(dst1, [0xAA; 4]);
    assert_eq!(dst2, [0xEE; 4]);
    assert_eq!(dst3, [0xEE; 4]);

    // Device fault discards seq 2 and seq 3 without touching dst2 or dst3.
    queue.discard_all();
    assert!(queue.is_failed());
    assert!(!queue.has_pending());
    assert_eq!(dst2, [0xEE; 4]);
    assert_eq!(dst3, [0xEE; 4]);

    // Late push after discard also returns its chunk without touching dst4.
    // SAFETY: `dst4` is live for this call (and will not be touched after `discard_all`).
    unsafe {
        producer.push(PendingCopyBack {
            seq: 4,
            chunks: vec![
                CopyBackChunk::new(
                    TestChunk {
                        id: 4,
                        data: vec![0xDD; 4],
                    },
                    dst4.as_mut_ptr(),
                    4,
                )
                .unwrap(),
            ],
        });
    }
    assert_eq!(dst4, [0xEE; 4]);

    // Subsequent drain_through does not advance visible_completed past 1 or touch dst.
    assert_eq!(queue.drain_through(100), 1);
    assert_eq!(dst2, [0xEE; 4]);
    assert_eq!(dst3, [0xEE; 4]);
    assert_eq!(dst4, [0xEE; 4]);

    let mut returned = HashSet::new();
    returned_rx.drain(
        |c| {
            assert!(returned.insert(c.id));
        },
        u64::MAX,
    );
    assert_eq!(returned, HashSet::from([1, 2, 3, 4]));
}

#[test]
fn copy_back_queue_drain_does_not_overtake_concurrent_push_and_hw_advance() {
    let deadline = Instant::now() + Duration::from_secs(10);
    let (mut producer, queue, mut returned_rx) = CopyBackQueue::<ArmedGatedChunk>::new();

    let mut dst1 = [0xEEu8; 4];
    let mut dst2 = [0xEEu8; 4];

    let armed1 = Arc::new(AtomicBool::new(false));
    let entered1 = Arc::new(AtomicBool::new(false));
    let release1 = Arc::new(AtomicBool::new(false));
    let armed2 = Arc::new(AtomicBool::new(false));
    let entered2 = Arc::new(AtomicBool::new(false));
    let release2 = Arc::new(AtomicBool::new(false));

    struct ReleasePair<'a>(&'a AtomicBool, &'a AtomicBool);
    impl Drop for ReleasePair<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
            self.1.store(true, Ordering::Release);
        }
    }

    // SAFETY: `dst1` stays live across the scope until drained.
    let seg1 = unsafe {
        CopyBackChunk::new(
            ArmedGatedChunk {
                id: 1,
                data: vec![0x11; 4],
                armed: armed1.clone(),
                entered: entered1.clone(),
                release: release1.clone(),
                deadline,
            },
            dst1.as_mut_ptr(),
            4,
        )
    }
    .unwrap();
    armed1.store(true, Ordering::Release);
    // SAFETY: `dst1` is live and unaliased until `visible_completed` reaches 1.
    unsafe {
        producer.push(PendingCopyBack {
            seq: 1,
            chunks: vec![seg1],
        });
    }

    std::thread::scope(|scope| {
        let _guard = ReleasePair(&release1, &release2);

        // Thread 1 drains seq 1 and pauses inside `copy_entry` (after `guard.ingest`).
        let q1 = queue.clone();
        let drainer = scope.spawn(move || q1.drain_through(1));

        while !entered1.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for drainer to enter seq 1 copy"
            );
            std::thread::yield_now();
        }

        // While Thread 1 is paused after `guard.ingest()`, push seq 2 and advance `max_hw` to 2.
        // SAFETY: `dst2` stays live across the scope until drained.
        let seg2 = unsafe {
            CopyBackChunk::new(
                ArmedGatedChunk {
                    id: 2,
                    data: vec![0x22; 4],
                    armed: armed2.clone(),
                    entered: entered2.clone(),
                    release: release2.clone(),
                    deadline,
                },
                dst2.as_mut_ptr(),
                4,
            )
        }
        .unwrap();
        armed2.store(true, Ordering::Release);
        // SAFETY: `dst2` is live and unaliased until `visible_completed` reaches 2.
        unsafe {
            producer.push(PendingCopyBack {
                seq: 2,
                chunks: vec![seg2],
            });
        }
        // Contended poller sets `max_hw = 2` and must return `0` (not `2`).
        assert_eq!(queue.drain_through(2), 0);
        assert_eq!(queue.visible_completed(), 0);
        assert_eq!(dst2, [0xEE; 4]);

        // Release seq 1: Thread 1 finishes seq 1, publishes `visible_completed = 1` (never 2),
        // then loops to ingest seq 2 and pauses inside seq 2's copy.
        release1.store(true, Ordering::Release);
        while !entered2.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for drainer to loop and enter seq 2 copy"
            );
            std::thread::yield_now();
        }

        // With `max_hw == 2` and seq 2 mid-copy, `visible_completed` MUST remain 1 until `dst2` is written.
        assert_eq!(queue.visible_completed(), 1);
        assert_eq!(dst1, [0x11; 4]);
        assert_eq!(dst2, [0xEE; 4]);

        release2.store(true, Ordering::Release);
        assert_eq!(drainer.join().unwrap(), 2);
    });

    assert_eq!(queue.visible_completed(), 2);
    assert_eq!(dst1, [0x11; 4]);
    assert_eq!(dst2, [0x22; 4]);
    let mut returned = HashSet::new();
    returned_rx.drain(
        |c| {
            assert!(returned.insert(c.id));
        },
        u64::MAX,
    );
    assert_eq!(returned, HashSet::from([1, 2]));
}

#[test]
fn copy_back_queue_discard_all_prevents_fast_path_and_concurrent_drain_from_advancing_visible() {
    let deadline = Instant::now() + Duration::from_secs(10);

    struct ReleaseFlag<'a>(&'a AtomicBool);
    impl Drop for ReleaseFlag<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    // 1. Deterministic gated test: while Thread 1 is paused copying seq 1, Thread 2 calls
    // `discard_all()` (setting FAILED_BIT and waiting for Thread 1 to exit). Concurrent and
    // post-discard `drain_through` calls must NEVER advance `visible_completed` past discarded seq 2.
    let (mut producer, queue, mut returned_rx) = CopyBackQueue::<ArmedGatedChunk>::new();
    let armed = Arc::new(AtomicBool::new(false));
    let entered = Arc::new(AtomicBool::new(false));
    let release = Arc::new(AtomicBool::new(false));
    let mut dst1 = [0xEEu8; 4];
    let mut dst2 = [0xEEu8; 4];

    // SAFETY: `dst1` stays live across the scope until drained/discarded.
    let seg1 = unsafe {
        CopyBackChunk::new(
            ArmedGatedChunk {
                id: 1,
                data: vec![0x11; 4],
                armed: armed.clone(),
                entered: entered.clone(),
                release: release.clone(),
                deadline,
            },
            dst1.as_mut_ptr(),
            4,
        )
    }
    .unwrap();
    // SAFETY: `dst2` stays live across the scope until drained/discarded.
    let seg2 = unsafe {
        CopyBackChunk::new(
            ArmedGatedChunk {
                id: 2,
                data: vec![0x22; 4],
                armed: Arc::new(AtomicBool::new(false)),
                entered: Arc::new(AtomicBool::new(false)),
                release: Arc::new(AtomicBool::new(true)),
                deadline,
            },
            dst2.as_mut_ptr(),
            4,
        )
    }
    .unwrap();
    armed.store(true, Ordering::Release);
    // SAFETY: `dst1` and `dst2` are live and unaliased until `discard_all` returns.
    unsafe {
        producer.push(PendingCopyBack {
            seq: 1,
            chunks: vec![seg1],
        });
        producer.push(PendingCopyBack {
            seq: 2,
            chunks: vec![seg2],
        });
    }

    std::thread::scope(|scope| {
        let _guard = ReleaseFlag(&release);
        let q_drain = queue.clone();
        let t_drain = scope.spawn(move || q_drain.drain_through(2));

        while !entered.load(Ordering::Acquire) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for drainer to enter seq 1"
            );
            std::thread::yield_now();
        }

        let q_fail = queue.clone();
        let t_fail = scope.spawn(move || q_fail.discard_all());

        while !queue.is_failed() {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for discard_all to set FAILED_BIT"
            );
            std::thread::yield_now();
        }

        // Concurrent drain_through while FAILED_BIT is set must not advance visible_completed.
        assert_eq!(queue.drain_through(10), 0);

        release.store(true, Ordering::Release);
        assert_eq!(t_drain.join().unwrap(), 0);
        t_fail.join().unwrap();
    });

    assert!(queue.is_failed());
    assert!(!queue.has_pending());
    assert_eq!(dst2, [0xEE; 4], "discarded seq 2 must never touch dst2");
    assert_eq!(queue.visible_completed(), 0);
    // Even after pending count drops to 0, FAILED_BIT keeps the fast path permanently closed.
    assert_eq!(queue.drain_through(100), 0);
    assert_eq!(queue.visible_completed(), 0);

    let mut returned = HashSet::new();
    returned_rx.drain(
        |c| {
            assert!(returned.insert(c.id));
        },
        u64::MAX,
    );
    assert_eq!(returned, HashSet::from([1, 2]));

    // 2. Repeated concurrent `discard_all` vs `drain_through` race: if `dst` was not written
    // (entry was discarded), `visible_completed` must NEVER reach `seq`.
    for round in 0..64usize {
        let (mut prod, q, mut rx) = CopyBackQueue::<TestChunk>::new();
        let mut dst = [0xEEu8; 16];
        // SAFETY: `dst` stays live until threads join and is unaliased.
        unsafe {
            prod.push(PendingCopyBack {
                seq: 1,
                chunks: vec![
                    CopyBackChunk::new(
                        TestChunk {
                            id: round,
                            data: vec![0x77; 16],
                        },
                        dst.as_mut_ptr(),
                        16,
                    )
                    .unwrap(),
                ],
            });
        }

        let start = Arc::new(AtomicBool::new(false));
        let ready = Arc::new(AtomicUsize::new(0));
        std::thread::scope(|scope| {
            let _rel = ReleaseFlag(&start);
            let q1 = q.clone();
            let s1 = start.clone();
            let r1 = ready.clone();
            scope.spawn(move || {
                r1.fetch_add(1, Ordering::AcqRel);
                while !s1.load(Ordering::Acquire) {
                    std::thread::yield_now();
                }
                q1.discard_all();
            });

            let q2 = q.clone();
            let s2 = start.clone();
            let r2 = ready.clone();
            scope.spawn(move || {
                r2.fetch_add(1, Ordering::AcqRel);
                while !s2.load(Ordering::Acquire) {
                    std::thread::yield_now();
                }
                let _ = q2.drain_through(1);
            });

            while ready.load(Ordering::Acquire) < 2 {
                assert!(Instant::now() < deadline, "race round {round} timed out");
                std::thread::yield_now();
            }
            start.store(true, Ordering::Release);
        });

        let vis = q.visible_completed();
        if vis >= 1 {
            assert_eq!(
                dst, [0x77; 16],
                "round {round}: visible_completed advanced to {vis} without copying dst!"
            );
        }
        let mut count = 0usize;
        rx.drain(|_| count += 1, u64::MAX);
        assert_eq!(count, 1);
    }
}

#[test]
fn copy_back_queue_concurrent_drain_publishes_bytes_before_visible_completed() {
    const ENTRIES: usize = 128;
    const BYTES: usize = 64;
    const POLLERS: usize = 4;

    let (mut producer, queue, mut returned_rx) = CopyBackQueue::<TestChunk>::new();
    let issued = Arc::new(AtomicU64::new(0));
    let ready = Arc::new(AtomicUsize::new(0));
    let go = Arc::new(AtomicBool::new(false));
    let deadline = Instant::now() + Duration::from_secs(10);

    // Distinct destination buffers owned for the entire scope; each buffer is written once by
    // CopyBackQueue before `visible_completed` reaches its sequence, then read by all pollers.
    let mut bufs: Vec<Box<[u8; BYTES]>> = (0..ENTRIES).map(|_| Box::new([0u8; BYTES])).collect();
    let ptrs: Vec<usize> = bufs.iter_mut().map(|b| b.as_mut_ptr() as usize).collect();
    let ptrs = Arc::new(ptrs);

    struct ReleaseGo<'a>(&'a AtomicBool);
    impl Drop for ReleaseGo<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    std::thread::scope(|scope| {
        let _release = ReleaseGo(&go);

        // Single producer mimics VulkanQueue: push CopyBack BEFORE publishing `issued` with Release.
        let pi = issued.clone();
        let pr = ready.clone();
        let pg = go.clone();
        let pp = ptrs.clone();
        scope.spawn(move || {
            pr.fetch_add(1, Ordering::AcqRel);
            while !pg.load(Ordering::Acquire) {
                assert!(
                    Instant::now() < deadline,
                    "producer timed out at start gate"
                );
                std::thread::yield_now();
            }
            for i in 0..ENTRIES {
                let seq = (i + 1) as u64;
                let fill = ((i as u8).wrapping_mul(37)).wrapping_add(1);
                // SAFETY: `bufs[i]` is live across the scope, disjoint from all other buffers, and
                // `pi.store(seq, Release)` happens strictly after `push`.
                unsafe {
                    let seg = CopyBackChunk::new(
                        TestChunk {
                            id: i,
                            data: vec![fill; BYTES],
                        },
                        pp[i] as *mut u8,
                        BYTES,
                    )
                    .unwrap();
                    producer.push(PendingCopyBack {
                        seq,
                        chunks: vec![seg],
                    });
                }
                pi.store(seq, Ordering::Release);
            }
        });

        // Concurrent pollers drain and immediately verify every byte <= visible_completed.
        for _ in 0..POLLERS {
            let q = queue.clone();
            let iss = issued.clone();
            let r = ready.clone();
            let g = go.clone();
            let p = ptrs.clone();
            scope.spawn(move || {
                r.fetch_add(1, Ordering::AcqRel);
                while !g.load(Ordering::Acquire) {
                    assert!(Instant::now() < deadline, "poller timed out at start gate");
                    std::thread::yield_now();
                }
                let mut verified = 0u64;
                while verified < ENTRIES as u64 {
                    assert!(
                        Instant::now() < deadline,
                        "poller timed out waiting for visible_completed to reach {ENTRIES}"
                    );
                    let hw = iss.load(Ordering::Acquire);
                    let vis = q.drain_through(hw);
                    while verified < vis {
                        let idx = verified as usize;
                        let expected = ((idx as u8).wrapping_mul(37)).wrapping_add(1);
                        // SAFETY: `vis > idx` synchronizes-with `visible_completed.fetch_max(..., Release)`
                        // which happened after `copy_nonoverlapping` finished writing `bufs[idx]`.
                        let slice =
                            unsafe { std::slice::from_raw_parts(p[idx] as *const u8, BYTES) };
                        assert!(
                            slice.iter().all(|&b| b == expected),
                            "visibility violation at seq {}: expected 0x{:02x}, got {:?}",
                            idx + 1,
                            expected,
                            &slice[..4]
                        );
                        verified += 1;
                    }
                    std::thread::yield_now();
                }
            });
        }

        while ready.load(Ordering::Acquire) < POLLERS + 1 {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for worker threads"
            );
            std::thread::yield_now();
        }
        go.store(true, Ordering::Release);
    });

    assert_eq!(queue.visible_completed(), ENTRIES as u64);
    assert!(!queue.has_pending());
    let mut returned = HashSet::new();
    returned_rx.drain(
        |c| {
            assert!(returned.insert(c.id), "duplicate chunk {}", c.id);
        },
        u64::MAX,
    );
    assert_eq!(returned.len(), ENTRIES);
    // Keep `bufs` alive until after scope exits.
    assert_eq!(bufs.len(), ENTRIES);
}

#[test]
fn validate_spirv_accepts_valid_headers_and_rejects_malformed_images() {
    assert_eq!(SPIRV_MAGIC, 0x0723_0203);

    // Empty and truncated (< 20 bytes) images are refused.
    assert!(matches!(validate_spirv(&[]), Err(GpuError::Invalid(_))));
    assert!(matches!(
        validate_spirv(&SPIRV_MAGIC.to_le_bytes()),
        Err(GpuError::Invalid(_))
    ));
    let mut short_16 = Vec::new();
    for word in [SPIRV_MAGIC, 0x0001_0500, 0, 1] {
        short_16.extend_from_slice(&word.to_le_bytes());
    }
    assert!(matches!(
        validate_spirv(&short_16),
        Err(GpuError::Invalid(_))
    ));

    // Valid minimal 5-word (20-byte) SPIR-V header succeeds.
    let header_words = [SPIRV_MAGIC, 0x0001_0500, 0, 8, 0];
    let mut header_bytes = Vec::new();
    for word in header_words {
        header_bytes.extend_from_slice(&word.to_le_bytes());
    }
    assert_eq!(validate_spirv(&header_bytes).unwrap(), header_words);

    // Non-4-byte-multiple lengths (21, 22, 23 bytes) are refused.
    for extra in 1..4 {
        let mut unaligned = header_bytes.clone();
        unaligned.resize(header_bytes.len() + extra, 0);
        assert!(matches!(
            validate_spirv(&unaligned),
            Err(GpuError::Invalid(_))
        ));
    }

    // Wrong magic (zero and byte-swapped big-endian magic) is refused.
    for bad_magic in [0u32, SPIRV_MAGIC.swap_bytes()] {
        let mut bad = Vec::new();
        for word in [bad_magic, 0x0001_0500, 0, 1, 0] {
            bad.extend_from_slice(&word.to_le_bytes());
        }
        assert!(matches!(validate_spirv(&bad), Err(GpuError::Invalid(_))));
    }

    // Multi-word binary unpacks all little-endian words cleanly.
    let multi = [SPIRV_MAGIC, 0x0001_0500, 0, 4, 0, (2 << 16) | 17, 1];
    let mut multi_bytes = Vec::new();
    for word in multi {
        multi_bytes.extend_from_slice(&word.to_le_bytes());
    }
    assert_eq!(validate_spirv(&multi_bytes).unwrap(), multi);
}

#[test]
fn parse_compute_entry_points_handles_names_non_compute_models_and_malformed_streams() {
    fn encode_entry_point(exec_model: u32, id: u32, name: &[u8], interface: &[u32]) -> Vec<u32> {
        let name_words = name.len().div_ceil(4);
        let word_count = 3 + name_words + interface.len();
        let mut out = vec![((word_count as u32) << 16) | 15, exec_model, id];
        let mut padded = name.to_vec();
        padded.resize(name_words * 4, 0);
        for chunk in padded.as_chunks::<4>().0 {
            out.push(u32::from_le_bytes(*chunk));
        }
        out.extend_from_slice(interface);
        out
    }

    let mut words = vec![SPIRV_MAGIC, 0x0001_0500, 0, 16, 0];
    // Vertex shader entry point (exec_model = 0) should be ignored.
    words.extend(encode_entry_point(0, 1, b"vs_main\0", &[]));
    // Two GLCompute entry points (exec_model = 5).
    words.extend(encode_entry_point(5, 2, b"add_const\0", &[10, 11]));
    words.extend(encode_entry_point(5, 3, b"main\0", &[10]));
    assert_eq!(
        parse_compute_entry_points(&words).unwrap(),
        vec!["add_const".to_owned(), "main".to_owned()]
    );

    // Header-only stream has zero compute entry points; < 5 words is refused.
    assert!(
        parse_compute_entry_points(&[SPIRV_MAGIC, 0x0001_0500, 0, 1, 0])
            .unwrap()
            .is_empty()
    );
    assert!(matches!(
        parse_compute_entry_points(&[SPIRV_MAGIC, 0x0001_0500]),
        Err(GpuError::Invalid(_))
    ));

    // Duplicate GLCompute entry point names are refused.
    let mut dup = vec![SPIRV_MAGIC, 0x0001_0500, 0, 8, 0];
    dup.extend(encode_entry_point(5, 2, b"main\0", &[]));
    dup.extend(encode_entry_point(5, 3, b"main\0", &[]));
    assert!(matches!(
        parse_compute_entry_points(&dup),
        Err(GpuError::Invalid(ref msg)) if msg.contains("duplicate")
    ));

    // Zero word_count instruction is refused.
    assert!(matches!(
        parse_compute_entry_points(&[SPIRV_MAGIC, 0x0001_0500, 0, 1, 0, 0]),
        Err(GpuError::Invalid(_))
    ));

    // Truncated instruction past end of stream is refused.
    assert!(matches!(
        parse_compute_entry_points(&[SPIRV_MAGIC, 0x0001_0500, 0, 1, 0, (4 << 16) | 17, 1]),
        Err(GpuError::Invalid(_))
    ));

    // Unterminated OpEntryPoint string is refused.
    let mut unterminated = vec![SPIRV_MAGIC, 0x0001_0500, 0, 4, 0];
    unterminated.extend(encode_entry_point(5, 2, b"abcd", &[]));
    assert!(matches!(
        parse_compute_entry_points(&unterminated),
        Err(GpuError::Invalid(_))
    ));

    // Invalid UTF-8 in OpEntryPoint name is refused.
    let mut bad_utf8 = vec![SPIRV_MAGIC, 0x0001_0500, 0, 4, 0];
    bad_utf8.extend(encode_entry_point(5, 2, &[0xFF, 0xFE, 0], &[]));
    assert!(matches!(
        parse_compute_entry_points(&bad_utf8),
        Err(GpuError::Invalid(_))
    ));
}

#[test]
fn vulkan_args_mode_discriminants_and_kernel_options_validation() {
    // Explicit discriminant round-trip.
    assert_eq!(VulkanArgsMode::default(), VulkanArgsMode::PushConstants);
    assert_eq!(VulkanArgsMode::PushConstants as u8, 0);
    assert_eq!(VulkanArgsMode::IndirectBuffer as u8, 1);
    assert_eq!(VulkanArgsMode::PushConstants.code(), 0);
    assert_eq!(VulkanArgsMode::IndirectBuffer.code(), 1);
    assert_eq!(
        VulkanArgsMode::from_code(0),
        Some(VulkanArgsMode::PushConstants)
    );
    assert_eq!(
        VulkanArgsMode::from_code(1),
        Some(VulkanArgsMode::IndirectBuffer)
    );
    assert_eq!(VulkanArgsMode::from_code(2), None);
    assert_eq!(VulkanArgsMode::from_code(u8::MAX), None);

    // Defaults validate cleanly with empty specialization map.
    let defaults = VulkanKernelOptions::default();
    assert_eq!(defaults.args_mode, VulkanArgsMode::PushConstants);
    assert_eq!(defaults.local_size, None);
    assert_eq!(defaults.local_size_spec_ids, None);
    assert!(defaults.specializations.is_empty());
    defaults.validate().unwrap();
    let (entries, data) = defaults.build_specialization_data().unwrap();
    assert!(entries.is_empty());
    assert!(data.is_empty());

    // Builders pack explicit specialization constants and LocalSizeId entries accurately.
    let opts = VulkanKernelOptions::default()
        .with_args_mode(VulkanArgsMode::IndirectBuffer)
        .with_local_size(Dim3::new(64, 2, 1))
        .with_local_size_spec_ids(0, 1, 2)
        .with_specialization(VulkanSpecializationEntry::from_u32(10, 42))
        .with_specialization(VulkanSpecializationEntry::from_i32(11, -7))
        .with_specialization(VulkanSpecializationEntry::from_f32(12, 1.5))
        .with_specialization(VulkanSpecializationEntry::from_bytes(13, vec![1, 2]));
    opts.validate().unwrap();
    let (entries, data) = opts.build_specialization_data().unwrap();
    assert_eq!(entries.len(), 7);
    assert_eq!(entries[0].constant_id, 10);
    assert_eq!(entries[0].offset, 0);
    assert_eq!(entries[0].size, 4);
    assert_eq!(&data[0..4], &42u32.to_ne_bytes());

    assert_eq!(entries[1].constant_id, 11);
    assert_eq!(entries[1].offset, 4);
    assert_eq!(entries[1].size, 4);
    assert_eq!(&data[4..8], &(-7i32).to_ne_bytes());

    assert_eq!(entries[2].constant_id, 12);
    assert_eq!(entries[2].offset, 8);
    assert_eq!(entries[2].size, 4);
    assert_eq!(&data[8..12], &1.5f32.to_ne_bytes());

    assert_eq!(entries[3].constant_id, 13);
    assert_eq!(entries[3].offset, 12);
    assert_eq!(entries[3].size, 2);
    assert_eq!(&data[12..14], &[1, 2]);

    assert_eq!(entries[4].constant_id, 0);
    assert_eq!(entries[4].offset, 14);
    assert_eq!(entries[4].size, 4);
    assert_eq!(&data[14..18], &64u32.to_ne_bytes());

    assert_eq!(entries[5].constant_id, 1);
    assert_eq!(entries[5].offset, 18);
    assert_eq!(entries[5].size, 4);
    assert_eq!(&data[18..22], &2u32.to_ne_bytes());

    assert_eq!(entries[6].constant_id, 2);
    assert_eq!(entries[6].offset, 22);
    assert_eq!(entries[6].size, 4);
    assert_eq!(&data[22..26], &1u32.to_ne_bytes());

    // Zero local_size dimensions are rejected.
    for bad_dim in [Dim3::new(0, 1, 1), Dim3::new(1, 0, 1), Dim3::new(1, 1, 0)] {
        assert!(matches!(
            VulkanKernelOptions::default()
                .with_local_size(bad_dim)
                .validate(),
            Err(GpuError::Invalid(_))
        ));
    }

    // local_size_spec_ids without local_size is rejected.
    assert!(matches!(
        VulkanKernelOptions::default()
            .with_local_size_spec_ids(0, 1, 2)
            .validate(),
        Err(GpuError::Invalid(_))
    ));

    // Duplicate constant_id inside local_size_spec_ids is rejected.
    assert!(matches!(
        VulkanKernelOptions::default()
            .with_local_size(Dim3::x(32))
            .with_local_size_spec_ids(0, 0, 2)
            .validate(),
        Err(GpuError::Invalid(_))
    ));

    // Duplicate constant_id between explicit specializations is rejected.
    assert!(matches!(
        VulkanKernelOptions::default()
            .with_specialization(VulkanSpecializationEntry::from_u32(5, 1))
            .with_specialization(VulkanSpecializationEntry::from_u32(5, 2))
            .validate(),
        Err(GpuError::Invalid(_))
    ));

    // Duplicate constant_id colliding between explicit and local_size_spec_ids is rejected.
    assert!(matches!(
        VulkanKernelOptions::default()
            .with_local_size(Dim3::x(32))
            .with_local_size_spec_ids(0, 1, 2)
            .with_specialization(VulkanSpecializationEntry::from_u32(1, 99))
            .validate(),
        Err(GpuError::Invalid(_))
    ));

    // Empty specialization payload is rejected.
    assert!(matches!(
        VulkanKernelOptions::default()
            .with_specialization(VulkanSpecializationEntry::from_bytes(7, Vec::new()))
            .validate(),
        Err(GpuError::Invalid(_))
    ));
}

#[test]
fn segment_builder_same_stream_order_emits_inline_barrier_without_splitting() {
    use super::graph::{GraphOp, SegmentBuilder};

    let mut b = SegmentBuilder::new(2).unwrap();
    b.push_op(0, GraphOp::Launch { launch_idx: 0 }).unwrap();
    b.order(0, 0).unwrap();
    b.push_op(0, GraphOp::Launch { launch_idx: 1 }).unwrap();

    let (segments, counts) = b.finalize();
    assert_eq!(counts, vec![1, 0]);
    assert_eq!(segments.len(), 1);
    assert_eq!(segments[0].stream, 0);
    assert_eq!(segments[0].stream_seg_idx, 0);
    assert!(segments[0].wait_edges.is_empty());
    assert_eq!(segments[0].ops.len(), 3);
    assert!(matches!(
        segments[0].ops[0],
        GraphOp::Launch { launch_idx: 0 }
    ));
    assert!(matches!(
        segments[0].ops[1],
        GraphOp::Barrier(b) if b == MemoryBarrier::full()
    ));
    assert!(matches!(
        segments[0].ops[2],
        GraphOp::Launch { launch_idx: 1 }
    ));
}

#[test]
fn segment_builder_cross_stream_order_splits_in_topological_order_and_propagates_transitively() {
    use super::graph::{GraphOp, SegmentBuilder, SegmentEdge};

    // Ping-pong 0 -> 1 -> 0: three segments in topological order.
    let mut ping = SegmentBuilder::new(2).unwrap();
    ping.push_op(0, GraphOp::Launch { launch_idx: 0 }).unwrap();
    ping.order(0, 1).unwrap();
    ping.push_op(1, GraphOp::Launch { launch_idx: 1 }).unwrap();
    ping.order(1, 0).unwrap();
    ping.push_op(0, GraphOp::Launch { launch_idx: 2 }).unwrap();
    let (segs, counts) = ping.finalize();
    assert_eq!(counts, vec![2, 1]);
    assert_eq!(segs.len(), 3);
    assert_eq!((segs[0].stream, segs[0].stream_seg_idx), (0, 0));
    assert!(segs[0].wait_edges.is_empty());
    assert_eq!((segs[1].stream, segs[1].stream_seg_idx), (1, 0));
    assert_eq!(
        segs[1].wait_edges,
        vec![SegmentEdge {
            src_stream: 0,
            src_signal_ordinal: 1,
        }]
    );
    assert_eq!((segs[2].stream, segs[2].stream_seg_idx), (0, 1));
    assert_eq!(
        segs[2].wait_edges,
        vec![SegmentEdge {
            src_stream: 1,
            src_signal_ordinal: 1,
        }]
    );

    // Transitive ordering through an empty middle stream: 0 -> 1 (empty) -> 2.
    let mut trans = SegmentBuilder::new(3).unwrap();
    trans.push_op(0, GraphOp::Launch { launch_idx: 0 }).unwrap();
    trans.order(0, 1).unwrap();
    trans.order(1, 2).unwrap();
    trans.push_op(2, GraphOp::Launch { launch_idx: 1 }).unwrap();
    let (segs, counts) = trans.finalize();
    assert_eq!(counts, vec![1, 0, 1]);
    assert_eq!(segs.len(), 2);
    assert_eq!((segs[0].stream, segs[0].stream_seg_idx), (0, 0));
    assert_eq!((segs[1].stream, segs[1].stream_seg_idx), (2, 0));
    assert_eq!(
        segs[1].wait_edges,
        vec![SegmentEdge {
            src_stream: 0,
            src_signal_ordinal: 1,
        }]
    );

    // Target stream with prior independent work flushes before attaching wait edges.
    let mut split_target = SegmentBuilder::new(2).unwrap();
    split_target
        .push_op(0, GraphOp::Launch { launch_idx: 0 })
        .unwrap();
    split_target
        .push_op(1, GraphOp::Launch { launch_idx: 1 })
        .unwrap();
    split_target.order(0, 1).unwrap();
    split_target
        .push_op(1, GraphOp::Launch { launch_idx: 2 })
        .unwrap();
    let (segs, counts) = split_target.finalize();
    assert_eq!(counts, vec![1, 2]);
    assert_eq!(segs.len(), 3);
    assert!(segs[0].wait_edges.is_empty());
    assert!(segs[1].wait_edges.is_empty());
    assert_eq!((segs[2].stream, segs[2].stream_seg_idx), (1, 1));
    assert_eq!(
        segs[2].wait_edges,
        vec![SegmentEdge {
            src_stream: 0,
            src_signal_ordinal: 1,
        }]
    );
}

#[test]
fn segment_builder_rejects_zero_streams_and_out_of_range_indices() {
    use super::graph::{GraphOp, SegmentBuilder};

    assert!(matches!(SegmentBuilder::new(0), Err(GpuError::Invalid(_))));
    let mut b = SegmentBuilder::new(2).unwrap();
    assert!(matches!(
        b.push_op(2, GraphOp::Launch { launch_idx: 0 }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(b.order(0, 2), Err(GpuError::Invalid(_))));
    assert!(matches!(b.order(2, 0), Err(GpuError::Invalid(_))));
    assert!(matches!(b.order(2, 2), Err(GpuError::Invalid(_))));
}

#[test]
fn shape_hasher_vulkan_barriers_orders_and_args_stability() {
    use crate::args::{Args, Launch};
    use crate::shape::{CopyKind, ShapeHasher};

    let build = |barrier: Option<MemoryBarrier>, order_self: bool, arg_val: u32| {
        let mut h = ShapeHasher::default();
        h.streams(2);
        let args = Args::new().device(0x1000).arg(arg_val);
        h.launch(0, 7, &Launch::linear(64, 64), args.layout());
        if let Some(b) = barrier {
            h.barrier(
                0,
                b.src_stage.as_raw(),
                b.src_access.as_raw(),
                b.dst_stage.as_raw(),
                b.dst_access.as_raw(),
            );
        }
        if order_self {
            h.order(0, 0);
        }
        h.order(0, 1);
        h.copy(1, CopyKind::OnDevice, 0x2000, 0x1000, 64);
        h.finish()
    };

    // Different argument values with identical layout keep the exact same shape fingerprint.
    assert_eq!(
        build(Some(MemoryBarrier::compute_to_compute()), false, 1),
        build(Some(MemoryBarrier::compute_to_compute()), false, 999)
    );
    // Changing barrier presence, barrier masks, or same-stream order changes the fingerprint.
    assert_ne!(
        build(Some(MemoryBarrier::compute_to_compute()), false, 1),
        build(None, false, 1)
    );
    assert_ne!(
        build(Some(MemoryBarrier::compute_to_compute()), false, 1),
        build(Some(MemoryBarrier::full()), false, 1)
    );
    assert_ne!(
        build(Some(MemoryBarrier::compute_to_compute()), false, 1),
        build(Some(MemoryBarrier::compute_to_compute()), true, 1)
    );
}
