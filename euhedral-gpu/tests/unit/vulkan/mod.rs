use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_graph::RetireSlot;
use euhedral_memory::vulkan::{StagingRingOptions, VulkanDeviceOptions, VulkanError, vk};

use super::error::{note_fault, note_unrecoverable};
use super::stream::ticks_to_duration;
use super::*;
use crate::{GpuError, POISONED_STATUS, Poison, RetireNotify};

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
    assert_send::<VulkanStream>();
    assert_send::<VulkanGraph>();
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
