//! Live-device integration tests for the Vulkan 1.2+ GPU backend (skipped, passing, when no
//! Vulkan loader, ICD, or Vulkan 1.2+ device is present unless `EUHEDRAL_VULKAN_REQUIRED` is set).
#![cfg(feature = "vulkan")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration test fixtures synchronize worker threads and bounded hang guards"
)]

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::impls::DefaultExecutor;
use euhedral_gpu::vulkan::{
    MemoryBarrier, VulkanGpu, VulkanGpuOptions, VulkanModule, VulkanStream, vk,
};
use euhedral_gpu::{
    Enqueue, Gpu, GpuError, GraphHold, Lane, LaneEnqueue, LaneStream, Module, RetireNotify,
    RetirePool, RetirePoolSpec, Stream, StreamOptions, open_shared_lanes, retire_into,
};
use euhedral_graph::{LaneControl, LaneId, Marker, RetireSlot, Timeline};
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::util::CpuSet;
use euhedral_memory::vulkan::{VulkanDevice, VulkanDeviceOptions, VulkanError};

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

struct DropCounter(Arc<AtomicUsize>);

impl Drop for DropCounter {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::AcqRel);
    }
}

#[derive(Debug)]
struct StatusNotify {
    fired: Arc<AtomicBool>,
    status: Arc<AtomicI32>,
}

impl RetireNotify for StatusNotify {
    fn notify(&self, status: i32) {
        self.status.store(status, Ordering::Release);
        self.fired.store(true, Ordering::Release);
    }
}

#[test]
fn open_lanes_exposes_handles_attributes_and_raw_stream_command_buffer() {
    let options = VulkanGpuOptions::default();
    let Some(gpu) = open_gpu(&options) else {
        return;
    };

    assert_eq!(gpu.poisoned(), None);
    assert!(!gpu.is_device_lost());
    assert_eq!(gpu.options(), &options);
    assert_ne!(gpu.raw_instance().handle(), vk::Instance::null());
    assert_ne!(gpu.raw_physical_device(), vk::PhysicalDevice::null());
    assert_ne!(gpu.raw_device().handle(), vk::Device::null());
    assert!(gpu.submit_gate(vk::Queue::null()).is_none());
    let _entry = gpu.raw_entry();
    let _dev = gpu.device();

    let attrs = gpu.attributes();
    assert!(attrs.multiprocessors >= 1);
    assert!(attrs.max_shared_memory_per_block_optin >= 1);
    assert!(attrs.max_threads_per_multiprocessor >= 1);
    assert!(attrs.max_resident_threads() >= 1);

    let (lanes, mut streams) = gpu
        .open_lanes(&["compute", "copy"], StreamOptions::default())
        .unwrap();
    assert_eq!(lanes.len(), 2);
    assert_eq!(streams.len(), 2);

    for (idx, stream) in streams.iter().enumerate() {
        assert_eq!(stream.lane(), LaneId(idx as u16));
        assert_ne!(stream.raw_queue(), vk::Queue::null());
        assert!(gpu.submit_gate(stream.raw_queue()).is_some());
        assert_eq!(
            stream.queue_family_index(),
            gpu.device().compute_queue_family()
        );
        assert_ne!(stream.raw_timeline_semaphore(), vk::Semaphore::null());

        let shared = stream.shared();
        assert_eq!(shared.raw_queue(), stream.raw_queue());
        assert_eq!(shared.queue_family_index(), stream.queue_family_index());
        assert_eq!(shared.queue_index(), stream.queue_index());
        assert_eq!(
            shared.raw_timeline_semaphore(),
            stream.raw_timeline_semaphore()
        );
    }

    let lent_cmd = streams[0]
        .submit(|q| {
            let raw = q
                .raw_stream()
                .expect("VulkanEnqueue lends vk::CommandBuffer");
            let cmd = raw.as_raw();
            q.barrier()?;
            q.memory_barrier(MemoryBarrier::compute_to_compute())?;
            Ok(cmd)
        })
        .unwrap();
    assert_ne!(lent_cmd, vk::CommandBuffer::null());

    let done = streams[0].mark().unwrap();
    wait_until("open_lanes first submission completion", || {
        lanes.reached(done)
    });
}

#[test]
fn from_device_shared_physical_queue_concurrent_lane_submits() {
    let dev_opts = VulkanDeviceOptions::default().with_compute_queues(1);
    let Some(device) = open_device(&dev_opts) else {
        return;
    };
    assert_eq!(device.compute_queue_count(), 1);
    let gpu = VulkanGpu::from_device(device, &VulkanGpuOptions::default()).unwrap();

    const LANES: usize = 4;
    const SUBMITS_PER_LANE: usize = 8;

    let shared = open_shared_lanes(
        &gpu,
        &[
            ("lane-0", StreamOptions::default()),
            ("lane-1", StreamOptions::default()),
            ("lane-2", StreamOptions::default()),
            ("lane-3", StreamOptions::default()),
        ],
    )
    .unwrap();

    // All 4 lanes share the single physical vk::Queue.
    let q0 = shared.pool.lane(LaneId(0)).unwrap().raw_queue();
    for i in 1..LANES {
        assert_eq!(shared.pool.lane(LaneId(i as u16)).unwrap().raw_queue(), q0);
    }

    let ready = Arc::new(AtomicUsize::new(0));
    let go = Arc::new(AtomicBool::new(false));
    let markers: Arc<Mutex<Vec<Marker>>> = Arc::new(Mutex::new(Vec::new()));
    let deadline = Instant::now() + HANG_GUARD;

    struct ReleaseGo<'a>(&'a AtomicBool);
    impl Drop for ReleaseGo<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    std::thread::scope(|scope| {
        let _release = ReleaseGo(&go);
        for idx in 0..LANES {
            let lane = shared.pool.lane(LaneId(idx as u16)).unwrap().clone();
            let ready = ready.clone();
            let go = go.clone();
            let markers = markers.clone();
            scope.spawn(move || {
                ready.fetch_add(1, Ordering::AcqRel);
                while !go.load(Ordering::Acquire) {
                    assert!(
                        Instant::now() < deadline,
                        "concurrent submit thread timed out waiting for start"
                    );
                    std::thread::yield_now();
                }
                let mut local_markers = Vec::with_capacity(SUBMITS_PER_LANE);
                for _ in 0..SUBMITS_PER_LANE {
                    let (cmd, marker) = lane
                        .submit_marked(|q| {
                            let cmd = q.raw_stream().unwrap().as_raw();
                            q.barrier()?;
                            Ok(cmd)
                        })
                        .unwrap();
                    assert_ne!(cmd, vk::CommandBuffer::null());
                    local_markers.push(marker);
                }
                markers.lock().unwrap().extend(local_markers);
            });
        }

        while ready.load(Ordering::Acquire) < LANES {
            assert!(
                Instant::now() < deadline,
                "main thread timed out waiting for concurrent submit workers"
            );
            std::thread::yield_now();
        }
        go.store(true, Ordering::Release);
    });

    let all_markers = markers.lock().unwrap().clone();
    assert_eq!(all_markers.len(), LANES * SUBMITS_PER_LANE);
    wait_until("all shared physical-queue lane markers reached", || {
        all_markers.iter().all(|&m| shared.queues.reached(m))
    });
}

#[test]
fn markers_cross_lane_ordering_and_command_buffer_recycling() {
    let options = VulkanGpuOptions::default().with_initial_command_buffers_per_lane(2);
    let Some(gpu) = open_gpu(&options) else {
        return;
    };

    let (lanes, mut streams) = gpu
        .open_lanes(&["producer", "consumer"], StreamOptions::default())
        .unwrap();
    let producer_q = streams[0].shared();
    let consumer_q = streams[1].shared();
    assert_eq!(producer_q.allocated_command_buffers(), 2);

    // Empty mark is immediately reached.
    let m0 = streams[0].mark().unwrap();
    assert!(lanes.reached(m0));

    // Sequential submissions exceeding initial_command_buffers_per_lane recycle existing buffers.
    let mut seen_cmds: HashSet<vk::CommandBuffer> = HashSet::new();
    for _ in 0..10 {
        let cmd = streams[0]
            .submit(|q| {
                let raw = q.raw_stream().unwrap().as_raw();
                q.barrier()?;
                Ok(raw)
            })
            .unwrap();
        seen_cmds.insert(cmd);
        let mark = streams[0].mark().unwrap();
        wait_until("recycled submission completion", || lanes.reached(mark));
    }
    assert_eq!(producer_q.allocated_command_buffers(), 2);
    assert!(seen_cmds.len() <= 2);

    // Cross-lane ordering via await_marker and submit_marked_after.
    streams[0]
        .submit(|q| q.memory_barrier(MemoryBarrier::transfer_to_compute()))
        .unwrap();
    let prod_mark = streams[0].mark().unwrap();
    streams[1].await_marker(prod_mark).unwrap();
    streams[1]
        .submit(|q| q.memory_barrier(MemoryBarrier::compute_to_transfer()))
        .unwrap();
    let cons_mark = streams[1].mark().unwrap();

    let ((), chained_mark) = consumer_q
        .submit_marked_after(&[prod_mark, cons_mark], |q| q.barrier())
        .unwrap();
    wait_until("cross-lane chained marker reached", || {
        lanes.reached(prod_mark) && lanes.reached(cons_mark) && lanes.reached(chained_mark)
    });

    // Back-to-back burst exceeding initial capacity grows cleanly without error.
    let mut burst_markers = Vec::new();
    for _ in 0..6 {
        let ((), marker) = producer_q.submit_marked(|q| q.barrier()).unwrap();
        burst_markers.push(marker);
    }
    wait_until("burst markers reached", || {
        burst_markers.iter().all(|&m| lanes.reached(m))
    });
    assert!(producer_q.allocated_command_buffers() >= 2);
}

#[test]
fn retire_slot_notify_confirm_and_retire_pool_on_control_plane_lattice() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    // 1. Direct RetireSlot, RetireNotify, and Enqueue::keep + confirm_retired.
    let (_lanes, mut streams) = gpu
        .open_lanes(&["direct"], StreamOptions::default())
        .unwrap();
    let drops = Arc::new(AtomicUsize::new(0));
    streams[0]
        .submit(|q| {
            q.keep(Box::new(DropCounter(drops.clone())));
            q.barrier()
        })
        .unwrap();

    let slot = Arc::new(RetireSlot::new());
    let seq_slot = streams[0].arm_retirement_into(&slot).unwrap();

    let notify_fired = Arc::new(AtomicBool::new(false));
    let notify_status = Arc::new(AtomicI32::new(-99));
    let seq_notify = streams[0]
        .arm_retirement_notify(Arc::new(StatusNotify {
            fired: notify_fired.clone(),
            status: notify_status.clone(),
        }))
        .unwrap();
    assert!(seq_notify > seq_slot);

    let shared_slot = Arc::new(RetireSlot::new());
    streams[0].shared().notify_retired(&shared_slot).unwrap();

    wait_until("direct Vulkan retirements polled", || {
        gpu.poll_retirements();
        slot.arrived() && notify_fired.load(Ordering::Acquire) && shared_slot.arrived()
    });
    assert_eq!(slot.status(), Some(0));
    assert_eq!(notify_status.load(Ordering::Acquire), 0);
    assert_eq!(shared_slot.status(), Some(0));
    assert_eq!(streams[0].shared().confirm_retired(0), None);
    assert_eq!(drops.load(Ordering::Acquire), 0);

    let ticket = euhedral_gpu::RetireTicket::new(
        streams[0].id(),
        streams[0].lane(),
        seq_slot,
        slot.status().unwrap(),
    );
    assert_eq!(streams[0].confirm_retired(ticket), None);
    assert_eq!(drops.load(Ordering::Acquire), 1);

    // 2. RetirePool with RetirePoolSpec::with_readiness(|| gpu.poll_retirements()) on a real
    // ControlPlaneLattice.
    let (pool_lanes, mut pool_streams) = gpu
        .open_lanes(&["lattice-lane"], StreamOptions::default())
        .unwrap();
    let lattice_drops = Arc::new(AtomicUsize::new(0));
    pool_streams[0]
        .submit(|q| {
            q.keep(Box::new(DropCounter(lattice_drops.clone())));
            q.barrier()
        })
        .unwrap();

    let cpu = affinity::base_mask()
        .first()
        .expect("process has at least one allowed CPU");
    let mut config = LatticeConfig::with_executor(DefaultExecutor::new());
    config.name = "vulkan-retire-test".into();
    config.shard_name = "vulkan-retire-test".into();
    config.allowed_cpus = CpuSet::range(cpu, cpu + 1);
    config.startup_timeout = Duration::from_secs(10);
    config.shutdown_timeout = Duration::from_secs(5);
    let lattice = ControlPlaneLattice::new(config).expect("ControlPlaneLattice::new");

    let gpu_poll = gpu.clone();
    let spec = RetirePoolSpec::new(pool_lanes).with_readiness(move || {
        gpu_poll.poll_retirements();
    });
    let retire_pool =
        RetirePool::<VulkanStream, ()>::attached(&lattice, spec).expect("RetirePool::attached");

    let pool_done = Arc::new(AtomicBool::new(false));
    assert!(
        retire_pool
            .on_complete({
                let pool_done = pool_done.clone();
                Box::new(move || pool_done.store(true, Ordering::Release))
            })
            .is_ok()
    );

    let returned = Arc::new(Mutex::new(None));
    let stream = pool_streams.remove(0);
    retire_into(stream, &retire_pool, None, {
        let returned = returned.clone();
        move |mut stream, ticket, _pool| {
            let err = stream.confirm_retired(ticket);
            *returned.lock().unwrap() = Some((err, stream));
        }
    })
    .unwrap_or_else(|e| panic!("retire_into failed: {}", e.error));

    retire_pool.complete_gracefully();
    wait_until("RetirePool continuation and graceful completion", || {
        pool_done.load(Ordering::Acquire) && returned.lock().unwrap().is_some()
    });

    let (err, stream) = returned.lock().unwrap().take().expect("continuation ran");
    assert_eq!(err, None);
    assert_eq!(lattice_drops.load(Ordering::Acquire), 1);
    drop(stream);
    lattice.close().wait();
}

#[test]
fn reentrant_retire_notify_callback_and_deferred_queue_drop_do_not_deadlock() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    // 1. A RetireNotify callback invoked when `submit()` or `poll_retirements()` settles prior
    // work must be able to re-enter `VulkanQueue` (`completed`, `notify_retired`, `submit`)
    // without deadlocking on `lane_gate` or `vk_queue_gate`.
    let (lanes, mut streams) = gpu
        .open_lanes(&["reentrant"], StreamOptions::default())
        .unwrap();
    let queue = streams[0].shared();

    let followup_slot = Arc::new(RetireSlot::new());
    let callback_ran = Arc::new(AtomicBool::new(false));

    #[derive(Debug)]
    struct ReentrantNotify {
        queue: Arc<euhedral_gpu::vulkan::VulkanQueue>,
        followup_slot: Arc<RetireSlot>,
        ran: Arc<AtomicBool>,
    }

    impl RetireNotify for ReentrantNotify {
        fn notify(&self, status: i32) {
            assert_eq!(status, 0);
            let _ = self.queue.completed();
            self.queue.submit(|q| q.barrier()).unwrap();
            self.queue.notify_retired(&self.followup_slot).unwrap();
            self.ran.store(true, Ordering::Release);
        }
    }

    streams[0].submit(|q| q.barrier()).unwrap();
    let first_mark = streams[0].mark().unwrap();
    streams[0]
        .arm_retirement_notify(Arc::new(ReentrantNotify {
            queue: queue.clone(),
            followup_slot: followup_slot.clone(),
            ran: callback_ran.clone(),
        }))
        .unwrap();

    // Drive settlement via both `submit` and `poll_retirements`.
    wait_until(
        "first submission retires and triggers re-entrant callback",
        || {
            let _ = queue.submit(|q| q.barrier());
            gpu.poll_retirements();
            lanes.reached(first_mark) && callback_ran.load(Ordering::Acquire)
        },
    );
    wait_until("follow-up retirement armed from callback completes", || {
        gpu.poll_retirements();
        followup_slot.arrived()
    });
    assert_eq!(followup_slot.status(), Some(0));

    // 2. Dropping stream + queue while work and armed retirements may still be in flight never
    // blocks, and `gpu.poll_retirements()` reclaims deferred pools and delivers retirements.
    let deferred_slot = Arc::new(RetireSlot::new());
    {
        let (_tmp_lanes, mut tmp_streams) = gpu
            .open_lanes(&["deferred"], StreamOptions::default())
            .unwrap();
        for _ in 0..4 {
            tmp_streams[0].submit(|q| q.barrier()).unwrap();
        }
        tmp_streams[0].arm_retirement_into(&deferred_slot).unwrap();
    }
    wait_until(
        "deferred-drop lane retirement completes via gpu.poll_retirements",
        || {
            gpu.poll_retirements();
            deferred_slot.arrived()
        },
    );
    assert_eq!(deferred_slot.status(), Some(0));
}

#[test]
fn timed_spans_measure_duration_and_cancel_releases_slot() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    let compute_family = gpu.device().compute_queue_family();
    let valid_bits = gpu
        .device()
        .queue_families()
        .iter()
        .find(|f| f.family_index == compute_family)
        .map_or(0, |f| f.timestamp_valid_bits);
    if valid_bits == 0 {
        eprintln!(
            "DEVICE-TEST-SKIPPED-HARDWARE: compute queue family does not report GPU timestamp_valid_bits"
        );
        return;
    }

    let opts = StreamOptions {
        spans: 1,
        ..StreamOptions::default()
    };
    let (lanes, mut streams) = gpu.open_lanes(&["timed"], opts).unwrap();

    // Open a span, submit a barrier, close it, and poll until non-blocking results arrive.
    let span = streams[0].span_begin().unwrap();
    // Only 1 span slot is configured, so opening a second returns Busy.
    assert!(matches!(streams[0].span_begin(), Err(GpuError::Busy)));
    streams[0].submit(|q| q.barrier()).unwrap();
    streams[0].span_end(span).unwrap();

    let mut measured = None;
    wait_until("Vulkan timestamp span_poll result", || {
        if let Some(duration) = streams[0].span_poll(span).unwrap() {
            measured = Some(duration);
            true
        } else {
            false
        }
    });
    assert!(measured.is_some());

    // Opening and cancelling a span frees the single slot for immediate reuse.
    let cancelled = streams[0].span_begin().unwrap();
    assert!(matches!(streams[0].span_begin(), Err(GpuError::Busy)));
    streams[0].span_cancel(cancelled).unwrap();

    // Reusing the same slot for another full span cycle gates span_poll on the new end seq.
    let reused = streams[0].span_begin().unwrap();
    streams[0].submit(|q| q.barrier()).unwrap();
    streams[0].span_end(reused).unwrap();
    let mut second_measured = None;
    wait_until("reused Vulkan timestamp span_poll result", || {
        if let Some(duration) = streams[0].span_poll(reused).unwrap() {
            second_measured = Some(duration);
            true
        } else {
            false
        }
    });
    assert!(second_measured.is_some());
    let done = streams[0].mark().unwrap();
    wait_until("timed span lane retired before teardown", || {
        lanes.reached(done)
    });
}

#[test]
fn error_refusal_foreign_markers_and_unsupported_stubs() {
    let options = VulkanGpuOptions::default().with_initial_command_buffers_per_lane(2);
    let Some(gpu_a) = open_gpu(&options) else {
        return;
    };
    let Some(gpu_b) = open_gpu(&options) else {
        return;
    };

    let (lanes_a, mut streams_a) = gpu_a.open_lanes(&["a"], StreamOptions::default()).unwrap();
    let (lanes_b, mut streams_b) = gpu_b.open_lanes(&["b"], StreamOptions::default()).unwrap();
    let queue_a = streams_a[0].shared();

    // Closure error inside submit submits nothing and does not leak command buffers.
    for _ in 0..6 {
        let err = streams_a[0]
            .submit::<()>(|q| {
                q.barrier()?;
                Err(GpuError::Invalid("intentional refusal".into()))
            })
            .unwrap_err();
        assert!(matches!(err, GpuError::Invalid(_)));
    }
    assert_eq!(queue_a.issued(), 0);
    assert_eq!(queue_a.allocated_command_buffers(), 2);

    // Valid submit still works cleanly after repeated refusals.
    let ((), m_a) = queue_a.submit_marked(|q| q.barrier()).unwrap();
    wait_until("post-refusal submit reached", || lanes_a.reached(m_a));

    // Foreign marker from another VulkanGpu is rejected by both submit_marked_after and await_marker.
    streams_b[0].submit(|q| q.barrier()).unwrap();
    let foreign_marker = streams_b[0].mark().unwrap();
    assert!(matches!(
        queue_a.submit_marked_after(&[foreign_marker], |q| q.barrier()),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams_a[0].await_marker(foreign_marker),
        Err(GpuError::Invalid(_))
    ));
    wait_until("foreign gpu_b marker completes before teardown", || {
        lanes_b.reached(foreign_marker)
    });

    // Marker from a second pool opened on the SAME VulkanGpu is also rejected (pool-scoped).
    let (lanes_a2, mut streams_a2) = gpu_a
        .open_lanes(&["a-other-pool"], StreamOptions::default())
        .unwrap();
    streams_a2[0].submit(|q| q.barrier()).unwrap();
    let other_pool_marker = streams_a2[0].mark().unwrap();
    assert!(matches!(
        queue_a.submit_marked_after(&[other_pool_marker], |q| q.barrier()),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        streams_a[0].await_marker(other_pool_marker),
        Err(GpuError::Invalid(_))
    ));
    wait_until("second pool marker completes before teardown", || {
        lanes_a2.reached(other_pool_marker)
    });

    // Unissued future marker on the same lane is rejected.
    let future_marker = Marker::new(m_a.queue, m_a.lane, m_a.value + 100);
    assert!(matches!(
        streams_a[0].await_marker(future_marker),
        Err(GpuError::Invalid(_))
    ));

    // submit_held retains kept values in caller's GraphHold until work retires.
    let drops = Arc::new(AtomicUsize::new(0));
    let mut hold = GraphHold::new();
    queue_a
        .submit_held(&mut hold, |q| {
            q.keep(Box::new(DropCounter(drops.clone())));
            q.barrier()
        })
        .unwrap();
    assert!(!hold.is_empty());
    assert_eq!(drops.load(Ordering::Acquire), 0);
    let held_done = queue_a.mark().unwrap();
    wait_until("submit_held work retired", || lanes_a.reached(held_done));
    hold.release();
    assert_eq!(drops.load(Ordering::Acquire), 1);

    // Invalid empty SPIR-V image and zero-stream graph probe return clean GpuError::Invalid.
    assert!(matches!(
        VulkanModule::from_image(&gpu_a, &[]),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        gpu_a.fingerprint(0, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    assert!(gpu_a.fingerprint(1, |_| Ok(())).is_ok());
}
