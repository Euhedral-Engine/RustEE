//! Ordering, markers, retirement and poisoning on the fake backend. No GPU, no wall clock.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
#![cfg(feature = "fake")]
#![allow(
    clippy::disallowed_methods,
    reason = "peer threads stand in for the lattice's workers, each owning a stream"
)]

use std::sync::Arc;

use euhedral_gpu::fake::{FakeFault, FakeGpu, FakeLibraryCall, FakeOp, FakeStream};
use euhedral_gpu::{
    Args, CompileOptions, Enqueue, Gpu, GpuError, Lane, LaneEnqueue, Launch, Module,
    POISONED_STATUS, Sequence, Stream, StreamOptions,
};
use euhedral_graph::{LaneId, Marker, QueueId};

#[path = "common/inbox.rs"]
mod inbox;

use inbox::Retirer;

fn gpu_with_kernels() -> Arc<FakeGpu> {
    let gpu = FakeGpu::new();
    gpu.define("add1", |mem, _launch, args| {
        let at = args.read::<u64>(0).unwrap();
        let word = mem.bytes_mut(at, 4)?;
        let v = u32::from_le_bytes(word.try_into().unwrap()) + 1;
        word.copy_from_slice(&v.to_le_bytes());
        Ok(())
    });
    gpu.define("a", |_, _, _| Ok(()));
    gpu.define("b", |_, _, _| Ok(()));
    gpu.define("illegal", |_, _, _| Err(FakeFault::IllegalAddress));
    gpu
}

fn module(gpu: &Arc<FakeGpu>) -> euhedral_gpu::fake::FakeModule {
    euhedral_gpu::fake::FakeModule::from_source(gpu, "// fake source", &CompileOptions::default())
        .unwrap()
}

fn lanes(gpu: &Arc<FakeGpu>, names: &[&str]) -> (Arc<euhedral_graph::LanePool>, Vec<FakeStream>) {
    gpu.open_lanes(names, StreamOptions::default()).unwrap()
}

fn add1(m: &euhedral_gpu::fake::FakeModule, at: u64) -> (euhedral_gpu::fake::FakeKernel, Args) {
    (m.kernel("add1").unwrap(), Args::new().device(at))
}

#[test]
fn ops_on_one_stream_run_in_submission_order() {
    let gpu = gpu_with_kernels();
    let m = module(&gpu);
    let (_pool, mut s) = lanes(&gpu, &["compute"]);
    let buf = gpu.alloc(4);
    let mut out = vec![9u8; 4];
    let (k, args) = add1(&m, buf);
    s[0].submit(|q| {
        // SAFETY: `buf` is a live fake allocation and `out` outlives the run below.
        unsafe {
            q.memset(buf, 0, 4)?;
            q.launch(&k, Launch::linear(1, 1), &args)?;
            q.copy_to_host(out.as_mut_ptr(), buf, 4)
        }
    })
    .unwrap();
    gpu.run_until_idle();
    assert_eq!(
        gpu.log(),
        [
            FakeOp::Memset { lane: 0 },
            FakeOp::Launch {
                lane: 0,
                kernel: "add1".into(),
                programmatic: false
            },
            FakeOp::Copy { lane: 0 },
        ]
    );
    assert_eq!(u32::from_le_bytes(out.try_into().unwrap()), 1);
}

#[test]
fn an_await_orders_work_behind_another_streams_marker() {
    let gpu = gpu_with_kernels();
    let m = module(&gpu);
    let (pool, mut s) = lanes(&gpu, &["a", "b"]);
    let buf = gpu.alloc(4);
    let mut out = vec![0u8; 4];
    let (k, args) = add1(&m, buf);
    s[0].submit(|q| {
        // SAFETY: live fake allocation.
        unsafe { q.launch(&k, Launch::linear(1, 1), &args) }
    })
    .unwrap();
    let marker = s[0].mark().unwrap();
    s[1].await_marker(marker).unwrap();
    s[1].submit(|q| {
        // SAFETY: `out` outlives the run below.
        unsafe { q.copy_to_host(out.as_mut_ptr(), buf, 4) }
    })
    .unwrap();
    assert!(gpu.step(), "the launch");
    assert!(!pool.reached(marker));
    gpu.run_until_idle();
    assert!(pool.reached(marker));
    assert_eq!(u32::from_le_bytes(out.try_into().unwrap()), 1);
    let log = gpu.log();
    let mark = log
        .iter()
        .position(|o| *o == FakeOp::Mark { lane: 0, value: 1 })
        .unwrap();
    let copy = log
        .iter()
        .position(|o| *o == FakeOp::Copy { lane: 1 })
        .unwrap();
    assert!(mark < copy, "the copy waited for the marker");
}

#[test]
fn markers_complete_as_the_device_reaches_them() {
    let gpu = gpu_with_kernels();
    let (pool, mut s) = lanes(&gpu, &["a"]);
    let m = s[0].mark().unwrap();
    assert!(!pool.reached(m));
    gpu.run_until_idle();
    assert!(pool.reached(m));
}

#[test]
fn a_retirement_delivers_one_ticket_in_arming_order() {
    let gpu = gpu_with_kernels();
    let (pool, mut s) = lanes(&gpu, &["a"]);
    let retirer = Retirer::new(&pool);
    let mut stream = s.remove(0);
    let mut seqs = Vec::new();
    for _ in 0..3 {
        retirer.arm(stream);
        assert!(retirer.settled().is_empty(), "nothing arrived yet");
        gpu.run_until_idle();
        let mut settled = retirer.settled();
        assert_eq!(settled.len(), 1, "each exactly once");
        let (back, ticket) = settled.remove(0);
        assert!(ticket.ok());
        seqs.push(ticket.seq());
        stream = back;
    }
    assert_eq!(seqs, [0, 1, 2]);
}

#[test]
fn kept_values_live_until_confirmed_or_the_stream_drops() {
    let gpu = gpu_with_kernels();
    let (pool, mut s) = lanes(&gpu, &["a"]);
    let mut s = s.remove(0);
    let retirer = Retirer::new(&pool);
    let (confirmed, forgotten) = (Arc::new(()), Arc::new(()));
    s.submit(|q| {
        q.keep(Box::new(confirmed.clone()));
        Ok(())
    })
    .unwrap();
    retirer.arm(s);
    gpu.run_until_idle();
    let (mut s, ticket) = retirer.settled().remove(0);
    s.submit(|q| {
        q.keep(Box::new(forgotten.clone()));
        Ok(())
    })
    .unwrap();
    assert_eq!(
        Arc::strong_count(&confirmed),
        2,
        "retired, not yet confirmed"
    );
    assert_eq!(s.confirm_retired(ticket), None);
    assert_eq!(Arc::strong_count(&confirmed), 1);
    assert_eq!(
        Arc::strong_count(&forgotten),
        2,
        "kept for a later retirement"
    );
    drop((s, pool));
    assert_eq!(Arc::strong_count(&forgotten), 1, "released with the stream");
}

#[test]
fn submitters_move_to_their_own_threads_and_stay_contiguous() {
    let submissions = if cfg!(miri) { 8 } else { 100 };
    let per_submission = 3;
    let gpu = gpu_with_kernels();
    let m = module(&gpu);
    let (_pool, streams) = lanes(&gpu, &["a", "b"]);
    // Each lane's submitter is owned by one thread, as a lattice worker owns it. Nothing is locked: a submission is
    // contiguous on its stream because nothing else can enqueue on it.
    std::thread::scope(|scope| {
        for (mut stream, name) in streams.into_iter().zip(["a", "b"]) {
            let k = m.kernel(name).unwrap();
            scope.spawn(move || {
                for _ in 0..submissions {
                    stream
                        .submit(|q| {
                            for _ in 0..per_submission {
                                // SAFETY: the fake kernels touch no memory.
                                unsafe { q.launch(&k, Launch::linear(1, 1), &Args::new())? };
                            }
                            Ok(())
                        })
                        .unwrap();
                }
            });
        }
    });
    gpu.run_until_idle();
    let log = gpu.log();
    assert_eq!(log.len(), 2 * submissions * per_submission);
    for lane in [0u16, 1] {
        let names: Vec<&str> = log
            .iter()
            .filter_map(|o| match o {
                FakeOp::Launch {
                    lane: l, kernel, ..
                } if *l == lane => Some(kernel.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(names.len(), submissions * per_submission);
        assert!(names.iter().all(|n| *n == names[0]), "one kernel per lane");
    }
}

#[test]
fn unknown_kernels_are_not_found() {
    let gpu = gpu_with_kernels();
    let m = module(&gpu);
    assert!(matches!(m.kernel("nope"), Err(GpuError::NotFound(_))));
}

fn faulting_kernel(gpu: &Arc<FakeGpu>) -> euhedral_gpu::fake::FakeKernel {
    module(gpu).kernel("illegal").unwrap()
}

#[test]
fn a_fault_surfaces_through_confirm_retired_and_poisons_the_device() {
    let gpu = gpu_with_kernels();
    let (pool, mut s) = lanes(&gpu, &["a", "b"]);
    let retirer = Retirer::new(&pool);
    let k = faulting_kernel(&gpu);
    s[0].submit(|q| {
        // SAFETY: the fake kernel touches no memory.
        unsafe { q.launch(&k, Launch::linear(1, 1), &Args::new()) }
    })
    .unwrap();
    retirer.arm(s.remove(0));
    gpu.run_until_idle();
    let (a, ticket) = retirer.settled().remove(0);
    s.insert(0, a);
    assert!(!ticket.ok());
    assert_eq!(ticket.status(), 700);
    // Confirming the ticket is the call that reaches the device and learns of the fault; it reports the same value as a
    // retirement behind the fault: `Poisoned` of the device's recorded fault.
    let confirmed = s[0].confirm_retired(ticket);
    let cause = gpu.poisoned().expect("the failure poisoned the device");
    assert!(
        matches!(cause, GpuError::Fault { code: 700, .. }),
        "{cause:?}"
    );
    assert_eq!(confirmed, Some(GpuError::Poisoned(Box::new(cause))));
    assert!(matches!(
        s[1].submit(|_| Ok(())),
        Err(GpuError::Poisoned(_))
    ));
    assert!(matches!(s[1].mark(), Err(GpuError::Poisoned(_))));
    // A retirement armed on a poisoned device continues at once with the poisoned status.
    retirer.arm(s.remove(0));
    let (_, ticket) = retirer.settled().remove(0);
    assert_eq!(ticket.status(), POISONED_STATUS);
}

#[test]
fn work_queued_behind_a_fault_never_runs_but_its_markers_are_reached() {
    let gpu = gpu_with_kernels();
    let m = module(&gpu);
    let (pool, mut s) = lanes(&gpu, &["a"]);
    let bad = faulting_kernel(&gpu);
    let after = m.kernel("a").unwrap();
    let before_fault = s[0].mark().unwrap();
    s[0].submit(|q| {
        // SAFETY: the fake kernels touch no memory.
        unsafe {
            q.launch(&bad, Launch::linear(1, 1), &Args::new())?;
            q.launch(&after, Launch::linear(1, 1), &Args::new())
        }
    })
    .unwrap();
    let behind = s[0].mark().unwrap();
    gpu.run_until_idle();
    assert!(
        !gpu.log()
            .iter()
            .any(|o| matches!(o, FakeOp::Launch { kernel, .. } if kernel == "a")),
        "nothing runs behind the fault"
    );
    assert!(pool.reached(before_fault));
    assert!(pool.reached(behind), "no continuation is stranded");
}

#[test]
fn a_ticket_settles_only_on_the_stream_that_armed_it() {
    let gpu = gpu_with_kernels();
    let (pool, mut s) = lanes(&gpu, &["a", "b"]);
    let retirer = Retirer::new(&pool);
    let kept = Arc::new(());
    s[0].submit(|q| {
        q.keep(Box::new(kept.clone()));
        Ok(())
    })
    .unwrap();
    let (b, a) = (s.remove(1), s.remove(0));
    let b_id = b.id();
    retirer.arm(a);
    retirer.arm(b);
    gpu.run_until_idle();
    let settled = retirer.settled();
    assert_eq!(settled.len(), 2);
    let (mut b_side, mut a_side): (Vec<_>, Vec<_>) = settled
        .into_iter()
        .partition(|(stream, _)| stream.id() == b_id);
    let (b, ticket_b) = b_side.pop().unwrap();
    let (a, ticket_a) = a_side.pop().unwrap();
    s.extend([a, b]);
    assert_ne!(s[0].id(), s[1].id());
    assert_eq!(
        (ticket_a.stream(), ticket_b.stream()),
        (s[0].id(), s[1].id())
    );
    // Settling stream b's ticket on stream a is refused and releases nothing of a's.
    let refused = s[0].confirm_retired(ticket_b);
    assert!(matches!(refused, Some(GpuError::Invalid(_))), "{refused:?}");
    assert_eq!(Arc::strong_count(&kept), 2, "a's kept value is still held");
    assert_eq!(s[0].confirm_retired(ticket_a), None);
    assert_eq!(Arc::strong_count(&kept), 1);
    assert_eq!(s[1].confirm_retired(ticket_b), None);
}

#[test]
fn a_marker_of_another_pool_is_refused_not_treated_as_done() {
    let gpu = gpu_with_kernels();
    let (pool_a, mut a) = lanes(&gpu, &["a0", "a1"]);
    let (pool_b, mut b) = lanes(&gpu, &["b0", "b1"]);
    // A marker of pool b that has long completed: its lane exists in pool a, and its value is below a's own.
    let from_b = b[0].mark().unwrap();
    let first = a[0].mark().unwrap();
    a[0].mark().unwrap();
    gpu.run_until_idle();
    assert!(pool_b.reached(from_b) && pool_a.reached(first));
    let refused = a[1].await_marker(from_b);
    assert!(matches!(refused, Err(GpuError::Invalid(_))), "{refused:?}");
    // Not even its own lane's number saves it: pool a does not reach it either.
    assert!(!pool_a.reached(from_b));
    // The same lane and value stamped with a's queue is a's own marker, already done.
    let own = Marker::new(a[0].id(), from_b.lane, from_b.value);
    a[1].await_marker(own).unwrap();
    // Neither pool's queue: refused, and never reached.
    let stranger = Marker::new(QueueId::next(), LaneId(0), 1);
    assert!(matches!(
        a[0].await_marker(stranger),
        Err(GpuError::Invalid(_))
    ));
    assert!(!pool_a.reached(stranger));
    // A lane beyond the pool, with the right queue: invalid.
    let beyond = Marker::new(a[0].id(), LaneId(7), 1);
    assert!(matches!(
        a[0].await_marker(beyond),
        Err(GpuError::Invalid(_))
    ));
}

// ---- lanes at reserved ids, and the priority option -------------------------------------------------------------

#[test]
fn lanes_opened_at_reserved_ids_mark_with_those_ids() {
    use euhedral_gpu::StreamPriority;
    let gpu = gpu_with_kernels();
    let options = [StreamOptions::default(); 2];
    let mut s = gpu.open_lanes_at(LaneId(3), &["a", "b"], &options).unwrap();
    assert_eq!((s[0].lane(), s[1].lane()), (LaneId(3), LaneId(4)));
    let a = s[0].mark().unwrap();
    let b = s[1].mark().unwrap();
    assert_eq!((a.lane, b.lane), (LaneId(3), LaneId(4)));
    assert_eq!((a.queue, b.queue), (s[0].id(), s[1].id()));
    // Lane `b` orders itself behind lane `a`'s marker, and the device runs them in that order.
    s[1].await_marker(a).unwrap();
    gpu.run_until_idle();
    assert_eq!(s[0].queue().completed(), 1);
    assert_eq!(s[1].queue().completed(), 1);
    // The default pool opener is the same call at lane 0.
    let (pool, streams) = gpu
        .open_lanes(&["x", "y"], StreamOptions::default())
        .unwrap();
    assert_eq!(pool.len(), 2);
    assert_eq!(streams[1].lane(), LaneId(1));
    assert_eq!(StreamOptions::default().priority, StreamPriority::Normal);
}

#[test]
fn a_marker_of_a_lane_this_call_did_not_open_is_refused() {
    let gpu = gpu_with_kernels();
    let mut a = gpu
        .open_lanes_at(LaneId(0), &["a"], &[StreamOptions::default()])
        .unwrap();
    let mut b = gpu
        .open_lanes_at(LaneId(1), &["b"], &[StreamOptions::default()])
        .unwrap();
    let marker_a = a[0].mark().unwrap();
    let r = b[0].await_marker(marker_a);
    assert!(matches!(r, Err(GpuError::Invalid(_))), "{r:?}");
    // A lane id inside no call's range is refused too, and a marker of the same lane under another queue.
    let stray = Marker::new(b[0].id(), LaneId(5), 1);
    assert!(matches!(
        b[0].await_marker(stray),
        Err(GpuError::Invalid(_))
    ));
    let forged = Marker::new(QueueId::next(), LaneId(1), 1);
    assert!(matches!(
        b[0].await_marker(forged),
        Err(GpuError::Invalid(_))
    ));
}

#[test]
fn the_priority_option_reaches_the_stream() {
    use euhedral_gpu::StreamPriority;
    use euhedral_gpu::fake::{FAKE_GREATEST_PRIORITY, FAKE_NORMAL_PRIORITY};
    let gpu = gpu_with_kernels();
    let high = StreamOptions {
        priority: StreamPriority::High,
        ..StreamOptions::default()
    };
    let s = gpu
        .open_lanes_at(
            LaneId(0),
            &["high", "normal"],
            &[high, StreamOptions::default()],
        )
        .unwrap();
    assert_eq!(s[0].priority().unwrap(), FAKE_GREATEST_PRIORITY);
    assert_eq!(s[1].priority().unwrap(), FAKE_NORMAL_PRIORITY);
}

#[test]
fn one_options_entry_per_name_is_required() {
    let gpu = gpu_with_kernels();
    let r = gpu.open_lanes_at(LaneId(0), &["a", "b"], &[StreamOptions::default()]);
    assert!(matches!(r, Err(GpuError::Invalid(_))));
    let r = gpu.open_lanes_at(LaneId(63), &["a", "b"], &[StreamOptions::default(); 2]);
    assert!(matches!(r, Err(GpuError::Invalid(_))), "past lane 63");
}

#[test]
fn a_span_reads_none_until_its_end_ran_then_the_ticks_between_and_frees_its_slot() {
    let gpu = gpu_with_kernels();
    let m = module(&gpu);
    let (_pool, mut s) = gpu
        .open_lanes(
            &["a"],
            StreamOptions {
                spans: 2,
                ..StreamOptions::default()
            },
        )
        .unwrap();
    let a = m.kernel("a").unwrap();
    let span = s[0].span_begin().unwrap();
    for _ in 0..3 {
        // SAFETY: the fake kernel reads nothing.
        s[0].submit(|q| unsafe { q.launch(&a, Launch::linear(1, 1), &Args::new()) })
            .unwrap();
    }
    s[0].span_end(span).unwrap();
    assert_eq!(
        s[0].span_poll(span).unwrap(),
        None,
        "the device has not run the span's end"
    );
    gpu.run_until_idle();
    // The begin stamp, three launches and the end stamp: four ticks from the first stamp to the last.
    assert_eq!(
        s[0].span_poll(span).unwrap(),
        Some(std::time::Duration::from_micros(4))
    );
    assert!(
        s[0].span_poll(span).is_err(),
        "read once: the handle is stale"
    );
    // The slot is free again.
    let (x, y) = (s[0].span_begin().unwrap(), s[0].span_begin().unwrap());
    assert_eq!(
        s[0].span_begin(),
        Err(GpuError::Busy),
        "two slots, both held"
    );
    s[0].span_cancel(x).unwrap();
    assert!(s[0].span_begin().is_ok());
    let _ = y;
}

#[test]
fn a_stream_opened_with_no_spans_refuses_them() {
    let gpu = gpu_with_kernels();
    let (_pool, mut s) = gpu
        .open_lanes(
            &["a"],
            StreamOptions {
                spans: 0,
                ..StreamOptions::default()
            },
        )
        .unwrap();
    assert!(matches!(s[0].span_begin(), Err(GpuError::Invalid(_))));
}

#[test]
fn the_fake_module_records_the_arch_specific_option() {
    let gpu = FakeGpu::new();
    let build = |arch_specific| {
        let options = CompileOptions {
            arch_specific,
            ..CompileOptions::default()
        };
        euhedral_gpu::fake::FakeModule::from_source(&gpu, "// fake source", &options).unwrap()
    };
    assert!(build(true).arch_specific());
    assert!(!build(false).arch_specific());
}

#[test]
fn a_buffer_release_can_observe_quiesce_on_its_stream() {
    let gpu = FakeGpu::new();
    let (_pool, mut streams) = lanes(&gpu, &["owner", "other"]);
    let owner = streams[0].shared();
    let other = streams[1].shared();
    let buffer = gpu.alloc(4);
    let release = || {
        assert_eq!(owner.quiesce_count(), 1);
        assert_eq!(other.quiesce_count(), 0);
        gpu.free(buffer);
    };

    assert_eq!(owner.quiesce_count(), 0);
    Stream::quiesce(&mut streams[0]);
    release();
    Stream::quiesce(&mut streams[0]);
    assert_eq!(owner.quiesce_count(), 2);
}

#[test]
fn a_library_call_reads_ordered_inputs_and_writes_once_on_its_lane() {
    let gpu = FakeGpu::new();
    let (pool, mut streams) = lanes(&gpu, &["producer", "library", "independent"]);
    let input = gpu.alloc(2);
    let output = gpu.alloc(2);
    let other_input = gpu.alloc(1);
    let other_output = gpu.alloc(1);
    gpu.write(other_input, &[8]);
    let untouched = gpu.alloc(1);
    let op = FakeLibraryCall::new(
        "library copy",
        &[
            ("input", gpu.buffer(input, 2).unwrap()),
            ("other input", gpu.buffer(other_input, 1).unwrap()),
        ],
        &[
            ("output", gpu.buffer(output, 2).unwrap()),
            ("other output", gpu.buffer(other_output, 1).unwrap()),
        ],
        |memory| {
            let bytes: [u8; 2] = memory.read("input")?.try_into().unwrap();
            let out = memory.write("output")?;
            out[0] = bytes[0];
            out[1] += bytes[1];
            let other = memory.read("other input")?[0];
            memory.write("other output")?[0] += other;
            assert_eq!(memory.read("unknown"), Err(FakeFault::IllegalAddress));
            assert_eq!(memory.write("unknown"), Err(FakeFault::IllegalAddress));
            assert_eq!(memory.read("output"), Err(FakeFault::IllegalAddress));
            assert_eq!(memory.write("input"), Err(FakeFault::IllegalAddress));
            Ok(())
        },
    )
    .unwrap();

    streams[0]
        .submit(|q| {
            // SAFETY: the input remains live for the device steps.
            unsafe { q.memset(input, 3, 2) }
        })
        .unwrap();
    let ready = streams[0].mark().unwrap();
    let library = streams[1].shared();
    let (_, done) = library
        .submit_marked_after(&[ready], |q| q.library_call(&op))
        .unwrap();
    streams[2]
        .submit(|q| {
            // SAFETY: the independent buffer remains live for the device steps.
            unsafe { q.memset(untouched, 9, 1) }
        })
        .unwrap();
    assert_eq!(gpu.read(output, 2), [0, 0]);

    assert!(gpu.step());
    assert!(!pool.reached(ready));
    assert!(gpu.step());
    assert!(pool.reached(ready));
    assert!(gpu.step());
    assert_eq!(gpu.read(output, 2), [0, 0]);

    assert!(gpu.step());
    assert!(!pool.reached(done));
    assert_eq!(gpu.read(output, 2), [3, 3]);
    assert_eq!(gpu.read(other_output, 1), [8]);
    assert_eq!(gpu.read(untouched, 1), [0]);

    assert!(gpu.step());
    assert!(pool.reached(done));
    assert!(gpu.step());
    assert_eq!(gpu.read(untouched, 1), [9]);
    assert!(!gpu.step());
    assert_eq!(
        gpu.log()
            .iter()
            .filter(|op| matches!(
                op,
                FakeOp::LibraryCall {
                    lane: 1,
                    name: "library copy"
                }
            ))
            .count(),
        1
    );
    gpu.free(input);
    gpu.free(output);
    gpu.free(other_input);
    gpu.free(other_output);
    gpu.free(untouched);
}

#[test]
fn a_refused_library_call_leaves_the_stream_and_buffers_untouched() {
    let gpu = FakeGpu::new();
    let foreign = FakeGpu::new();
    let (_, mut streams) = lanes(&gpu, &["owner"]);
    let addr = gpu.alloc(4);
    assert_eq!(foreign.alloc(4), addr);
    assert!(matches!(gpu.buffer(addr + 3, 2), Err(GpuError::Invalid(_))));
    assert!(matches!(
        gpu.buffer(addr + 1, usize::MAX),
        Err(GpuError::Invalid(_))
    ));
    let op = FakeLibraryCall::new(
        "foreign buffer",
        &[],
        &[("output", foreign.buffer(addr, 4).unwrap())],
        |memory| {
            memory.write("output")?.fill(5);
            Ok(())
        },
    )
    .unwrap();
    assert!(matches!(
        streams[0].submit(|q| q.library_call(&op)),
        Err(GpuError::Invalid(_))
    ));

    let local = FakeLibraryCall::new(
        "local buffer",
        &[],
        &[("output", gpu.buffer(addr + 1, 2).unwrap())],
        |memory| {
            memory.write("output")?.fill(5);
            Ok(())
        },
    )
    .unwrap();
    let captured = gpu.record(&mut [&mut streams[0]], |seq| {
        seq.submit(0, |q| q.library_call(&local))
    });
    assert!(matches!(captured, Err(GpuError::Capture(_))));
    assert!(!gpu.step());
    assert_eq!(gpu.read(addr, 4), [0; 4]);
    assert_eq!(foreign.read(addr, 4), [0; 4]);
    assert!(gpu.log().is_empty());

    streams[0].submit(|q| q.library_call(&local)).unwrap();
    assert!(gpu.step());
    assert_eq!(gpu.read(addr, 4), [0, 5, 5, 0]);
    gpu.free(addr);
    assert!(matches!(
        streams[0].submit(|q| q.library_call(&local)),
        Err(GpuError::Invalid(_))
    ));
    assert!(!gpu.step());
}

#[test]
fn a_scripted_library_fault_retires_once_and_skips_waiting_work() {
    let gpu = FakeGpu::new();
    let (pool, mut streams) = lanes(&gpu, &["library", "waiting"]);
    let retirer = Retirer::new(&pool);
    let addr = gpu.alloc(1);
    let fault =
        FakeLibraryCall::new("scripted failure", &[], &[], |_| Err(FakeFault::Trap)).unwrap();
    streams[0].submit(|q| q.library_call(&fault)).unwrap();
    let capture = Arc::new(());
    let pending_capture = Arc::downgrade(&capture);
    let skipped = FakeLibraryCall::new("skipped call", &[], &[], move |_| {
        assert_eq!(Arc::strong_count(&capture), 1);
        panic!("a call behind a library fault must not execute");
    })
    .unwrap();
    streams[0].submit(|q| q.library_call(&skipped)).unwrap();
    drop(skipped);
    assert!(pending_capture.upgrade().is_some());
    let marker = streams[0].mark().unwrap();
    streams[1].await_marker(marker).unwrap();
    streams[1]
        .submit(|q| {
            // SAFETY: the buffer is live throughout the device steps.
            unsafe { q.memset(addr, 8, 1) }
        })
        .unwrap();
    retirer.arm(streams.remove(0));

    assert!(gpu.step());
    assert_eq!(
        gpu.log(),
        [FakeOp::LibraryCall {
            lane: 0,
            name: "scripted failure"
        }]
    );
    gpu.run_until_idle();
    assert!(pending_capture.upgrade().is_none());
    let mut settled = retirer.settled();
    assert_eq!(settled.len(), 1);
    let (mut stream, ticket) = settled.remove(0);
    assert_eq!(ticket.status(), 710);
    assert!(matches!(
        stream.confirm_retired(ticket),
        Some(GpuError::Poisoned(cause))
            if matches!(*cause, GpuError::Fault { call: "scripted failure", code: 710, .. })
    ));
    assert!(!gpu.step());
    assert!(retirer.settled().is_empty());
    assert_eq!(gpu.read(addr, 1), [0]);
    gpu.free(addr);
}

#[test]
fn a_library_call_checks_buffer_liveness_before_starting_its_action() {
    let gpu = FakeGpu::new();
    let (_, mut streams) = lanes(&gpu, &["library"]);
    let input = gpu.alloc(2);
    let output = gpu.alloc(1);
    let op = FakeLibraryCall::new(
        "read released memory",
        &[("input", gpu.buffer(input, 2).unwrap())],
        &[("output", gpu.buffer(output, 1).unwrap())],
        |memory| {
            memory.write("output")?[0] = 6;
            Ok(())
        },
    )
    .unwrap();
    streams[0].submit(|q| q.library_call(&op)).unwrap();
    gpu.free(input);

    assert!(gpu.step());
    assert_eq!(gpu.read(output, 1), [0]);
    gpu.observe_fault();
    assert!(matches!(
        gpu.poisoned(),
        Some(GpuError::Fault {
            call: "read released memory",
            code: 700,
            ..
        })
    ));
    assert!(!gpu.step());
    gpu.free(output);
}

#[test]
fn a_library_call_requires_unique_binding_names_within_each_direction() {
    let gpu = FakeGpu::new();
    let addr = gpu.alloc(2);
    let first = gpu.buffer(addr, 1).unwrap();
    let second = gpu.buffer(addr + 1, 1).unwrap();
    let duplicate = [("same", first.clone()), ("same", second.clone())];
    assert!(matches!(
        FakeLibraryCall::new("duplicate read", &duplicate, &[], |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        FakeLibraryCall::new("duplicate write", &[], &duplicate, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    let in_place = FakeLibraryCall::new(
        "in place",
        &[("same", first.clone())],
        &[("same", first)],
        |memory| {
            let value = memory.read("same")?[0];
            memory.write("same")?[0] = value + 1;
            Ok(())
        },
    )
    .unwrap();
    let (_, mut streams) = lanes(&gpu, &["library"]);
    streams[0].submit(|q| q.library_call(&in_place)).unwrap();
    assert!(gpu.step());
    assert_eq!(gpu.read(addr, 2), [1, 0]);
    gpu.free(addr);
}

#[test]
fn marked_submission_preflight_refusal_leaves_no_waits() {
    let gpu = FakeGpu::new();
    let (_, mut streams) = gpu
        .open_lanes(
            &["producer", "consumer"],
            StreamOptions {
                markers: 1,
                ..StreamOptions::default()
            },
        )
        .unwrap();
    let (_, mut other) = lanes(&gpu, &["foreign"]);
    let foreign = other[0].mark().unwrap();
    let ready = streams[0].mark().unwrap();
    let consumer = streams[1].shared();
    let invalid = consumer.submit_marked_after::<()>(&[ready, foreign], |_| {
        panic!("invalid waits ran the callback")
    });
    assert!(matches!(invalid, Err(GpuError::Invalid(_))));
    Lane::mark(&*consumer).unwrap();
    let busy = consumer
        .submit_marked_after::<()>(&[ready], |_| panic!("full marker ring ran the callback"));
    assert!(matches!(busy, Err(GpuError::Busy)));
    gpu.run_until_idle();
    assert!(gpu.log().iter().all(|op| matches!(op, FakeOp::Mark { .. })));
}

#[test]
fn marked_submission_callback_errors_keep_waits_and_release_the_marker_slot() {
    let gpu = FakeGpu::new();
    let (_, mut streams) = gpu
        .open_lanes(
            &["producer", "consumer"],
            StreamOptions {
                markers: 1,
                ..StreamOptions::default()
            },
        )
        .unwrap();
    let ready = streams[0].mark().unwrap();
    let consumer = streams[1].shared();
    let foreign = FakeGpu::new();
    let buffer = foreign.alloc(1);
    let call = FakeLibraryCall::new(
        "foreign buffer",
        &[],
        &[("output", foreign.buffer(buffer, 1).unwrap())],
        |_| Ok(()),
    )
    .unwrap();
    assert!(matches!(
        consumer.submit_marked_after(&[ready], |q| q.library_call(&call)),
        Err(GpuError::Invalid(_))
    ));
    assert_eq!(
        consumer.submit_marked_after::<()>(&[ready], |_| Err(GpuError::Busy)),
        Err(GpuError::Busy)
    );
    Lane::mark(&*consumer).unwrap();
    gpu.run_until_idle();
    assert_eq!(
        gpu.log(),
        [
            FakeOp::Mark { lane: 0, value: 1 },
            FakeOp::Await { lane: 1, value: 1 },
            FakeOp::Await { lane: 1, value: 1 },
            FakeOp::Mark { lane: 1, value: 1 },
        ]
    );
    foreign.free(buffer);
}
