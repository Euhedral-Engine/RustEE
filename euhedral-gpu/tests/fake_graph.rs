//! Record, fingerprint, update, re-record and replay on the fake backend. No GPU.
#![cfg(feature = "fake")]

use std::cell::UnsafeCell;
use std::ptr::{copy_nonoverlapping, write_bytes};
use std::sync::Arc;

use euhedral_gpu::fake::{FakeGpu, FakeKernel, FakeModule, FakeOp, FakeStream};
use euhedral_gpu::{
    Args, CompileOptions, Enqueue, Gpu, GpuError, Graph, LaneEnqueue, Launch, Module, Rerecorded,
    Sequence, Stream, StreamOptions,
};

#[path = "common/inbox.rs"]
mod inbox;

use inbox::Retirer;

const WORDS: usize = 8;
const BYTES: usize = WORDS * 4;

fn words(bytes: &[u8]) -> Vec<u32> {
    bytes
        .chunks(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect()
}

fn gpu() -> Arc<FakeGpu> {
    let gpu = FakeGpu::new();
    // scale(dst, src, a): dst[i] = src[i] * a
    gpu.define("scale", |mem, _l, args| {
        let (dst, src, a) = (
            args.read::<u64>(0).unwrap(),
            args.read::<u64>(1).unwrap(),
            args.read::<u32>(2).unwrap(),
        );
        let input = words(mem.bytes(src, BYTES)?);
        let out = mem.bytes_mut(dst, BYTES)?;
        for (i, v) in input.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&(v * a).to_le_bytes());
        }
        Ok(())
    });
    // add1(dst): dst[i] += 1
    gpu.define("add1", |mem, _l, args| {
        let dst = args.read::<u64>(0).unwrap();
        let out = mem.bytes_mut(dst, BYTES)?;
        for chunk in out.chunks_mut(4) {
            let v = u32::from_le_bytes((&*chunk).try_into().unwrap()) + 1;
            chunk.copy_from_slice(&v.to_le_bytes());
        }
        Ok(())
    });
    gpu
}

struct Fixture {
    gpu: Arc<FakeGpu>,
    pool: Arc<euhedral_graph::LanePool>,
    scale: FakeKernel,
    add1: FakeKernel,
    x: u64,
    y: u64,
    /// Host outputs, kept alive in heap cells so recorded copies keep valid provenance across replays.
    out: Box<[UnsafeCell<[u8; BYTES]>; 2]>,
}

impl Fixture {
    /// The fixture, and the two submitters: each lane's stream is owned by the test, not by the fixture.
    fn new() -> (Self, Vec<FakeStream>) {
        let gpu = gpu();
        let module =
            FakeModule::from_source(&gpu, "// kernels", &CompileOptions::default()).unwrap();
        let (pool, s) = gpu
            .open_lanes(&["a", "b"], StreamOptions::default())
            .unwrap();
        let x = gpu.alloc(BYTES);
        let y = gpu.alloc(BYTES);
        let input: Vec<u8> = (0..WORDS as u32)
            .flat_map(|i| (i + 1).to_le_bytes())
            .collect();
        gpu.write(x, &input);
        (
            Self {
                scale: module.kernel("scale").unwrap(),
                add1: module.kernel("add1").unwrap(),
                gpu,
                pool,
                x,
                y,
                out: Box::new([UnsafeCell::new([0; BYTES]), UnsafeCell::new([0; BYTES])]),
            },
            s,
        )
    }

    fn out_ptr(&self, which: usize) -> *mut u8 {
        self.out[which].get().cast::<u8>()
    }

    fn clear_out(&self, which: usize) {
        // SAFETY: called only while the fake device is idle, using the cell's raw pointer so recorded pointers stay valid.
        unsafe { write_bytes(self.out[which].get().cast::<u8>(), 0, BYTES) };
    }

    fn out_words(&self, which: usize) -> Vec<u32> {
        let mut buf = [0u8; BYTES];
        // SAFETY: called only while the fake device is idle, reading through the cell's raw pointer.
        unsafe { copy_nonoverlapping(self.out[which].get().cast::<u8>(), buf.as_mut_ptr(), BYTES) };
        words(&buf)
    }

    fn reference(&self, a: u32) -> Vec<u32> {
        (0..WORDS as u32).map(|i| (i + 1) * a + 1).collect()
    }

    /// The sequence: stream 0 scales, stream 1 adds one behind it, stream 0 copies out behind that.
    fn sequence<S: Sequence<Kernel = FakeKernel>>(
        &self,
        q: &mut S,
        a: u32,
        out: *mut u8,
    ) -> Result<(), GpuError> {
        let (x, y) = (self.x, self.y);
        let scale_args = Args::new().device(y).device(x).arg(a);
        q.submit(0, |e| {
            // SAFETY: fake allocations; the kernels read and write inside them.
            unsafe { e.launch(&self.scale, Launch::linear(WORDS as u32, 8), &scale_args) }
        })?;
        q.order(0, 1)?;
        q.submit(1, |e| {
            // SAFETY: as above.
            unsafe {
                e.launch(
                    &self.add1,
                    Launch::linear(WORDS as u32, 8),
                    &Args::new().device(y),
                )
            }
        })?;
        q.order(1, 0)?;
        q.submit(0, |e| {
            // SAFETY: `out` is a live host buffer of BYTES bytes.
            unsafe { e.copy_to_host(out, y, BYTES) }
        })
    }

    /// The same work submitted directly on the streams.
    fn direct(&self, s: &mut [FakeStream], a: u32, out: *mut u8) {
        let (x, y) = (self.x, self.y);
        let scale_args = Args::new().device(y).device(x).arg(a);
        s[0].submit(|e| {
            // SAFETY: fake allocations.
            unsafe { e.launch(&self.scale, Launch::linear(WORDS as u32, 8), &scale_args) }
        })
        .unwrap();
        let m = s[0].mark().unwrap();
        s[1].await_marker(m).unwrap();
        s[1].submit(|e| {
            // SAFETY: fake allocations.
            unsafe {
                e.launch(
                    &self.add1,
                    Launch::linear(WORDS as u32, 8),
                    &Args::new().device(y),
                )
            }
        })
        .unwrap();
        let m = s[1].mark().unwrap();
        s[0].await_marker(m).unwrap();
        s[0].submit(|e| {
            // SAFETY: `out` is a live host buffer.
            unsafe { e.copy_to_host(out, y, BYTES) }
        })
        .unwrap();
    }

    /// Runs the device idle, then arms a retirement on every stream, runs again and confirms each ticket: whatever the
    /// streams were keeping for the work so far is released.
    fn confirm_everything(&self, s: &mut Vec<FakeStream>) {
        let retirer = Retirer::new(&self.pool);
        for stream in s.drain(..) {
            retirer.arm(stream);
        }
        self.gpu.run_until_idle();
        for (mut stream, ticket) in retirer.settled() {
            assert_eq!(stream.confirm_retired(ticket), None);
            s.push(stream);
        }
        s.sort_by_key(|stream| stream.lane().0);
    }
}

/// Both submitters, borrowed for a recording.
fn pair(s: &mut [FakeStream]) -> [&mut FakeStream; 2] {
    let (a, b) = s.split_at_mut(1);
    [&mut a[0], &mut b[0]]
}

#[test]
fn record_runs_the_sequence_once_for_real() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let _graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2, out))
        .unwrap();
    f.gpu.run_until_idle();
    assert_eq!(f.out_words(0), f.reference(2));
}

#[test]
fn replay_with_updated_arguments_matches_direct_submission() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2, out))
        .unwrap();
    f.gpu.run_until_idle();
    assert_eq!(graph.launches(), 2);
    f.gpu.update(&mut graph, |q| f.sequence(q, 3, out)).unwrap();
    graph.replay(&mut s[0]).unwrap();
    f.gpu.run_until_idle();
    let replayed = f.out_words(0);
    let direct_out = f.out_ptr(1);
    f.direct(&mut s, 3, direct_out);
    f.gpu.run_until_idle();
    assert_eq!(replayed, f.out_words(1), "replay equals direct submission");
    assert_eq!(replayed, f.reference(3));
}

#[test]
fn the_fingerprint_matches_a_probe_of_the_same_sequence() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2, out))
        .unwrap();
    let probed = f.gpu.fingerprint(2, |q| f.sequence(q, 5, out)).unwrap();
    assert_eq!(
        probed,
        graph.fingerprint(),
        "values are not part of the shape"
    );
    let longer = f
        .gpu
        .fingerprint(2, |q| {
            f.sequence(q, 5, out)?;
            q.submit(0, |e| {
                // SAFETY: nothing is enqueued on a probe.
                unsafe { e.launch(&f.add1, Launch::linear(1, 1), &Args::new().device(f.y)) }
            })
        })
        .unwrap();
    assert_ne!(longer, graph.fingerprint());
}

#[test]
fn an_update_of_another_shape_applies_nothing() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2, out))
        .unwrap();
    f.gpu.run_until_idle();
    let r = f.gpu.update(&mut graph, |q| {
        f.sequence(q, 9, out)?;
        q.submit(0, |e| {
            // SAFETY: nothing is enqueued on an update.
            unsafe { e.launch(&f.add1, Launch::linear(1, 1), &Args::new().device(f.y)) }
        })
    });
    assert!(matches!(r, Err(GpuError::ShapeChanged { .. })), "{r:?}");
    f.clear_out(0);
    graph.replay(&mut s[0]).unwrap();
    f.gpu.run_until_idle();
    assert_eq!(
        f.out_words(0),
        f.reference(2),
        "the old arguments still apply"
    );
}

#[test]
fn rerecord_reports_update_or_instantiate() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2, out))
        .unwrap();
    f.gpu.run_until_idle();
    // The same kernels, copying to another host buffer.
    let out2 = f.out_ptr(1);
    let how = f
        .gpu
        .rerecord(&mut graph, &mut pair(&mut s), |q| f.sequence(q, 4, out2))
        .unwrap();
    assert_eq!(how, Rerecorded::Updated);
    f.gpu.run_until_idle();
    f.clear_out(1);
    graph.replay(&mut s[0]).unwrap();
    f.gpu.run_until_idle();
    assert_eq!(f.out_words(1), f.reference(4));
    // Another kernel order: add1 first, then scale, all on stream 0.
    let (x, y) = (f.x, f.y);
    let flipped = |q: &mut <FakeGpu as Gpu>::Sequence<'_>| -> Result<(), GpuError> {
        q.submit(0, |e| {
            // SAFETY: fake allocations and a live host buffer.
            unsafe {
                e.launch(&f.add1, Launch::linear(1, 1), &Args::new().device(y))?;
                e.launch(
                    &f.scale,
                    Launch::linear(WORDS as u32, 8),
                    &Args::new().device(y).device(x).arg(3u32),
                )?;
                e.copy_to_host(out2, y, BYTES)
            }
        })
    };
    let how = f
        .gpu
        .rerecord(&mut graph, &mut pair(&mut s), flipped)
        .unwrap();
    assert_eq!(how, Rerecorded::Instantiated);
    f.gpu.run_until_idle();
    f.clear_out(1);
    graph.replay(&mut s[1]).unwrap();
    f.gpu.run_until_idle();
    let expected: Vec<u32> = (0..WORDS as u32).map(|i| (i + 1) * 3).collect();
    assert_eq!(f.out_words(1), expected);
}

#[test]
fn a_sequence_names_only_its_own_streams() {
    let (f, _s) = Fixture::new();
    f.gpu
        .fingerprint(2, |q| {
            assert!(matches!(q.submit(2, |_| Ok(())), Err(GpuError::Invalid(_))));
            assert!(matches!(q.order(0, 2), Err(GpuError::Invalid(_))));
            assert!(q.order(1, 1).is_ok());
            Ok(())
        })
        .unwrap();
    let _ = &f.pool;
}

#[test]
fn a_replay_keeps_the_recordings_buffers_until_its_retirement_is_confirmed() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let token = Arc::new(());
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| {
            q.submit(0, |e| {
                e.keep(Box::new(token.clone()));
                Ok(())
            })?;
            f.sequence(q, 2, out)
        })
        .unwrap();
    f.gpu.run_until_idle();
    assert_eq!(Arc::strong_count(&token), 2, "the graph holds it");
    graph.replay(&mut s[0]).unwrap();
    let retirer = Retirer::new(&f.pool);
    retirer.arm(s.remove(0));
    drop(graph);
    assert_eq!(
        Arc::strong_count(&token),
        2,
        "the in-flight replay holds it after the graph dropped"
    );
    f.gpu.run_until_idle();
    let (replayed, ticket) = retirer.settled().remove(0);
    s.insert(0, replayed);
    assert_eq!(s[0].confirm_retired(ticket), None);
    // The recording's own run handed the same values to both streams, which hold them until they retire too.
    f.confirm_everything(&mut s);
    assert_eq!(
        Arc::strong_count(&token),
        1,
        "released by the confirmations"
    );
}

/// `Fixture::sequence`, with `token` kept for the recording's life.
fn keeping<S: Sequence<Kernel = FakeKernel>>(
    f: &Fixture,
    q: &mut S,
    token: Arc<()>,
    out: *mut u8,
) -> Result<(), GpuError> {
    q.submit(0, |e| {
        e.keep(Box::new(token));
        Ok(())
    })?;
    f.sequence(q, 2, out)
}

#[test]
fn a_rerecord_replaces_the_old_recordings_buffers() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let (first, second) = (Arc::new(()), Arc::new(()));
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| keeping(&f, q, first.clone(), out))
        .unwrap();
    assert_eq!(Arc::strong_count(&first), 2);
    f.gpu
        .rerecord(&mut graph, &mut pair(&mut s), |q| {
            keeping(&f, q, second.clone(), out)
        })
        .unwrap();
    assert_eq!(
        Arc::strong_count(&first),
        2,
        "the old recording's own run still holds them"
    );
    f.gpu.run_until_idle();
    f.confirm_everything(&mut s);
    assert_eq!(
        Arc::strong_count(&first),
        1,
        "the old buffers are not accumulated"
    );
    assert_eq!(Arc::strong_count(&second), 2);
    drop(graph);
    f.confirm_everything(&mut s);
    assert_eq!(Arc::strong_count(&second), 1);
}

#[test]
fn a_failed_recording_keeps_its_buffers_until_the_run_retired() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let token = Arc::new(());
    let failed = f.gpu.record(&mut pair(&mut s), |q| {
        q.submit(0, |e| {
            e.keep(Box::new(token.clone()));
            Ok(())
        })?;
        f.sequence(q, 2, out)?;
        Err(GpuError::Invalid("the caller gave up".into()))
    });
    assert!(matches!(failed, Err(GpuError::Invalid(_))));
    assert_eq!(
        Arc::strong_count(&token),
        2,
        "the real run may still read the buffer: the streams hold it"
    );
    f.gpu.run_until_idle();
    assert_eq!(f.out_words(0), f.reference(2), "the run completed");
    f.confirm_everything(&mut s);
    assert_eq!(Arc::strong_count(&token), 1);
}

#[test]
fn a_graph_dropped_right_after_recording_leaves_the_run_its_buffers() {
    let (f, mut s) = Fixture::new();
    let out = f.out_ptr(0);
    let token = Arc::new(());
    let graph = f
        .gpu
        .record(&mut pair(&mut s), |q| keeping(&f, q, token.clone(), out))
        .unwrap();
    drop(graph);
    assert_eq!(Arc::strong_count(&token), 2, "the run in flight holds it");
    f.gpu.run_until_idle();
    f.confirm_everything(&mut s);
    assert_eq!(Arc::strong_count(&token), 1);
}

/// One launch of `add1`, programmatic or not, on stream 0.
fn one_launch<S: Sequence<Kernel = FakeKernel>>(
    q: &mut S,
    f: &Fixture,
    programmatic: bool,
) -> Result<(), GpuError> {
    q.submit(0, |e| {
        // SAFETY: a fake allocation; the kernel reads and writes inside it.
        unsafe {
            e.launch(
                &f.add1,
                Launch::linear(WORDS as u32, 8).programmatic(programmatic),
                &Args::new().device(f.y),
            )
        }
    })
}

#[test]
fn the_programmatic_flag_changes_the_fingerprint_and_a_body_with_it_does_not_hit_a_recording_without()
 {
    let (f, mut s) = Fixture::new();
    let plain = f.gpu.fingerprint(1, |q| one_launch(q, &f, false)).unwrap();
    let flagged = f.gpu.fingerprint(1, |q| one_launch(q, &f, true)).unwrap();
    assert_ne!(plain, flagged);
    assert_eq!(
        plain,
        f.gpu.fingerprint(1, |q| one_launch(q, &f, false)).unwrap()
    );
    let mut graph = f
        .gpu
        .record(&mut [&mut s[0]], |q| one_launch(q, &f, false))
        .unwrap();
    assert_eq!(graph.fingerprint(), plain);
    let r = f.gpu.update(&mut graph, |q| one_launch(q, &f, true));
    assert!(matches!(r, Err(GpuError::ShapeChanged { .. })), "{r:?}");
    f.gpu
        .update(&mut graph, |q| one_launch(q, &f, false))
        .unwrap();
}

#[test]
fn the_fake_reports_whether_a_launch_was_programmatic() {
    let (f, mut s) = Fixture::new();
    for programmatic in [false, true] {
        s[0].submit(|e| {
            // SAFETY: a fake allocation.
            unsafe {
                e.launch(
                    &f.add1,
                    Launch::linear(1, 1).programmatic(programmatic),
                    &Args::new().device(f.y),
                )
            }
        })
        .unwrap();
    }
    f.gpu.run_until_idle();
    let flags: Vec<bool> = f
        .gpu
        .log()
        .iter()
        .filter_map(|op| match op {
            FakeOp::Launch { programmatic, .. } => Some(*programmatic),
            _ => None,
        })
        .collect();
    assert_eq!(flags, [false, true]);
}
