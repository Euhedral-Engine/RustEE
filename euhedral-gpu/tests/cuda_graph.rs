//! CUDA graph record, replay, update and re-record. Every test skips, passing, when no driver or device is present.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_methods,
    reason = "the test thread is not a lattice worker: it polls, sleeps and runs peer threads"
)]

#[path = "common/inbox.rs"]
mod inbox;
#[path = "common/skip.rs"]
mod skip;

use std::sync::Arc;
use std::time::{Duration, Instant};

use euhedral_gpu::cuda::{CudaGpu, CudaKernel, CudaModule, CudaStream};
use euhedral_gpu::{
    Args, CompileOptions, Enqueue, Gpu, GpuError, Graph, LaneEnqueue, Launch, Module, Rerecorded,
    Sequence, Stream, StreamOptions,
};
use euhedral_graph::{LanePool, Marker};
use euhedral_memory::cuda::{DeviceMemory, PinnedHost};
use euhedral_memory::{Backend, Block, LocationId};

const OPS: &str = include_str!("kernels/ops.cu");
const OPS_PTX: &[u8] = include_bytes!("kernels/ops.ptx");
const N: usize = 4096;
const BYTES: usize = N * 4;

fn ops(gpu: &Arc<CudaGpu>) -> Option<CudaModule> {
    if gpu.driver_version() >= 13010 {
        Some(
            CudaModule::from_image(gpu, OPS_PTX)
                .expect("the prebuilt test kernels load on a 13.1 driver"),
        )
    } else {
        match CudaModule::from_source(gpu, OPS, &CompileOptions::default()) {
            Ok(module) => Some(module),
            Err(e) => {
                skip::skip(format_args!("no way to compile the test kernels ({e})"));
                None
            }
        }
    }
}

fn wait_until(limit: Duration, mut condition: impl FnMut() -> bool) -> bool {
    let start = Instant::now();
    while !condition() {
        if start.elapsed() > limit {
            return false;
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    true
}

/// A device, two streams, the test kernels and buffers: x (floats), y, z and a pinned output.
struct Fixture {
    gpu: Arc<CudaGpu>,
    pool: Arc<LanePool>,
    axpb: CudaKernel,
    add: CudaKernel,
    spin: CudaKernel,
    mem: DeviceMemory,
    pinned: PinnedHost,
    x: Block,
    y: Block,
    z: Block,
    /// Pinned host buffers: `out[0]` and `out[1]`.
    out: [Block; 2],
}

impl Fixture {
    /// The fixture and its two submitters: each lane's stream is owned by the test, not by the fixture. Declare the
    /// streams after the fixture, so they drop (and end their work) first.
    fn new() -> Option<(Self, Vec<CudaStream>)> {
        let gpu = match CudaGpu::open(0) {
            Ok(gpu) => gpu,
            Err(e) => {
                skip::skip(format_args!("no CUDA device: skipped ({e})"));
                return None;
            }
        };
        let module = ops(&gpu)?;
        let (pool, mut s) = gpu
            .open_lanes(&["a", "b"], StreamOptions::default())
            .unwrap();
        let mem = DeviceMemory {
            device: gpu.device().clone(),
            location: LocationId(0),
        };
        let pinned = PinnedHost::new(gpu.device().clone(), LocationId(1), 0);
        let (x, y, z) = (
            mem.alloc(BYTES as u64).unwrap(),
            mem.alloc(BYTES as u64).unwrap(),
            mem.alloc(BYTES as u64).unwrap(),
        );
        let out = [
            pinned.alloc(BYTES as u64).unwrap(),
            pinned.alloc(BYTES as u64).unwrap(),
        ];
        let fixture = Self {
            axpb: module.kernel("axpb").unwrap(),
            add: module.kernel("add_u32").unwrap(),
            spin: module.kernel("spin").unwrap(),
            gpu,
            pool,
            mem,
            pinned,
            x,
            y,
            z,
            out,
        };
        // x[i] = i / 4 (exact in f32), uploaded through the output buffer.
        let init = fixture.out_words_mut(0);
        for (i, v) in init.iter_mut().enumerate() {
            *v = (i as f32 * 0.25).to_bits();
        }
        s[0].submit(|q| {
            // SAFETY: valid blocks; the marker below is waited for before the buffers are used again.
            unsafe { q.copy_to_device(fixture.x.addr, fixture.out[0].addr as *const u8, BYTES) }
        })
        .unwrap();
        fixture.settle(&mut s, 0);
        Some((fixture, s))
    }

    #[allow(
        clippy::mut_from_ref,
        reason = "pinned host memory that the device writes; tests touch it between settled runs"
    )]
    fn out_words_mut(&self, which: usize) -> &mut [u32] {
        // SAFETY: a pinned block of BYTES bytes that this fixture owns; tests touch it only between settled runs.
        unsafe { std::slice::from_raw_parts_mut(self.out[which].addr as *mut u32, N) }
    }

    fn out_words(&self, which: usize) -> Vec<u32> {
        self.out_words_mut(which).to_vec()
    }

    /// Waits (from the test thread) for everything submitted so far on stream `which`, and the streams it joined.
    fn settle(&self, s: &mut [CudaStream], which: usize) {
        let m: Marker = s[which].mark().unwrap();
        assert!(
            wait_until(Duration::from_secs(10), || self.pool.reached(m)),
            "the work ends"
        );
    }

    /// The CPU's answer for `axpb(a, b)` followed by `add_u32(+3)` over the bits.
    fn reference(&self, a: f32, b: f32) -> Vec<u32> {
        (0..N)
            .map(|i| a.mul_add(i as f32 * 0.25, b).to_bits().wrapping_add(3))
            .collect()
    }

    /// The sequence: stream 0 computes y = a x + b, stream 1 adds 3 to y's bits into z behind it, and stream 0
    /// copies z to `out[which]` behind that.
    fn sequence<S: Sequence<Kernel = CudaKernel>>(
        &self,
        q: &mut S,
        a: f32,
        b: f32,
        which: usize,
    ) -> Result<(), GpuError> {
        let first = Args::new()
            .device(self.y.addr)
            .device(self.x.addr)
            .arg(a)
            .arg(b)
            .arg(N as u32);
        let second = Args::new()
            .device(self.z.addr)
            .device(self.y.addr)
            .arg(3u32)
            .arg(N as u32);
        let geometry = Launch::linear(N as u32, 256);
        q.submit(0, |e| {
            // SAFETY: matching arguments over live blocks, which the fixture keeps until the work retires.
            unsafe { e.launch(&self.axpb, geometry, &first) }
        })?;
        q.order(0, 1)?;
        q.submit(1, |e| {
            // SAFETY: as above.
            unsafe { e.launch(&self.add, geometry, &second) }
        })?;
        q.order(1, 0)?;
        q.submit(0, |e| {
            // SAFETY: as above; the pinned output outlives the work.
            unsafe { e.copy_to_host(self.out[which].addr as *mut u8, self.z.addr, BYTES) }
        })
    }

    /// As `sequence`, with one more launch (`z += extra`) before the copy.
    fn sequence_extra<S: Sequence<Kernel = CudaKernel>>(
        &self,
        q: &mut S,
        a: f32,
        b: f32,
        extra: u32,
        which: usize,
    ) -> Result<(), GpuError> {
        let first = Args::new()
            .device(self.y.addr)
            .device(self.x.addr)
            .arg(a)
            .arg(b)
            .arg(N as u32);
        let second = Args::new()
            .device(self.z.addr)
            .device(self.y.addr)
            .arg(3u32)
            .arg(N as u32);
        let third = Args::new()
            .device(self.z.addr)
            .device(self.z.addr)
            .arg(extra)
            .arg(N as u32);
        let geometry = Launch::linear(N as u32, 256);
        q.submit(0, |e| {
            // SAFETY: matching arguments over live blocks, which the fixture keeps until the work retires.
            unsafe { e.launch(&self.axpb, geometry, &first) }
        })?;
        q.order(0, 1)?;
        q.submit(1, |e| {
            // SAFETY: as above.
            unsafe { e.launch(&self.add, geometry, &second) }
        })?;
        q.order(1, 0)?;
        q.submit(0, |e| {
            // SAFETY: as above; the pinned output outlives the work.
            unsafe {
                e.launch(&self.add, geometry, &third)?;
                e.copy_to_host(self.out[which].addr as *mut u8, self.z.addr, BYTES)
            }
        })
    }

    /// The same work submitted directly, with markers between the streams.
    fn direct(&self, s: &mut [CudaStream], a: f32, b: f32, which: usize) {
        let first = Args::new()
            .device(self.y.addr)
            .device(self.x.addr)
            .arg(a)
            .arg(b)
            .arg(N as u32);
        let second = Args::new()
            .device(self.z.addr)
            .device(self.y.addr)
            .arg(3u32)
            .arg(N as u32);
        let geometry = Launch::linear(N as u32, 256);
        s[0].submit(|e| {
            // SAFETY: matching arguments over live blocks.
            unsafe { e.launch(&self.axpb, geometry, &first) }
        })
        .unwrap();
        let m = s[0].mark().unwrap();
        s[1].await_marker(m).unwrap();
        s[1].submit(|e| {
            // SAFETY: as above.
            unsafe { e.launch(&self.add, geometry, &second) }
        })
        .unwrap();
        let m = s[1].mark().unwrap();
        s[0].await_marker(m).unwrap();
        s[0].submit(|e| {
            // SAFETY: as above.
            unsafe { e.copy_to_host(self.out[which].addr as *mut u8, self.z.addr, BYTES) }
        })
        .unwrap();
    }

    /// Arms a retirement on every stream, waits for both, and confirms them: whatever the streams were keeping for
    /// the work so far is released.
    fn confirm_everything(&self, s: &mut Vec<CudaStream>) {
        let retirer = inbox::Retirer::new(&self.pool);
        let count = s.len();
        for stream in s.drain(..) {
            retirer.arm(stream);
        }
        let mut settled = Vec::new();
        assert!(
            wait_until(Duration::from_secs(10), || {
                settled.extend(retirer.settled());
                settled.len() >= count
            }),
            "the retirements arrive"
        );
        for (mut stream, ticket) in settled {
            assert_eq!(stream.confirm_retired(ticket), None);
            s.push(stream);
        }
        s.sort_by_key(|stream| stream.lane().0);
    }

    fn clear(&self, s: &mut [CudaStream]) {
        self.settle(s, 0);
        self.settle(s, 1);
        self.out_words_mut(0).fill(0);
        self.out_words_mut(1).fill(0);
        s[0].submit(|q| {
            // SAFETY: live blocks; settled before the next use.
            unsafe {
                q.memset(self.y.addr, 0, BYTES)?;
                q.memset(self.z.addr, 0, BYTES)
            }
        })
        .unwrap();
        self.settle(s, 0);
    }
}

/// Both submitters, borrowed for a recording.
fn pair(s: &mut [CudaStream]) -> [&mut CudaStream; 2] {
    let (a, b) = s.split_at_mut(1);
    [&mut a[0], &mut b[0]]
}

impl Drop for Fixture {
    fn drop(&mut self) {
        // SAFETY: nothing runs on the device any more; the blocks are unused.
        unsafe {
            for b in [self.x, self.y, self.z] {
                self.mem.free(b);
            }
            for b in self.out {
                self.pinned.free(b);
            }
        }
    }
}

#[test]
fn record_runs_the_sequence_once_and_replay_repeats_it() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 1.5, -2.0, 0))
        .unwrap();
    assert_eq!(graph.launches(), 2);
    f.settle(&mut s, 0);
    let reference = f.reference(1.5, -2.0);
    assert!(
        f.out_words(0) == reference,
        "the recording ran the sequence for real"
    );
    f.clear(&mut s);
    graph.replay(&mut s[0]).unwrap();
    f.settle(&mut s, 0);
    assert!(f.out_words(0) == reference, "the replay repeats it");
    drop(graph);
}

#[test]
fn replay_matches_direct_submission_bit_for_bit() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 0.5, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    f.clear(&mut s);
    graph.replay(&mut s[0]).unwrap();
    f.settle(&mut s, 0);
    let replayed = f.out_words(0);
    f.clear(&mut s);
    f.direct(&mut s, 0.5, 1.0, 1);
    f.settle(&mut s, 0);
    assert!(
        replayed == f.out_words(1),
        "replay equals direct submission"
    );
    assert!(replayed == f.reference(0.5, 1.0));
}

#[test]
fn a_replay_runs_on_any_stream() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2.0, 0.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    f.clear(&mut s);
    graph.replay(&mut s[1]).unwrap();
    f.settle(&mut s, 1);
    assert!(f.out_words(0) == f.reference(2.0, 0.0));
}

#[test]
fn a_graph_and_its_submitter_move_to_another_thread_and_replay_there() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2.0, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    f.clear(&mut s);
    // The owner hands the graph and lane b's submitter to another thread, as a frame would carry them to a worker.
    // Nothing is locked: only the owner can use them.
    let mut b = s.remove(1);
    let (graph, mut b) = std::thread::scope(|scope| {
        scope
            .spawn(move || {
                for _ in 0..20 {
                    graph.replay(&mut b).unwrap();
                }
                (graph, b)
            })
            .join()
            .unwrap()
    });
    f.settle(std::slice::from_mut(&mut b), 0);
    assert!(f.out_words(0) == f.reference(2.0, 1.0));
    assert_eq!(f.gpu.poisoned(), None);
    drop((graph, b));
}

#[test]
fn replays_with_changing_arguments_match_direct_submission() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 9.0, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    for a in [0.5f32, 1.0, 2.0, 3.5] {
        f.clear(&mut s);
        f.gpu
            .update(&mut graph, |q| f.sequence(q, a, 1.0, 0))
            .unwrap();
        graph.replay(&mut s[0]).unwrap();
        f.settle(&mut s, 0);
        let replayed = f.out_words(0);
        f.clear(&mut s);
        f.direct(&mut s, a, 1.0, 1);
        f.settle(&mut s, 0);
        assert!(
            replayed == f.out_words(1),
            "a = {a}: replay equals direct submission"
        );
        assert!(replayed == f.reference(a, 1.0), "a = {a}: and the CPU");
    }
}

#[test]
fn updates_between_replays_do_not_touch_a_replay_in_flight() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    // One stream: a spin, then y[dst] = a x + 0.5, with the destination an argument.
    let sequence = |q: &mut euhedral_gpu::cuda::CudaSequence<'_>, a: f32, dst: u64| {
        let args = Args::new()
            .device(dst)
            .device(f.x.addr)
            .arg(a)
            .arg(0.5f32)
            .arg(N as u32);
        q.submit(0, |e| {
            // SAFETY: matching arguments over live blocks.
            unsafe {
                e.launch(
                    &f.spin,
                    Launch::linear(1, 1),
                    &Args::new().arg(75_000_000u64),
                )?;
                e.launch(&f.axpb, Launch::linear(N as u32, 256), &args)
            }
        })
    };
    let mut graph = f
        .gpu
        .record(&mut [&mut s[0]], |q| sequence(q, 9.0, f.y.addr))
        .unwrap();
    f.clear(&mut s);
    f.gpu
        .update(&mut graph, |q| sequence(q, 1.0, f.y.addr))
        .unwrap();
    graph.replay(&mut s[0]).unwrap();
    // The first replay is still spinning: the update must not reach it.
    f.gpu
        .update(&mut graph, |q| sequence(q, 2.0, f.z.addr))
        .unwrap();
    graph.replay(&mut s[0]).unwrap();
    s[0].submit(|q| {
        // SAFETY: live blocks; settled below.
        unsafe {
            q.copy_to_host(f.out[0].addr as *mut u8, f.y.addr, BYTES)?;
            q.copy_to_host(f.out[1].addr as *mut u8, f.z.addr, BYTES)
        }
    })
    .unwrap();
    f.settle(&mut s, 0);
    let expected = |a: f32| -> Vec<u32> {
        (0..N)
            .map(|i| a.mul_add(i as f32 * 0.25, 0.5).to_bits())
            .collect()
    };
    assert!(
        f.out_words(0) == expected(1.0),
        "replay 1 read its own arguments"
    );
    assert!(
        f.out_words(1) == expected(2.0),
        "replay 2 read its own arguments"
    );
}

#[test]
fn the_probe_fingerprint_equals_the_recordings() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2.0, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    let probed = f
        .gpu
        .fingerprint(2, |q| f.sequence(q, 9.0, -4.0, 0))
        .unwrap();
    assert_eq!(
        probed,
        graph.fingerprint(),
        "values are not part of the shape"
    );
    let other_output = f
        .gpu
        .fingerprint(2, |q| f.sequence(q, 2.0, 1.0, 1))
        .unwrap();
    assert_ne!(
        other_output,
        graph.fingerprint(),
        "a copy to another address is another shape"
    );
}

#[test]
fn an_update_of_another_shape_applies_nothing() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2.0, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    // The same launches with another geometry.
    let r = f.gpu.update(&mut graph, |q| {
        let first = Args::new()
            .device(f.y.addr)
            .device(f.x.addr)
            .arg(7.0f32)
            .arg(7.0f32)
            .arg(N as u32);
        q.submit(0, |e| {
            // SAFETY: matching arguments over live blocks (nothing is enqueued on an update).
            unsafe { e.launch(&f.axpb, Launch::linear(N as u32, 128), &first) }
        })
    });
    assert!(matches!(r, Err(GpuError::ShapeChanged { .. })), "{r:?}");
    f.clear(&mut s);
    graph.replay(&mut s[0]).unwrap();
    f.settle(&mut s, 0);
    assert!(
        f.out_words(0) == f.reference(2.0, 1.0),
        "the previous arguments still apply"
    );
}

#[test]
fn a_rerecord_of_the_same_topology_updates_in_place() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 1.5, -2.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    f.clear(&mut s);
    // The same launches, copying to the other output buffer.
    let how = f
        .gpu
        .rerecord(&mut graph, &mut pair(&mut s), |q| {
            f.sequence(q, 2.0, 0.5, 1)
        })
        .unwrap();
    assert_eq!(how, Rerecorded::Updated);
    f.settle(&mut s, 0);
    assert!(
        f.out_words(1) == f.reference(2.0, 0.5),
        "the re-recording ran for real"
    );
    f.clear(&mut s);
    graph.replay(&mut s[0]).unwrap();
    f.settle(&mut s, 0);
    assert!(
        f.out_words(1) == f.reference(2.0, 0.5),
        "the replay writes the new buffer"
    );
    assert!(
        f.out_words(0).iter().all(|&w| w == 0),
        "and not the old one"
    );
    // The node handles of the original graph still name the executable's nodes.
    f.clear(&mut s);
    f.gpu
        .update(&mut graph, |q| f.sequence(q, 3.0, 0.0, 1))
        .unwrap();
    graph.replay(&mut s[0]).unwrap();
    f.settle(&mut s, 0);
    assert!(
        f.out_words(1) == f.reference(3.0, 0.0),
        "an update after a re-record takes effect"
    );
}

#[test]
fn a_rerecord_of_another_topology_instantiates_anew() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 1.5, -2.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    f.clear(&mut s);
    let how = f
        .gpu
        .rerecord(&mut graph, &mut pair(&mut s), |q| {
            f.sequence_extra(q, 2.0, 0.5, 5, 0)
        })
        .unwrap();
    assert_eq!(how, Rerecorded::Instantiated);
    assert_eq!(graph.launches(), 3);
    f.settle(&mut s, 0);
    let expected: Vec<u32> = f
        .reference(2.0, 0.5)
        .into_iter()
        .map(|w| w.wrapping_add(5))
        .collect();
    assert!(f.out_words(0) == expected, "the re-recording ran for real");
    f.clear(&mut s);
    graph.replay(&mut s[0]).unwrap();
    f.settle(&mut s, 0);
    assert!(
        f.out_words(0) == expected,
        "the new executable replays the new topology"
    );
    f.clear(&mut s);
    f.gpu
        .update(&mut graph, |q| f.sequence_extra(q, 4.0, 0.5, 9, 0))
        .unwrap();
    graph.replay(&mut s[0]).unwrap();
    f.settle(&mut s, 0);
    let expected: Vec<u32> = f
        .reference(4.0, 0.5)
        .into_iter()
        .map(|w| w.wrapping_add(9))
        .collect();
    assert!(f.out_words(0) == expected, "and takes updates");
}

#[test]
fn a_failed_capture_never_disturbs_the_real_work() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    // Pageable host memory. This driver captures such a copy without complaint, so the capture is also failed by
    // the test hook, as a driver that refuses the copy would fail it.
    let pageable: Vec<u8> = (0..BYTES).map(|i| (i * 7 % 251) as u8).collect();
    let result = f.gpu.record(&mut pair(&mut s), |q| {
        q.submit(1, |e| {
            // SAFETY: `pageable` outlives the work (settled below); `z` is a live block.
            unsafe { e.copy_to_device(f.z.addr, pageable.as_ptr(), BYTES) }
        })?;
        q.fail_capture();
        q.order(1, 0)?;
        q.submit(0, |e| {
            // SAFETY: a live block and a pinned output.
            unsafe { e.copy_to_host(f.out[0].addr as *mut u8, f.z.addr, BYTES) }
        })
    });
    assert!(
        matches!(result, Err(GpuError::Capture(_))),
        "{:?}",
        result.map(|_| ())
    );
    f.settle(&mut s, 0);
    f.settle(&mut s, 1);
    let got: Vec<u8> = f
        .out_words(0)
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    assert!(got == pageable, "the real work ran and is correct");
    assert_eq!(f.gpu.poisoned(), None);
    // The streams and their shadows are usable again: direct submission, then a recording.
    f.clear(&mut s);
    f.direct(&mut s, 2.0, 1.0, 0);
    f.settle(&mut s, 0);
    assert!(f.out_words(0) == f.reference(2.0, 1.0));
    f.clear(&mut s);
    let graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 1.0, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    assert!(f.out_words(0) == f.reference(1.0, 1.0));
    drop(graph);
}

#[test]
fn an_error_in_the_closure_ends_the_capture_and_frees_the_streams() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let result = f.gpu.record(&mut pair(&mut s), |q| {
        f.sequence(q, 1.0, 1.0, 0)?;
        Err(GpuError::Invalid("the caller gave up".into()))
    });
    assert!(
        matches!(result, Err(GpuError::Invalid(_))),
        "{:?}",
        result.map(|_| ())
    );
    f.settle(&mut s, 0);
    f.settle(&mut s, 1);
    assert!(
        f.out_words(0) == f.reference(1.0, 1.0),
        "the work submitted before the error ran"
    );
    f.clear(&mut s);
    let graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2.0, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    assert!(f.out_words(0) == f.reference(2.0, 1.0));
    drop(graph);
}

#[test]
fn a_graph_dropped_after_a_replay_leaves_the_replay_its_buffers() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let token = Arc::new(());
    let mut graph = f
        .gpu
        .record(&mut pair(&mut s), |q| {
            q.submit(0, |e| {
                e.keep(Box::new(token.clone()));
                Ok(())
            })?;
            f.sequence(q, 2.0, 1.0, 0)
        })
        .unwrap();
    f.settle(&mut s, 0);
    f.clear(&mut s);
    assert_eq!(Arc::strong_count(&token), 2, "the graph holds it");
    // A long spin ahead of the replay keeps it in flight while the graph drops.
    s[0].submit(|q| {
        // SAFETY: `spin` takes one 64-bit argument and touches no memory.
        unsafe {
            q.launch(
                &f.spin,
                Launch::linear(1, 1),
                &Args::new().arg(125_000_000u64),
            )
        }
    })
    .unwrap();
    graph.replay(&mut s[0]).unwrap();
    let retirer = inbox::Retirer::new(&f.pool);
    retirer.arm(s.remove(0));
    drop(graph);
    assert_eq!(
        Arc::strong_count(&token),
        2,
        "the replay in flight holds the buffers after the graph dropped"
    );
    let mut arrived = Vec::new();
    assert!(wait_until(Duration::from_secs(10), || {
        arrived.extend(retirer.settled());
        !arrived.is_empty()
    }));
    let (replayed, ticket) = arrived.remove(0);
    s.insert(0, replayed);
    assert!(
        f.out_words(0) == f.reference(2.0, 1.0),
        "the replay completed with its buffers"
    );
    assert_eq!(s[0].confirm_retired(ticket), None);
    // The recording's own run handed the same values to both streams, which hold them until they retire too.
    f.confirm_everything(&mut s);
    assert_eq!(
        Arc::strong_count(&token),
        1,
        "released by the confirmations"
    );
}

#[test]
fn a_panic_in_the_recording_closure_ends_the_capture() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = f.gpu.record(&mut pair(&mut s), |q| {
            f.sequence(q, 1.0, 1.0, 0)?;
            panic!("the caller's closure panicked");
        });
    }));
    assert!(panicked.is_err());
    f.settle(&mut s, 0);
    f.settle(&mut s, 1);
    f.clear(&mut s);
    // The streams and their shadows left capture mode: a new recording works.
    let graph = f
        .gpu
        .record(&mut pair(&mut s), |q| f.sequence(q, 2.0, 1.0, 0))
        .unwrap();
    f.settle(&mut s, 0);
    assert!(f.out_words(0) == f.reference(2.0, 1.0));
    drop(graph);
}

#[test]
fn a_failed_capture_keeps_its_buffers_until_the_real_run_retired() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let token = Arc::new(());
    // A long spin ahead of the copy keeps the real run in flight when the recording fails.
    let failed = f.gpu.record(&mut pair(&mut s), |q| {
        q.submit(0, |e| {
            e.keep(Box::new(token.clone()));
            // SAFETY: `spin` takes one 64-bit argument and touches no memory.
            unsafe {
                e.launch(
                    &f.spin,
                    Launch::linear(1, 1),
                    &Args::new().arg(125_000_000u64),
                )
            }
        })?;
        f.sequence(q, 2.0, 1.0, 0)?;
        q.fail_capture();
        Ok(())
    });
    assert!(
        matches!(failed, Err(GpuError::Capture(_))),
        "{:?}",
        failed.map(|_| ())
    );
    assert_eq!(
        Arc::strong_count(&token),
        2,
        "the real run is still in flight: the streams hold its buffers"
    );
    f.confirm_everything(&mut s);
    assert_eq!(
        Arc::strong_count(&token),
        1,
        "released once the run retired"
    );
    assert!(
        f.out_words(0) == f.reference(2.0, 1.0),
        "the real run completed"
    );
}

#[test]
fn a_graph_dropped_right_after_recording_leaves_the_run_its_buffers() {
    let Some((f, mut s)) = Fixture::new() else {
        return;
    };
    f.clear(&mut s);
    let token = Arc::new(());
    let graph = f
        .gpu
        .record(&mut pair(&mut s), |q| {
            q.submit(0, |e| {
                e.keep(Box::new(token.clone()));
                // SAFETY: `spin` takes one 64-bit argument and touches no memory.
                unsafe {
                    e.launch(
                        &f.spin,
                        Launch::linear(1, 1),
                        &Args::new().arg(125_000_000u64),
                    )
                }
            })?;
            f.sequence(q, 2.0, 1.0, 0)
        })
        .unwrap();
    drop(graph);
    assert_eq!(
        Arc::strong_count(&token),
        2,
        "the recording's run is in flight: the streams hold its buffers"
    );
    f.confirm_everything(&mut s);
    assert_eq!(Arc::strong_count(&token), 1);
    assert!(f.out_words(0) == f.reference(2.0, 1.0), "the run completed");
}
