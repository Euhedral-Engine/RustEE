use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Condvar, Mutex};
use std::thread;
#[cfg(not(miri))]
use std::time::{Duration, Instant};

use crate::fake::{FakeGpu, FakeKernel, FakeModule, FakeQueue};
use crate::{Args, Dim3, Enqueue, GpuError, Launch, Module, StreamOptions};

use super::super::GraphBody;

pub(super) const KEY: (u16, u32, u64) = (1, 0, 7);

/// A kernel that adds its second argument to the word its first names.
pub(super) fn rig() -> (Arc<FakeGpu>, Arc<FakeQueue>, FakeKernel, u64) {
    let gpu = FakeGpu::new();
    gpu.define("addv", |mem, _launch, args| {
        let at = args.read::<u64>(0).unwrap();
        let by = args.read::<u32>(1).unwrap();
        let word = mem.bytes_mut(at, 4)?;
        let v = u32::from_le_bytes(word.try_into().unwrap()) + by;
        word.copy_from_slice(&v.to_le_bytes());
        Ok(())
    });
    let lanes = crate::open_shared_lanes(
        &gpu,
        &[(
            "lane",
            StreamOptions {
                markers: 1024,
                ..StreamOptions::default()
            },
        )],
    )
    .expect("a lane");
    let lane = lanes.pool.lane(euhedral_graph::LaneId(0)).unwrap().clone();
    let module = FakeModule::from_source(&gpu, "addv", &Default::default()).unwrap();
    let kernel = module.kernel("addv").unwrap();
    let word = gpu.alloc(4);
    (gpu, lane, kernel, word)
}

pub(super) fn word(gpu: &FakeGpu, at: u64) -> u32 {
    u32::from_le_bytes(gpu.read(at, 4).try_into().unwrap())
}

/// `launches` launches that add `by` to the word, and a value kept for them.
pub(super) struct Adds<'a> {
    pub(super) kernel: &'a FakeKernel,
    pub(super) word: u64,
    pub(super) launches: u32,
    pub(super) by: u32,
    pub(super) keeps: Option<Arc<AtomicUsize>>,
    /// Called inside every pass, to hold threads together.
    pub(super) inside: Option<&'a Barrier>,
}

struct Counted(Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

impl GraphBody<FakeGpu> for Adds<'_> {
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        if let Some(barrier) = self.inside {
            barrier.wait();
        }
        for _ in 0..self.launches {
            let launch = Launch {
                grid: Dim3::x(1),
                block: Dim3::x(32),
                shared_bytes: 0,
                programmatic: false,
            };
            // SAFETY: a live fake allocation.
            unsafe {
                enq.launch(
                    self.kernel,
                    launch,
                    &Args::new().device(self.word).arg(self.by),
                )?
            };
        }
        if let Some(count) = &self.keeps {
            enq.keep(Box::new(Counted(count.clone())));
        }
        Ok(())
    }
}

pub(super) fn body<'a>(kernel: &'a FakeKernel, word: u64, launches: u32, by: u32) -> Adds<'a> {
    Adds {
        kernel,
        word,
        launches,
        by,
        keeps: None,
        inside: None,
    }
}

/// A body that counts its calls.
pub(super) struct Calls<'a> {
    pub(super) inner: Adds<'a>,
    pub(super) calls: usize,
}

impl GraphBody<FakeGpu> for Calls<'_> {
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        self.calls += 1;
        self.inner.enqueue(enq)
    }
}

/// A body that asks for a library stream once `library` is set.
pub(super) struct Library<'a> {
    pub(super) inner: Adds<'a>,
    pub(super) library: bool,
}

impl GraphBody<FakeGpu> for Library<'_> {
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        if self.library {
            let _ = enq.raw_stream();
        }
        self.inner.enqueue(enq)
    }
}

/// Deadline-bounded round barrier for multi-threaded tests.
pub(super) struct RoundGate {
    state: Mutex<(usize, usize)>,
    ready: Condvar,
    parties: usize,
    aborted: AtomicBool,
}

impl RoundGate {
    pub(super) fn new(parties: usize) -> Self {
        Self {
            state: Mutex::new((0, 0)),
            ready: Condvar::new(),
            parties,
            aborted: AtomicBool::new(false),
        }
    }

    pub(super) fn abort(&self) {
        self.aborted.store(true, Ordering::Release);
        let _guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        self.ready.notify_all();
    }

    pub(super) fn wait(&self, round: usize) -> bool {
        let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let epoch = guard.1;
        guard.0 += 1;
        if guard.0 == self.parties {
            guard.0 = 0;
            guard.1 += 1;
            self.ready.notify_all();
            return !self.aborted.load(Ordering::Acquire);
        }
        #[cfg(not(miri))]
        let deadline = Instant::now() + Duration::from_secs(10);
        while guard.1 == epoch {
            if self.aborted.load(Ordering::Acquire) {
                return false;
            }
            #[cfg(not(miri))]
            {
                let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                    self.aborted.store(true, Ordering::Release);
                    self.ready.notify_all();
                    panic!("round {round}: peer threads never reached the round gate");
                };
                let (next, _) = self
                    .ready
                    .wait_timeout(guard, rem)
                    .unwrap_or_else(|e| e.into_inner());
                guard = next;
            }
            #[cfg(miri)]
            {
                let _ = round;
                guard = self.ready.wait(guard).unwrap_or_else(|e| e.into_inner());
            }
        }
        !self.aborted.load(Ordering::Acquire)
    }
}

pub(super) struct AbortOnDrop<'a>(pub(super) &'a RoundGate);

impl Drop for AbortOnDrop<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.abort();
        }
    }
}
