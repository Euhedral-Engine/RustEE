//! A separate test binary keeps the process-wide logger private to these tests.
#![cfg(not(loom))]

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, RunnableFrame, TypedFrame};
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::utils::TaskPool;
use log::{LevelFilter, Log, Metadata, Record, set_logger, set_max_level};
use std::cell::Cell;
use std::error::Error;
use std::fmt;
use std::panic::panic_any;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Once, mpsc};
use std::time::Duration;

struct FormattingLogger;

thread_local! {
    static POOL_REPORTS: Cell<bool> = const { Cell::new(false) };
    static LOGGER_PAYLOAD_DROPS: Cell<usize> = const { Cell::new(0) };
    static REPORTS: Cell<usize> = const { Cell::new(0) };
}

impl Log for FormattingLogger {
    fn enabled(&self, _: &Metadata<'_>) -> bool {
        true
    }

    fn log(&self, record: &Record<'_>) {
        REPORTS.set(REPORTS.get() + 1);
        if POOL_REPORTS.get() {
            panic_any(PanickingLoggerPayload);
        }
        let _ = record.args().to_string();
        panic!("logger failed after formatting");
    }

    fn flush(&self) {}
}

#[derive(Debug)]
struct Original {
    panic_in_display: bool,
    formats: AtomicUsize,
    finalized: AtomicUsize,
    received_original: AtomicUsize,
}

impl Original {
    fn frame(panic_in_display: bool) -> (FrameBox, Arc<Self>) {
        install_logger();
        REPORTS.set(0);
        let error = Arc::new(Self {
            panic_in_display,
            formats: AtomicUsize::new(0),
            finalized: AtomicUsize::new(0),
            received_original: AtomicUsize::new(0),
        });
        (
            FrameBox::new(FrameHeader::new(0), Fail(error.clone())),
            error,
        )
    }

    fn check(&self) {
        assert_eq!(self.formats.load(Ordering::Relaxed), 1);
        assert_eq!(self.finalized.load(Ordering::Relaxed), 1);
        assert_eq!(self.received_original.load(Ordering::Relaxed), 1);
        assert_eq!(REPORTS.get(), 1);
    }
}

impl Error for Original {}

impl fmt::Display for Original {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.formats.fetch_add(1, Ordering::Relaxed);
        if self.panic_in_display {
            panic!("error formatting failed");
        }
        f.write_str("failure")
    }
}

struct Fail(Arc<Original>);

impl Frame for Fail {
    fn execute(&mut self, _: &mut FrameHeader) -> Result<(), FrameError> {
        Err(FrameError::failed(self.0.clone()))
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
        frame.0.finalized.fetch_add(1, Ordering::Relaxed);
        if let Some(original) = error
            .source()
            .and_then(|e| e.downcast_ref::<Arc<Original>>())
            && Arc::ptr_eq(original, &frame.0)
        {
            frame.0.received_original.fetch_add(1, Ordering::Relaxed);
        }
    }
}

#[test]
fn a_failed_frame_receives_its_original_error_when_logging_panics() {
    for panic_in_display in [true, false] {
        let (frame, error) = Original::frame(panic_in_display);
        DefaultExecutor::new().run(frame);
        error.check();
    }
}

#[test]
fn a_batch_finalizes_the_failed_frame_and_runs_the_suffix_when_logging_panics() {
    for panic_in_display in [true, false] {
        let (frame, error) = Original::frame(panic_in_display);
        let ran = Arc::new(AtomicUsize::new(0));
        let count = ran.clone();
        let next = RunnableFrame::new(
            1,
            Arc::new(move || {
                count.fetch_add(1, Ordering::Relaxed);
            }),
        );
        let mut frames = vec![frame, next.into_box()];
        DefaultExecutor::new().run_batch(&mut frames);
        error.check();
        assert_eq!(ran.load(Ordering::Relaxed), 1);
        assert!(frames.is_empty());
    }
}

fn install_logger() {
    static INSTALL: Once = Once::new();
    INSTALL.call_once(|| {
        set_logger(&FormattingLogger).unwrap();
        set_max_level(LevelFilter::Error);
    });
}

struct PanickingLoggerPayload;

impl Drop for PanickingLoggerPayload {
    fn drop(&mut self) {
        LOGGER_PAYLOAD_DROPS.set(LOGGER_PAYLOAD_DROPS.get() + 1);
        panic_any(SecondaryLoggerPayload);
    }
}

struct SecondaryLoggerPayload;

impl Drop for SecondaryLoggerPayload {
    fn drop(&mut self) {
        panic!("secondary logger payload was dropped");
    }
}

#[test]
fn a_worker_runs_the_next_queued_task_when_logging_panics() {
    install_logger();
    let pool = TaskPool::new("task-pool-logging", 1);
    let (release, wait) = mpsc::channel();
    assert!(
        pool.execute(move || {
            wait.recv()
                .expect("test did not release the panicking task");
            POOL_REPORTS.set(true);
            panic!("pooled task failed");
        })
        .is_ok()
    );

    let (completed, result) = mpsc::channel();
    assert!(
        pool.execute(move || {
            completed
                .send((REPORTS.get(), LOGGER_PAYLOAD_DROPS.get()))
                .unwrap();
        })
        .is_ok()
    );

    pool.shutdown();
    release.send(()).unwrap();
    assert_eq!(
        result
            .recv_timeout(Duration::from_secs(10))
            .expect("worker did not run the next queued task"),
        (1, 1)
    );
}

#[test]
fn an_invalid_worker_name_returns_a_closed_pool_when_logging_panics() {
    install_logger();
    REPORTS.set(0);
    LOGGER_PAYLOAD_DROPS.set(0);
    POOL_REPORTS.set(true);
    let pool = TaskPool::new("invalid\0name", 1);
    POOL_REPORTS.set(false);

    let calls = Arc::new(AtomicUsize::new(0));
    let task_calls = calls.clone();
    let Err(task) = pool.execute(move || {
        task_calls.fetch_add(1, Ordering::Relaxed);
    }) else {
        panic!("pool with an invalid worker name accepted a task");
    };
    assert_eq!(calls.load(Ordering::Relaxed), 0);
    task();
    assert_eq!(calls.load(Ordering::Relaxed), 1);
    assert_eq!(REPORTS.get(), 1);
    assert_eq!(LOGGER_PAYLOAD_DROPS.get(), 1);
}
