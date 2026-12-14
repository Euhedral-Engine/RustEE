use std::io;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_core::frames::{Frame, FrameBox, FrameHeader};
use euhedral_graph::Timeline;

use super::{
    BlockingStepResult, CancelBinder, CancelHandle, CancelTable, CompletionTarget,
    DirectCompletion, DirectKind, MultiPieceKind, PollEmit, PrimitiveOp, ShortTransfer,
    StepOutcome, SubmitPrimitiveError, Transport,
};
use crate::{Buf, Cancelled, IoBackend, IoBuf, IoDone, IoDoneOwned, OpId, Region, Then};

struct NoopTransport;

impl Transport for NoopTransport {
    fn backend(&self) -> IoBackend {
        IoBackend::Positional
    }

    fn timelines(&self) -> Vec<Arc<dyn Timeline>> {
        Vec::new()
    }

    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        _limit: Option<Duration>,
        _binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        Err(SubmitPrimitiveError::Io {
            error: io::Error::other("unused in transport unit test"),
            op,
            buf,
            target,
        })
    }

    fn cancel(&self, _id: OpId) {}

    fn poll_partition(&self, _partition: usize, _limit: u64, _sink: &mut dyn PollEmit) -> usize {
        0
    }

    fn execute_blocking_step(
        &self,
        _op: &PrimitiveOp,
        _buf: Option<&mut Buf>,
    ) -> BlockingStepResult {
        BlockingStepResult::Error(io::Error::other("unused in transport unit test"))
    }
}

#[derive(Default)]
struct CaptureEmit {
    emitted: Vec<FrameBox>,
    promoted: usize,
    lost: usize,
}

impl PollEmit for CaptureEmit {
    fn emit(&mut self, frame: FrameBox) {
        self.emitted.push(frame);
    }

    fn promote_short(&mut self, _short: ShortTransfer) {
        self.promoted += 1;
    }

    fn note_lost(&mut self) {
        self.lost += 1;
    }
}

struct ResultFrame<T> {
    value: Option<T>,
}

impl<T: Send + 'static> Frame for ResultFrame<T> {}

fn result_frame<T: Send + 'static>(id: u64, value: T) -> FrameBox {
    FrameBox::new(FrameHeader::new(id), ResultFrame { value: Some(value) })
}

fn take_result<T: Send + 'static>(frame: FrameBox) -> T {
    frame
        .downcast::<ResultFrame<T>>()
        .expect("ResultFrame")
        .into_inner()
        .1
        .value
        .expect("result present")
}

fn cancelled_handle() -> CancelHandle {
    let table = CancelTable::new(4);
    let (id, handle) = table.alloc().expect("cancel slot");
    table.cancel(id, &NoopTransport);
    assert!(handle.is_cancelled());
    handle
}

fn interrupted_error() -> io::Error {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        io::Error::from_raw_os_error(libc::EINTR)
    }
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    {
        io::Error::new(io::ErrorKind::Interrupted, "interrupted")
    }
}

#[test]
fn direct_completion_finish_cancelled_short_transfer_and_write_eintr() {
    const TOTAL: usize = 16;

    // (a) Short read (0 < n < total) with a cancelled handle: never promotes, delivers Cancelled(n).
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let calls_ref = calls.clone();
        let direct = DirectCompletion {
            then: Then::Io(Box::new(move |done| {
                calls_ref.fetch_add(1, Ordering::Relaxed);
                result_frame(1, done)
            })),
            kind: DirectKind::Transfer {
                kind: MultiPieceKind::Read { file: 1, offset: 0 },
                total: TOTAL,
                piece_size: TOTAL,
            },
            deadline: None,
            hash: None,
            cancel: Some(cancelled_handle()),
        };
        let mut sink = CaptureEmit::default();
        let buf = Buf::Vec(IoBuf {
            bytes: vec![0u8; TOTAL],
            filled: 0,
        });
        direct.finish(buf, Ok(StepOutcome::Bytes(5)), &mut sink);

        assert_eq!(sink.promoted, 0);
        assert_eq!(sink.lost, 0);
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        assert_eq!(sink.emitted.len(), 1);
        let done: IoDone = take_result(sink.emitted.pop().unwrap());
        let err = done.result.expect_err("cancelled short read must fail");
        assert_eq!(Cancelled::moved_of(&err), Some(5));
    }

    // (a2) Short read with caller-owned memory: never promotes, returns buffer and Cancelled(n).
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let calls_ref = calls.clone();
        let mut owned = vec![0u8; TOTAL];
        let buf = Buf::Region(Region::of(&mut owned));
        let direct = DirectCompletion {
            then: Then::owned(
                owned,
                Box::new(move |done| {
                    calls_ref.fetch_add(1, Ordering::Relaxed);
                    result_frame(2, done)
                }),
            ),
            kind: DirectKind::Transfer {
                kind: MultiPieceKind::Read { file: 1, offset: 0 },
                total: TOTAL,
                piece_size: TOTAL,
            },
            deadline: None,
            hash: None,
            cancel: Some(cancelled_handle()),
        };
        let mut sink = CaptureEmit::default();
        direct.finish(buf, Ok(StepOutcome::Bytes(6)), &mut sink);

        assert_eq!(sink.promoted, 0);
        assert_eq!(sink.lost, 0);
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        assert_eq!(sink.emitted.len(), 1);
        let done: IoDoneOwned<Vec<u8>> = take_result(sink.emitted.pop().unwrap());
        assert_eq!(done.buf.as_ref().map(Vec::len), Some(TOTAL));
        let err = done
            .result
            .expect_err("cancelled owned short read must fail");
        assert_eq!(Cancelled::moved_of(&err), Some(6));
    }

    // (b) Short write (0 < n < total) with a cancelled handle: never promotes, sets owned_filled = n,
    //     and delivers Cancelled(n).
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let calls_ref = calls.clone();
        let mut owned = vec![0xABu8; TOTAL];
        let mut buf = Buf::Region(Region::of(&mut owned));
        // Pre-seed a sentinel filled count != 7 to verify finish() sets owned_filled explicitly.
        buf.set_owned_filled(TOTAL);
        let direct = DirectCompletion {
            then: Then::owned(
                owned,
                Box::new(move |done| {
                    calls_ref.fetch_add(1, Ordering::Relaxed);
                    result_frame(3, done)
                }),
            ),
            kind: DirectKind::Transfer {
                kind: MultiPieceKind::Write { file: 1, offset: 0 },
                total: TOTAL,
                piece_size: TOTAL,
            },
            deadline: None,
            hash: None,
            cancel: Some(cancelled_handle()),
        };
        let mut sink = CaptureEmit::default();
        direct.finish(buf, Ok(StepOutcome::Bytes(7)), &mut sink);

        assert_eq!(sink.promoted, 0);
        assert_eq!(sink.lost, 0);
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        assert_eq!(sink.emitted.len(), 1);
        let done: IoDoneOwned<Vec<u8>> = take_result(sink.emitted.pop().unwrap());
        assert_eq!(done.buf.as_ref().map(Vec::len), Some(TOTAL));
        assert_eq!(done.filled, 7);
        let err = done.result.expect_err("cancelled short write must fail");
        assert_eq!(Cancelled::moved_of(&err), Some(7));
    }

    // (c) Write EINTR / Interrupted with a cancelled handle: never promotes, sets owned_filled = 0,
    //     and delivers Cancelled(0).
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let calls_ref = calls.clone();
        let mut owned = vec![0xCDu8; TOTAL];
        let mut buf = Buf::Region(Region::of(&mut owned));
        // Pre-seed a non-zero sentinel to verify finish() resets owned_filled to 0.
        buf.set_owned_filled(TOTAL);
        let direct = DirectCompletion {
            then: Then::owned(
                owned,
                Box::new(move |done| {
                    calls_ref.fetch_add(1, Ordering::Relaxed);
                    result_frame(4, done)
                }),
            ),
            kind: DirectKind::Transfer {
                kind: MultiPieceKind::Write { file: 1, offset: 0 },
                total: TOTAL,
                piece_size: TOTAL,
            },
            deadline: None,
            hash: None,
            cancel: Some(cancelled_handle()),
        };
        let mut sink = CaptureEmit::default();
        direct.finish(buf, Err(interrupted_error()), &mut sink);

        assert_eq!(sink.promoted, 0);
        assert_eq!(sink.lost, 0);
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        assert_eq!(sink.emitted.len(), 1);
        let done: IoDoneOwned<Vec<u8>> = take_result(sink.emitted.pop().unwrap());
        assert_eq!(done.buf.as_ref().map(Vec::len), Some(TOTAL));
        assert_eq!(done.filled, 0);
        let err = done.result.expect_err("cancelled write EINTR must fail");
        assert_eq!(Cancelled::moved_of(&err), Some(0));
    }
}
