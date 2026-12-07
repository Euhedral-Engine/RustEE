//! The engine's state machines against the simulated `Sys`: every operation's success, error and
//! short transfers, the ring and its fallbacks, a full submission queue, held-back frames.

use std::cell::Cell;
use std::collections::VecDeque;
use std::io;
use std::net::SocketAddr;
use std::path::Path;
#[cfg(any(target_os = "linux", target_os = "android"))]
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use euhedral_core::frames::{Frame, FrameBox, FrameHeader, TypedFrame};

use super::handles::{Claim, RouteState};
use super::sim::{Op, Sim};
use super::sys::{
    Handle, IORING_VERSION_3, RingProbe, SockAddr, hresult_error, socket_status_error,
    verbatim_path,
};
use super::{Engine, Join, JoinClaim, MAX_PIECE};
use crate::DEFAULT_PIECE;
use crate::{
    AsyncIoOptions, Buf, Cancelled, Create, DirEntry, DirEntryKind, Engine as EngineTrait,
    IoBackend, IoBuf, IoDone, IoDoneOwned, LimitPassed, OpId, OpenSpec, Region, Request, Then,
    is_lost,
};

/// Minimal hand-driven front used by simulated Windows engine unit tests.
struct TestFront {
    pending: AtomicUsize,
    held: Mutex<VecDeque<FrameBox>>,
}

impl TestFront {
    fn new() -> Self {
        Self {
            pending: AtomicUsize::new(0),
            held: Mutex::new(VecDeque::new()),
        }
    }

    fn pending(&self) -> usize {
        self.pending.load(Ordering::Acquire)
    }

    fn reap(
        &self,
        engine: &dyn EngineTrait,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.pending() == 0 {
            return 0;
        }
        let mut handed = 0u64;
        {
            let mut held = self.held.lock().unwrap();
            while handed < demand {
                let Some(frame) = held.pop_front() else {
                    break;
                };
                if stop(&frame) {
                    held.push_front(frame);
                    return handed;
                }
                self.pending.fetch_sub(1, Ordering::AcqRel);
                consumer(frame);
                handed += 1;
            }
            if handed >= demand || !held.is_empty() {
                return handed;
            }
        }
        let handed = Cell::new(handed);
        engine.poll(&mut || handed.get() < demand, &mut |frame| {
            if is_lost(&frame) {
                self.pending.fetch_sub(1, Ordering::AcqRel);
                return true;
            }
            if stop(&frame) {
                self.held.lock().unwrap().push_back(frame);
                return false;
            }
            self.pending.fetch_sub(1, Ordering::AcqRel);
            consumer(frame);
            handed.set(handed.get() + 1);
            true
        });
        handed.get()
    }
}

/// A completion frame: carries what the operation ended with.
struct Done {
    done: Option<IoDone>,
    raw: Option<io::Result<usize>>,
    owned: Option<IoDoneOwned<Vec<u8>>>,
}

impl Frame for Done {}

fn io_then(tag: u64) -> Then {
    Then::Io(Box::new(move |done| {
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: Some(done),
                raw: None,
                owned: None,
            },
        )
    }))
}

/// An operation on caller-owned memory: the region of `memory`, and the continuation that holds
/// it.
fn owned_op(mut memory: Vec<u8>, tag: u64) -> (Buf, Then) {
    let region = Region::of(&mut memory);
    let then = Then::owned(
        memory,
        Box::new(move |done| {
            FrameBox::new(
                FrameHeader::new(tag),
                Done {
                    done: None,
                    raw: None,
                    owned: Some(done),
                },
            )
        }),
    );
    (Buf::Region(region), then)
}

fn raw_then(tag: u64) -> Then {
    Then::Raw(Box::new(move |result| {
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: None,
                raw: Some(result),
                owned: None,
            },
        )
    }))
}

fn full_probe() -> RingProbe {
    RingProbe {
        version: IORING_VERSION_3,
        emulated: false,
        read: true,
        write: true,
    }
}

/// An engine over a simulated `Sys`, driven as `AsyncIo` drives its engine.
struct Harness {
    sim: Arc<Sim>,
    engine: Arc<Engine>,
    front: Arc<TestFront>,
}

impl Harness {
    fn new() -> Self {
        Self::with(None, true, MAX_PIECE)
    }

    fn with(probe: Option<RingProbe>, ioring: bool, max_piece: usize) -> Self {
        let options = AsyncIoOptions {
            windows_ioring: ioring,
            ..AsyncIoOptions::default()
        };
        Self::with_options(probe, options, max_piece)
    }

    fn with_options(probe: Option<RingProbe>, options: AsyncIoOptions, max_piece: usize) -> Self {
        let sim = Arc::new(Sim::new());
        sim.set_probe(probe);
        let engine = Engine::new(sim.clone(), &options, max_piece).unwrap();
        Self {
            sim,
            engine: Arc::new(engine),
            front: Arc::new(TestFront::new()),
        }
    }

    fn submit(&self, request: Request, buf: IoBuf, then: Then) -> io::Result<()> {
        self.submit_limited(request, buf, then, None).map(|_| ())
    }

    fn submit_limited(
        &self,
        request: Request,
        buf: IoBuf,
        then: Then,
        limit: Option<Duration>,
    ) -> io::Result<OpId> {
        self.front.pending.fetch_add(1, Ordering::AcqRel);
        let started = self
            .engine
            .submit(request, buf.into(), then, limit, &Cell::new(false));
        if started.is_err() {
            self.front.pending.fetch_sub(1, Ordering::AcqRel);
        }
        started.map_err(|refused| refused.error)
    }

    fn read(&self, file: Handle, offset: u64, len: usize, tag: u64) -> io::Result<()> {
        let buf = IoBuf {
            bytes: vec![0; len],
            filled: 0,
        };
        self.submit(
            Request::Read {
                file,
                offset,
                piece: DEFAULT_PIECE,
            },
            buf,
            io_then(tag),
        )
    }

    fn read_owned(&self, file: Handle, offset: u64, memory: Vec<u8>, tag: u64) -> io::Result<()> {
        let (buf, then) = owned_op(memory, tag);
        self.front.pending.fetch_add(1, Ordering::AcqRel);
        let started = self.engine.submit(
            Request::Read {
                file,
                offset,
                piece: DEFAULT_PIECE,
            },
            buf,
            then,
            None,
            &Cell::new(false),
        );
        if started.is_err() {
            self.front.pending.fetch_sub(1, Ordering::AcqRel);
        }
        started.map(|_| ()).map_err(|refused| refused.error)
    }

    fn write(&self, file: Handle, offset: u64, bytes: &[u8], tag: u64) -> io::Result<()> {
        let buf = IoBuf {
            bytes: bytes.to_vec(),
            filled: bytes.len(),
        };
        self.submit(Request::Write { file, offset }, buf, io_then(tag))
    }

    fn write_owned(&self, file: Handle, offset: u64, memory: Vec<u8>, tag: u64) -> io::Result<()> {
        let (buf, then) = owned_op(memory, tag);
        self.front.pending.fetch_add(1, Ordering::AcqRel);
        let started = self.engine.submit(
            Request::Write { file, offset },
            buf,
            then,
            None,
            &Cell::new(false),
        );
        if started.is_err() {
            self.front.pending.fetch_sub(1, Ordering::AcqRel);
        }
        started.map(|_| ()).map_err(|refused| refused.error)
    }

    /// One poll with `stop`.
    fn pull_with(&self, stop: &mut dyn FnMut(&FrameBox) -> bool) -> Vec<TypedFrame<Done>> {
        let mut out = Vec::new();
        self.front.reap(
            &*self.engine,
            &mut |frame| out.push(frame.downcast::<Done>().expect("a Done frame")),
            stop,
            u64::MAX,
        );
        out
    }

    /// One poll that takes at most `demand` completions.
    fn pull_n(&self, demand: u64) -> Vec<TypedFrame<Done>> {
        let mut out = Vec::new();
        self.front.reap(
            &*self.engine,
            &mut |frame| out.push(frame.downcast::<Done>().expect("a Done frame")),
            &mut |_| false,
            demand,
        );
        out
    }

    /// Polls until `count` completions came out (and checks nothing hangs).
    fn drain(&self, count: usize) -> Vec<TypedFrame<Done>> {
        let mut out = Vec::new();
        for _ in 0..1000 {
            out.extend(self.pull_with(&mut |_| false));
            if out.len() >= count {
                break;
            }
        }
        assert_eq!(out.len(), count, "the operations completed");
        out.sort_by_key(|done| done.header().id_hash());
        out
    }

    fn one(&self) -> TypedFrame<Done> {
        self.drain(1).pop().unwrap()
    }

    fn pending(&self) -> usize {
        self.front.pending()
    }
}

fn content(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i * 7 + i / 251) as u8).collect()
}

fn ended(done: TypedFrame<Done>) -> IoDone {
    done.into_inner().1.done.expect("an I/O completion")
}

#[test]
fn a_read_is_cut_into_pieces_and_ends_once_with_its_bytes() {
    let h = Harness::with(None, true, 4096);
    let data = content(3 * 4096 + 123);
    let file = h.sim.file(&data);
    h.read(file, 0, data.len(), 1).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), data.len());
    assert_eq!(done.buf.filled, data.len());
    assert_eq!(done.buf.bytes, data);
    let reads = h.sim.log().iter().filter(|l| l.starts_with("read")).count();
    assert_eq!(reads, 4, "pieces of at most 4096 bytes");
    assert_eq!(h.pending(), 0);
}

/// A read's own piece, below the engine's limit, sets what each call moves.
#[test]
fn a_read_goes_in_pieces_of_the_size_its_request_names() {
    let h = Harness::new();
    let data = content(3 * 10_000 + 5);
    let file = h.sim.file(&data);
    let buf = IoBuf {
        bytes: vec![0; data.len()],
        filled: 0,
    };
    let request = Request::Read {
        file,
        offset: 0,
        piece: 10_000,
    };
    h.submit(request, buf, io_then(1)).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), data.len());
    assert_eq!(done.buf.bytes, data);
    let reads = h.sim.log().iter().filter(|l| l.starts_with("read")).count();
    assert_eq!(reads, 4, "pieces of at most 10000 bytes");
}

/// A piece up to the limit reads whole what the default would cut in many.
#[test]
fn a_read_of_the_largest_piece_goes_in_one_call() {
    let h = Harness::new();
    let data = content(3 * DEFAULT_PIECE + 5);
    let file = h.sim.file(&data);
    let buf = IoBuf {
        bytes: vec![0; data.len()],
        filled: 0,
    };
    let request = Request::Read {
        file,
        offset: 0,
        piece: MAX_PIECE,
    };
    h.submit(request, buf, io_then(1)).unwrap();
    let done = ended(h.one());
    assert_eq!(done.buf.bytes, data);
    let reads = h.sim.log().iter().filter(|l| l.starts_with("read")).count();
    assert_eq!(reads, 1);
}

/// A send's own piece sets what each call moves.
#[test]
fn a_send_goes_in_pieces_of_the_size_its_request_names() {
    let h = Harness::new();
    let sock = h.sim.sock();
    let data = content(250);
    let buf = IoBuf {
        bytes: data.clone(),
        filled: data.len(),
    };
    h.submit(Request::Send { sock, piece: 100 }, buf, io_then(1))
        .unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 250);
    assert_eq!(h.sim.sent(sock), data);
    let sends = h.sim.log().iter().filter(|l| l.starts_with("Send")).count();
    assert_eq!(sends, 3, "pieces of at most 100 bytes");
}

/// The write piece of the options sets what each call of a write moves.
#[test]
fn a_write_goes_in_pieces_of_the_write_piece_of_the_options() {
    let options = AsyncIoOptions {
        write_piece: MAX_PIECE,
        ..AsyncIoOptions::default()
    };
    let h = Harness::with_options(None, options, MAX_PIECE);
    let file = h.sim.file(&[]);
    let data = content(600 * 1024);
    h.write(file, 0, &data, 1).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), data.len());
    let writes = h
        .sim
        .log()
        .iter()
        .filter(|l| l.starts_with("write"))
        .count();
    assert_eq!(writes, 1);
    assert_eq!(h.sim.file_data(file), data);
}

#[test]
fn a_short_transfer_is_continued_with_the_rest() {
    let h = Harness::new();
    h.sim.cap_transfers(1000);
    let data = content(5000);
    let file = h.sim.file(&data);
    h.read(file, 0, 5000, 1).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 5000);
    assert_eq!(done.buf.bytes, data);
    let reads = h.sim.log().iter().filter(|l| l.starts_with("read")).count();
    assert_eq!(reads, 5);
}

#[test]
fn a_read_at_the_end_fails_and_one_that_ends_inside_returns_the_bytes() {
    let h = Harness::new();
    let data = content(100);
    let file = h.sim.file(&data);
    h.read(file, 8192, 4096, 1).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
    h.read(file, 40, 4096, 2).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 60);
    assert_eq!(&done.buf.bytes[..done.buf.filled], &data[40..]);
}

#[test]
fn a_call_that_fails_at_once_ends_with_its_error_and_the_rest_still_complete() {
    let h = Harness::new();
    let file = h.sim.file(&content(4096));
    h.sim
        .fail_next_call(Op::Read, io::Error::from_raw_os_error(1117));
    h.read(file, 0, 100, 1).unwrap();
    h.read(file, 0, 100, 2).unwrap();
    let mut done = h.drain(2);
    let second = ended(done.pop().unwrap());
    let first = ended(done.pop().unwrap());
    assert_eq!(first.result.unwrap_err().raw_os_error(), Some(1117));
    assert_eq!(second.result.unwrap(), 100);
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_call_that_fails_in_its_completion_ends_with_that_error() {
    let h = Harness::new();
    let file = h.sim.file(&content(4096));
    h.sim
        .fail_next_completion(Op::Read, io::Error::from_raw_os_error(995));
    h.read(file, 0, 100, 1).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.raw_os_error(), Some(995));
}

#[test]
fn a_write_moves_every_byte_in_pieces_at_its_offset() {
    let h = Harness::with(None, true, 1000);
    let file = h.sim.file(&[9; 10]);
    let data = content(2500);
    h.write(file, 10, &data, 1).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 2500);
    let mut expected = vec![9; 10];
    expected.extend_from_slice(&data);
    assert_eq!(h.sim.file_data(file), expected);
}

#[test]
fn a_handle_opened_without_overlapped_io_is_refused() {
    let h = Harness::new();
    let file = h.sim.synchronous_file(&content(100));
    let error = h.read(file, 0, 10, 1).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    let error = h.write(file, 0, b"x", 1).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(h.pending(), 0, "nothing was submitted");
}

#[test]
fn every_handle_joins_the_port_once_before_its_first_operation() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap();
    h.read(file, 10, 10, 2).unwrap();
    h.drain(2);
    let associated = h
        .sim
        .log()
        .iter()
        .filter(|l| l.starts_with("associate"))
        .count();
    assert_eq!(associated, 1);
}

#[test]
fn sends_and_receives_move_bytes_in_pieces() {
    let h = Harness::with(None, true, 100);
    let sock = h.sim.sock();
    let data = content(250);
    let buf = IoBuf {
        bytes: data.clone(),
        filled: data.len(),
    };
    h.submit(
        Request::Send {
            sock,
            piece: DEFAULT_PIECE,
        },
        buf,
        io_then(1),
    )
    .unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 250);
    assert_eq!(h.sim.sent(sock), data);

    h.sim.feed(sock, b"hello");
    let buf = IoBuf {
        bytes: vec![0; 64],
        filled: 0,
    };
    h.submit(Request::Recv { sock }, buf, io_then(2)).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 5);
    assert_eq!(&done.buf.bytes[..done.buf.filled], b"hello");

    // The peer's end of stream: a receive of nothing.
    let buf = IoBuf {
        bytes: vec![0; 64],
        filled: 0,
    };
    h.submit(Request::Recv { sock }, buf, io_then(3)).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 0);
}

#[test]
fn a_datagram_is_one_operation_to_its_address() {
    let h = Harness::new();
    let sock = h.sim.sock();
    let to: SocketAddr = "127.0.0.1:9000".parse().unwrap();
    let buf = IoBuf {
        bytes: vec![5; 30],
        filled: 30,
    };
    h.submit(Request::SendTo { sock, to }, buf, io_then(1))
        .unwrap();
    let done = ended(h.one());
    // One operation: the call's result is the result, whatever it moved.
    assert_eq!(done.result.unwrap(), 30);
    assert!(h.sim.log().iter().any(|l| l == "send_to family 2"));
}

#[test]
fn an_accept_updates_the_context_and_yields_the_new_socket() {
    let h = Harness::new();
    let listener = h.sim.sock();
    h.submit(Request::Accept { listener }, IoBuf::default(), raw_then(1))
        .unwrap();
    let accepted = h.one().raw.take().unwrap().unwrap();
    let log = h.sim.log();
    assert!(log.iter().any(|l| l.starts_with("accept socket")));
    assert!(log.iter().any(|l| l.starts_with("update accept")));
    assert!(
        !h.sim.closed_sockets().contains(&accepted),
        "the caller owns it"
    );
}

#[test]
fn a_new_socket_is_made_for_the_family_of_the_address_and_is_the_callers() {
    let h = Harness::new();
    for (to, v4) in [
        (std::net::SocketAddr::from(([127, 0, 0, 1], 80)), true),
        (std::net::SocketAddr::from(([0u16; 8], 80)), false),
    ] {
        let sock = h.engine.new_socket(to).unwrap();
        assert!(
            h.sim
                .log()
                .iter()
                .any(|l| l.starts_with(&format!("new socket {sock:#x} v4 {v4}")))
        );
        assert!(!h.sim.closed_sockets().contains(&sock));
        // It connects: the engine joins it to the port and binds it.
        h.submit(Request::Connect { sock, to }, IoBuf::default(), raw_then(1))
            .unwrap();
        assert!(h.one().raw.take().unwrap().is_ok());
    }
}

#[test]
fn a_failed_accept_closes_the_socket_it_made() {
    for fail_update in [false, true] {
        let h = Harness::new();
        let listener = h.sim.sock();
        if fail_update {
            h.sim.fail_context_updates();
        } else {
            h.sim
                .fail_next_completion(Op::Accept, io::Error::from_raw_os_error(10054));
        }
        h.submit(Request::Accept { listener }, IoBuf::default(), raw_then(1))
            .unwrap();
        assert!(h.one().raw.take().unwrap().is_err());
        assert_eq!(
            h.sim.closed_sockets().len(),
            1,
            "fail_update = {fail_update}"
        );
    }
}

#[test]
fn a_connect_binds_connects_and_updates_the_context() {
    let h = Harness::new();
    let sock = h.sim.sock();
    let to: SocketAddr = "[::1]:80".parse().unwrap();
    h.submit(Request::Connect { sock, to }, IoBuf::default(), raw_then(1))
        .unwrap();
    assert_eq!(h.one().raw.take().unwrap().unwrap(), 0);
    let log = h.sim.log();
    let position = |what: &str| log.iter().position(|l| l.starts_with(what)).unwrap();
    assert!(position("bind") < position("connect"));
    assert!(position("connect") < position("update connect"));
    assert!(
        log.iter().any(|l| l.ends_with("family 23")),
        "bound to the IPv6 any"
    );

    h.sim
        .fail_next_completion(Op::Connect, io::Error::from_raw_os_error(10061));
    h.submit(Request::Connect { sock, to }, IoBuf::default(), raw_then(2))
        .unwrap();
    let error = h.one().raw.take().unwrap().unwrap_err();
    assert_eq!(
        error.raw_os_error(),
        Some(10061),
        "WSAECONNREFUSED, as Winsock says it"
    );
}

#[test]
fn open_and_rename_run_on_the_pool_and_come_out_of_the_poll() {
    let h = Harness::new();
    let dir = Path::new("scratch");
    h.sim.put_file(&dir.join("a"), b"abc");
    let spec = OpenSpec::default();
    h.submit(
        Request::Open {
            path: dir.join("a"),
            spec,
        },
        IoBuf::default(),
        raw_then(1),
    )
    .unwrap();
    assert_eq!(h.pending(), 1);
    let handle = h.one().raw.take().unwrap().unwrap();
    // The new handle is a file the engine can read.
    h.read(handle, 0, 3, 2).unwrap();
    assert_eq!(ended(h.one()).buf.bytes, b"abc");

    // A missing file is an error; creating one is not.
    h.submit(
        Request::Open {
            path: dir.join("b"),
            spec,
        },
        IoBuf::default(),
        raw_then(3),
    )
    .unwrap();
    let error = h.one().raw.take().unwrap().unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::NotFound);
    let create = OpenSpec {
        create: Create::New,
        write: true,
        ..spec
    };
    h.submit(
        Request::Open {
            path: dir.join("b"),
            spec: create,
        },
        IoBuf::default(),
        raw_then(4),
    )
    .unwrap();
    assert!(h.one().raw.take().unwrap().is_ok());

    h.submit(
        Request::Rename {
            from: dir.join("a"),
            to: dir.join("c"),
        },
        IoBuf::default(),
        raw_then(5),
    )
    .unwrap();
    assert!(h.one().raw.take().unwrap().is_ok());
    assert!(h.sim.path_exists(&dir.join("c")) && !h.sim.path_exists(&dir.join("a")));
    assert_eq!(h.pending(), 0);
}

#[test]
fn file_len_runs_on_the_pool_and_comes_out_of_the_poll() {
    let h = Harness::new();
    let file = h.sim.file(&content(5000));
    h.submit(Request::FileLen { file }, IoBuf::default(), raw_then(1))
        .unwrap();
    assert_eq!(h.pending(), 1);
    assert_eq!(h.one().raw.take().unwrap().unwrap(), 5000);
    let empty = h.sim.file(b"");
    h.submit(
        Request::FileLen { file: empty },
        IoBuf::default(),
        raw_then(2),
    )
    .unwrap();
    assert_eq!(h.one().raw.take().unwrap().unwrap(), 0);
    // A handle that is not a file ends with the system's error, not a hang.
    h.submit(
        Request::FileLen { file: 0xdead },
        IoBuf::default(),
        raw_then(3),
    )
    .unwrap();
    assert_eq!(
        h.one().raw.take().unwrap().unwrap_err().raw_os_error(),
        Some(6)
    );
    assert_eq!(h.pending(), 0);
}

#[test]
fn sync_data_and_sync_all_run_on_the_pool_and_account_pending() {
    let h = Harness::new();
    let file = h.sim.file(&content(64));

    h.submit(Request::SyncData { file }, IoBuf::default(), raw_then(1))
        .unwrap();
    assert_eq!(h.pending(), 1);
    assert!(h.one().raw.take().unwrap().is_ok());
    assert_eq!(h.pending(), 0);

    h.submit(Request::SyncAll { file }, IoBuf::default(), raw_then(2))
        .unwrap();
    assert_eq!(h.pending(), 1);
    assert!(h.one().raw.take().unwrap().is_ok());
    assert_eq!(h.pending(), 0);

    let expected_entry = format!("sync_file {file}");
    assert_eq!(
        h.sim
            .log()
            .iter()
            .filter(|entry| *entry == &expected_entry)
            .count(),
        2
    );

    // Invalid handles are not refused at submit; they end in completion with ERROR_INVALID_HANDLE (6).
    for (tag, request) in [
        (3, Request::SyncData { file: 0xdead }),
        (4, Request::SyncAll { file: 0xdead }),
    ] {
        h.submit(request, IoBuf::default(), raw_then(tag)).unwrap();
        assert_eq!(h.pending(), 1);
        assert_eq!(
            h.one().raw.take().unwrap().unwrap_err().raw_os_error(),
            Some(6)
        );
        assert_eq!(h.pending(), 0);
    }

    // A pool that refuses the job ends the operation in completion with an error.
    h.sim.fail_pool();
    h.submit(Request::SyncData { file }, IoBuf::default(), raw_then(5))
        .unwrap();
    assert!(h.one().raw.take().unwrap().is_err());
    assert_eq!(h.pending(), 0);
}

#[test]
fn truncate_shrinks_grows_zeroes_and_handles_errors_on_the_pool() {
    let h = Harness::new();
    let file = h.sim.file(b"0123456789abcdef");

    // Shrink.
    h.submit(
        Request::Truncate { file, len: 5 },
        IoBuf::default(),
        raw_then(1),
    )
    .unwrap();
    assert_eq!(h.pending(), 1);
    assert!(h.one().raw.take().unwrap().is_ok());
    assert_eq!(h.sim.file_data(file), b"01234");
    assert_eq!(h.pending(), 0);

    // Grow: zero-extended.
    h.submit(
        Request::Truncate { file, len: 10 },
        IoBuf::default(),
        raw_then(2),
    )
    .unwrap();
    assert_eq!(h.pending(), 1);
    assert!(h.one().raw.take().unwrap().is_ok());
    assert_eq!(h.sim.file_data(file), b"01234\0\0\0\0\0");
    assert_eq!(h.pending(), 0);

    // Truncate to zero.
    h.submit(
        Request::Truncate { file, len: 0 },
        IoBuf::default(),
        raw_then(3),
    )
    .unwrap();
    assert_eq!(h.pending(), 1);
    assert!(h.one().raw.take().unwrap().is_ok());
    assert!(h.sim.file_data(file).is_empty());
    assert_eq!(h.pending(), 0);

    // Invalid handle completes with ERROR_INVALID_HANDLE (6), never refused at submit.
    h.submit(
        Request::Truncate {
            file: 0xdead,
            len: 0,
        },
        IoBuf::default(),
        raw_then(4),
    )
    .unwrap();
    assert_eq!(h.pending(), 1);
    assert_eq!(
        h.one().raw.take().unwrap().unwrap_err().raw_os_error(),
        Some(6)
    );
    assert_eq!(h.pending(), 0);

    // `len > i64::MAX as u64` is refused at submit with `then` untouched and `pending() == 0`.
    let bad_len = i64::MAX as u64 + 1;
    let taken = Cell::new(false);
    let (then, dropped) = tracked_win_raw_then(5);
    let refused = h
        .engine
        .submit(
            Request::Truncate { file, len: bad_len },
            IoBuf::default().into(),
            then,
            None,
            &taken,
        )
        .unwrap_err();
    assert!(!taken.get());
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert!(refused.error.to_string().contains(&bad_len.to_string()));
    assert_eq!(h.pending(), 0);
    drop(refused);
    assert!(dropped.load(Ordering::Acquire));
}

#[test]
fn unlink_removes_file_reports_missing_and_refuses_nul_paths() {
    let h = Harness::new();
    let path = Path::new("work").join("stale.bin");
    h.sim.put_file(&path, b"old data");
    assert!(h.sim.path_exists(&path));

    h.submit(
        Request::Unlink { path: path.clone() },
        IoBuf::default(),
        raw_then(1),
    )
    .unwrap();
    assert_eq!(h.pending(), 1);
    assert!(h.one().raw.take().unwrap().is_ok());
    assert!(!h.sim.path_exists(&path));
    assert_eq!(h.pending(), 0);

    // Missing file completes with ERROR_FILE_NOT_FOUND (2), never refused at submit.
    h.submit(
        Request::Unlink { path: path.clone() },
        IoBuf::default(),
        raw_then(2),
    )
    .unwrap();
    assert_eq!(h.pending(), 1);
    assert_eq!(
        h.one().raw.take().unwrap().unwrap_err().raw_os_error(),
        Some(2)
    );
    assert_eq!(h.pending(), 0);

    // Path with an interior NUL is refused at submit with `then` untouched and `pending() == 0`.
    let taken = Cell::new(false);
    let (then, dropped) = tracked_win_raw_then(3);
    let refused = h
        .engine
        .submit(
            Request::Unlink {
                path: Path::new("bad\0path").to_path_buf(),
            },
            IoBuf::default().into(),
            then,
            None,
            &taken,
        )
        .unwrap_err();
    assert!(!taken.get());
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(h.pending(), 0);
    drop(refused);
    assert!(dropped.load(Ordering::Acquire));
}

#[cfg(windows)]
#[test]
fn completed_simulated_async_io_refuses_sync_truncate_and_unlink() {
    let sim = Arc::new(Sim::new());
    let file = sim.file(b"abc");
    let options = AsyncIoOptions::default();
    let engine = Engine::new(sim, &options, MAX_PIECE).unwrap();
    let io = crate::AsyncIo::from_engine_with(engine, options);
    io.complete();

    let raw = file as crate::RawFile;
    let unit = |tag: u64| {
        let dropped = Arc::new(AtomicBool::new(false));
        struct Guard(Arc<AtomicBool>);
        impl Drop for Guard {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
            }
        }
        let guard = Guard(dropped.clone());
        let then: crate::Continuation<io::Result<()>> = Box::new(move |_| {
            let _guard = &guard;
            FrameBox::new(
                FrameHeader::new(tag),
                Done {
                    done: None,
                    raw: None,
                    owned: None,
                },
            )
        });
        (then, dropped)
    };

    let (then, dropped) = unit(1);
    let refused = io.sync_data(raw, then).unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert!(refused.error.to_string().contains("complete"));
    drop(refused);

    let (then, dropped) = unit(2);
    let refused = io.sync_all(raw, then).unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert!(refused.error.to_string().contains("complete"));
    drop(refused);

    let (then, dropped) = unit(3);
    let refused = io.truncate(raw, 1, then).unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert!(refused.error.to_string().contains("complete"));
    drop(refused);

    let (then, dropped) = unit(4);
    let refused = io.unlink(Path::new("x"), then).unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert!(refused.error.to_string().contains("complete"));
    drop(refused);

    assert_eq!(io.pending(), 0);
}

#[test]
fn a_pool_that_refuses_the_job_ends_the_operation_with_an_error() {
    let h = Harness::new();
    h.sim.fail_pool();
    h.submit(
        Request::Rename {
            from: "x".into(),
            to: "y".into(),
        },
        IoBuf::default(),
        raw_then(1),
    )
    .unwrap();
    assert!(h.one().raw.take().unwrap().is_err());
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_frame_the_pull_stops_before_is_held_for_a_later_poll_in_order() {
    let h = Harness::new();
    let file = h.sim.file(&content(4096));
    for tag in 1..=3 {
        h.read(file, 0, 10, tag).unwrap();
    }
    // Stop before tag 2: tag 1 goes out, 2 and what was reaped after it wait.
    let first = h.pull_with(&mut |frame| frame.header().id_hash() == 2);
    assert_eq!(
        first
            .iter()
            .map(|d| d.header().id_hash())
            .collect::<Vec<_>>(),
        [1]
    );
    assert_eq!(h.pending(), 2);
    let rest = h.pull_with(&mut |_| false);
    assert_eq!(
        rest.iter()
            .map(|d| d.header().id_hash())
            .collect::<Vec<_>>(),
        [2, 3]
    );
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_packet_of_no_operation_is_ignored() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap();
    h.engine
        .sys
        .post(h.engine.port.handle, 0xdead_beef)
        .unwrap();
    let done = h.one();
    assert_eq!(ended(done).result.unwrap(), 10);
    assert!(h.pull_with(&mut |_| false).is_empty());
}

#[test]
fn a_piece_is_a_u32_within_the_largest_the_kernel_takes() {
    let h = Harness::new();
    assert_eq!(h.engine.piece(5usize << 30), MAX_PIECE as u32);
    assert_eq!(h.engine.piece(usize::MAX), MAX_PIECE as u32);
    assert_eq!(h.engine.piece(100), 100);
    let small = Harness::with(None, true, 4096);
    assert_eq!(small.engine.piece(1 << 20), 4096);
}

// ---- the ring

#[test]
fn with_a_kernel_ring_reads_and_writes_go_through_it_and_end_once() {
    let h = Harness::with(Some(full_probe()), true, 4096);
    assert_eq!(h.engine.ring_use(), (true, true));
    let data = content(2 * 4096 + 5);
    let file = h.sim.file(&data);
    h.read(file, 0, data.len(), 1).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), data.len());
    assert_eq!(done.buf.bytes, data);
    h.write(file, 0, b"ring", 2).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 4);
    assert_eq!(&h.sim.file_data(file)[..4], b"ring");
    assert_eq!(h.sim.rings_made(), 1, "a ring per submitting thread");
    assert!(
        !h.sim.log().iter().any(|l| l.starts_with("associate")),
        "a ring needs no port"
    );
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_read_at_the_end_through_the_ring_is_the_same_eof() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.read(file, 500, 10, 1).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
}

#[test]
fn the_ring_is_used_only_where_the_os_has_one_for_reads_and_writes() {
    let probe = |version, emulated, read, write| {
        Some(RingProbe {
            version,
            emulated,
            read,
            write,
        })
    };
    let uses = |probe, ioring| Harness::with(probe, ioring, MAX_PIECE).engine.ring_use().0;
    assert!(!uses(None, true), "no IoRing");
    assert!(!uses(probe(300, true, true, true), true), "emulated");
    assert!(!uses(probe(300, false, true, true), false), "forced off");
    assert!(uses(probe(300, false, true, true), true));
    assert!(
        !uses(probe(2, false, true, true), true),
        "no writes before v3"
    );
    assert!(!uses(probe(300, false, true, false), true), "no write op");
    assert!(!uses(probe(300, false, false, true), true), "no read op");
}

#[test]
fn backend_reports_ioring_when_kernel_ring_is_active_and_iocp_otherwise() {
    let probe = |version, emulated, read, write| {
        Some(RingProbe {
            version,
            emulated,
            read,
            write,
        })
    };
    let backend = |probe, ioring| Harness::with(probe, ioring, MAX_PIECE).engine.backend();
    assert_eq!(backend(None, true), IoBackend::Iocp, "no IoRing");
    assert_eq!(
        backend(probe(IORING_VERSION_3, true, true, true), true),
        IoBackend::Iocp,
        "emulated"
    );
    assert_eq!(
        backend(probe(IORING_VERSION_3, false, true, true), false),
        IoBackend::Iocp,
        "forced off"
    );
    assert_eq!(
        backend(probe(IORING_VERSION_3, false, true, true), true),
        IoBackend::IoRing,
        "kernel v3 ring with read and write"
    );
    assert_eq!(
        backend(probe(2, false, true, true), true),
        IoBackend::Iocp,
        "no writes before v3"
    );
    assert_eq!(
        backend(probe(IORING_VERSION_3, false, true, false), true),
        IoBackend::Iocp,
        "no write op"
    );
    assert_eq!(
        backend(probe(IORING_VERSION_3, false, false, true), true),
        IoBackend::Iocp,
        "no read op"
    );
}

#[test]
fn without_ring_writes_files_go_through_the_port_for_reads_and_writes_alike() {
    let probe = RingProbe {
        version: 2,
        ..full_probe()
    };
    let h = Harness::with(Some(probe), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap();
    h.write(file, 50, b"zz", 2).unwrap();
    let done = h.drain(2);
    assert!(done.iter().all(|d| d.done.as_ref().unwrap().result.is_ok()));
    assert_eq!(h.sim.rings_made(), 0);
    let log = h.sim.log();
    assert_eq!(
        log.iter().filter(|l| l.starts_with("associate")).count(),
        1,
        "joined once"
    );
}

#[test]
fn a_file_keeps_its_route() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    // A file that joined the port stays on it, ring or not.
    let joined = h.sim.file(&content(100));
    h.engine
        .sys
        .associate(h.engine.port.handle, joined)
        .unwrap();
    h.engine.mark_joined(joined);
    h.read(joined, 0, 10, 1).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.sim.rings_made(), 0, "no ring for a file on the port");
    // A file a ring serves is never joined to the port.
    let ringed = h.sim.file(&content(100));
    h.read(ringed, 0, 10, 2).unwrap();
    h.write(ringed, 0, b"x", 3).unwrap();
    h.drain(2);
    assert_eq!(h.sim.rings_made(), 1);
    assert!(
        !h.sim
            .log()
            .iter()
            .any(|l| l == &format!("associate {ringed:#x}")),
        "a ring-served file never joins the port"
    );
}

/// What the second operation answered, once it ran.
type Seen = Arc<Mutex<Option<io::Result<()>>>>;

/// Runs `first` (the first operation on `handle`) with `second` made inside the first's
/// `associate`, after the OS has decided it and before it returns: the moment another thread's
/// first operation on the same handle meets the first one's claim.
fn with_second_operation_inside_associate(
    h: &Harness,
    first: impl FnOnce() -> io::Result<()>,
    second: impl Fn() -> io::Result<()> + Send + Sync + 'static,
) -> (io::Result<()>, Seen) {
    let entered = Arc::new(AtomicBool::new(false));
    let seen = Arc::new(Mutex::new(None));
    {
        let seen = seen.clone();
        h.sim.on_associate(Arc::new(move || {
            if !entered.swap(true, Ordering::AcqRel) {
                *seen.lock().unwrap() = Some(second());
            }
        }));
    }
    (first(), seen)
}

#[test]
fn a_second_first_operation_during_a_join_is_held_until_it_ends_and_then_runs() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    let (engine, front) = (h.engine.clone(), h.front.clone());
    let (first, second) = with_second_operation_inside_associate(
        &h,
        || h.read(file, 0, 10, 1),
        move || {
            front.pending.fetch_add(1, Ordering::AcqRel);
            engine
                .submit(
                    Request::Read {
                        file,
                        offset: 10,
                        piece: DEFAULT_PIECE,
                    },
                    IoBuf {
                        bytes: vec![0; 10],
                        filled: 0,
                    }
                    .into(),
                    io_then(2),
                    None,
                    &Cell::new(false),
                )
                .map(|_| ())
                .map_err(|refused| refused.error)
        },
    );
    first.unwrap();
    second.lock().unwrap().take().unwrap().unwrap();
    let done = h.drain(2);
    assert_eq!(
        done.iter()
            .map(|d| d.header().id_hash())
            .collect::<Vec<_>>(),
        tag_ids([1, 2])
    );
    for done in done {
        assert_eq!(ended(done).result.unwrap(), 10);
    }
    let joins = h
        .sim
        .log()
        .iter()
        .filter(|l| l.starts_with("associate"))
        .count();
    assert_eq!(joins, 1, "the handle joined the port once");
    assert!(h.pull_with(&mut |_| false).is_empty(), "each only once");
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_handle_on_another_port_is_refused_to_both_threads_and_leaves_no_claim() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.sim.joined_elsewhere(file);
    let (engine, front) = (h.engine.clone(), h.front.clone());
    let (first, second) = with_second_operation_inside_associate(
        &h,
        || h.read(file, 0, 10, 1),
        move || {
            front.pending.fetch_add(1, Ordering::AcqRel);
            engine
                .submit(
                    Request::Read {
                        file,
                        offset: 10,
                        piece: DEFAULT_PIECE,
                    },
                    IoBuf {
                        bytes: vec![0; 10],
                        filled: 0,
                    }
                    .into(),
                    io_then(2),
                    None,
                    &Cell::new(false),
                )
                .map(|_| ())
                .map_err(|refused| refused.error)
        },
    );
    // Both operations are taken. The second could not tell, while the first call was in flight.
    first.unwrap();
    second.lock().unwrap().take().unwrap().unwrap();
    for done in h.drain(2) {
        let error = ended(done).result.unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }
    assert_eq!(h.engine.routes.get(file), None, "no claim is left");
    assert!(
        !h.sim.log().iter().any(|l| l.starts_with("associate")),
        "nothing joined the port"
    );
    assert!(h.pull_with(&mut |_| false).is_empty(), "each only once");
    assert_eq!(h.pending(), 0);
    // The next operation is taken too, and ends with the same refusal.
    h.read(file, 0, 10, 3).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
}

#[test]
fn a_thread_without_a_ring_never_joins_a_file_a_ring_serves() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    // This thread claims the file for its ring.
    h.read(file, 0, 10, 1).unwrap();
    // Another thread can make no ring: it is refused, and does not join the file to the port.
    h.sim.fail_ring_create(true);
    std::thread::scope(|scope| {
        scope
            .spawn(|| h.read(file, 10, 10, 2))
            .join()
            .unwrap()
            .unwrap();
    });
    h.sim.fail_ring_create(false);
    assert!(!h.sim.log().iter().any(|l| l.starts_with("associate")));
    // Sorted by tag: the ring's read ends well, the other thread's ends with the refusal.
    let mut done = h.drain(2).into_iter();
    assert_eq!(ended(done.next().unwrap()).result.unwrap(), 10);
    let error = ended(done.next().unwrap()).result.unwrap_err();
    assert!(error.to_string().contains("IoRing"), "{error}");
}

#[test]
fn a_file_one_thread_joins_while_another_makes_its_ring_goes_to_the_port_for_both() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    // While this thread makes its ring (before it claims the file's route), another thread,
    // which can make none, takes the file to the port.
    let (engine, front, sim) = (h.engine.clone(), h.front.clone(), h.sim.clone());
    let entered = Arc::new(AtomicBool::new(false));
    h.sim.on_ring_create(Arc::new(move || {
        if entered.swap(true, Ordering::AcqRel) {
            return;
        }
        sim.fail_ring_create(true);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                front.pending.fetch_add(1, Ordering::AcqRel);
                engine
                    .submit(
                        Request::Read {
                            file,
                            offset: 10,
                            piece: DEFAULT_PIECE,
                        },
                        IoBuf {
                            bytes: vec![0; 10],
                            filled: 0,
                        }
                        .into(),
                        io_then(2),
                        None,
                        &Cell::new(false),
                    )
                    .unwrap();
            });
        });
        sim.fail_ring_create(false);
    }));
    h.read(file, 0, 10, 1).unwrap();
    for done in h.drain(2) {
        assert_eq!(ended(done).result.unwrap(), 10);
    }
    assert_eq!(
        h.sim
            .log()
            .iter()
            .filter(|l| l.starts_with("associate"))
            .count(),
        1
    );
    assert!(
        h.sim.submit_sizes().is_empty(),
        "no ring serves a file that joined the port"
    );
}

#[test]
fn a_full_submission_queue_waits_in_the_backlog_and_every_read_still_ends_once() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    h.sim.set_sq_limit(2);
    // The kernel refuses the first submits: built entries pile up, and the queue fills.
    h.sim.fail_submits(3);
    let data = content(4096);
    let file = h.sim.file(&data);
    for tag in 0..6 {
        h.read(file, tag * 100, 100, tag + 1).unwrap();
    }
    assert_eq!(h.pending(), 6);
    let done = h.drain(6);
    for (i, done) in done.into_iter().enumerate() {
        let done = ended(done);
        assert_eq!(done.result.unwrap(), 100);
        assert_eq!(done.buf.bytes, data[i * 100..(i + 1) * 100]);
    }
    assert_eq!(h.pending(), 0);
}

#[test]
fn completions_of_the_ring_and_the_port_each_come_out_once() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    let sock = h.sim.sock();
    h.sim.hold(true);
    h.read(file, 0, 10, 1).unwrap();
    h.submit(
        Request::Send {
            sock,
            piece: DEFAULT_PIECE,
        },
        IoBuf {
            bytes: vec![1; 8],
            filled: 8,
        },
        io_then(2),
    )
    .unwrap();
    h.read(file, 10, 10, 3).unwrap();
    assert!(
        h.pull_with(&mut |_| false).is_empty(),
        "nothing completed yet"
    );
    assert_eq!(h.pending(), 3);
    h.sim.release();
    let done = h.drain(3);
    assert_eq!(
        done.iter()
            .map(|d| d.header().id_hash())
            .collect::<Vec<_>>(),
        [1, 2, 3]
    );
    assert!(h.pull_with(&mut |_| false).is_empty());
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_ring_completion_with_an_error_ends_that_operation_with_it() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.sim
        .fail_next_completion(Op::Read, io::Error::from_raw_os_error(1450));
    h.read(file, 0, 10, 1).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.raw_os_error(), Some(1450));
}

// ---- the portable pieces

#[test]
fn socket_addresses_have_the_windows_layout() {
    let v4 = SockAddr::new("10.1.2.3:4660".parse().unwrap());
    assert_eq!(v4.len(), 16);
    assert_eq!(v4.family(), 2);
    // SAFETY: the address is 128 bytes.
    let bytes = unsafe { std::slice::from_raw_parts(v4.as_ptr(), 8) };
    assert_eq!(
        &bytes[2..8],
        &[0x12, 0x34, 10, 1, 2, 3],
        "port in network order, then the address"
    );

    let v6 = SockAddr::new("[::1]:80".parse().unwrap());
    assert_eq!(v6.len(), 28);
    assert_eq!(v6.family(), 23);
    let any = SockAddr::unspecified("[::1]:80".parse().unwrap());
    assert_eq!((any.len(), any.family()), (28, 23));
    let any = SockAddr::unspecified("1.2.3.4:80".parse().unwrap());
    assert_eq!((any.len(), any.family()), (16, 2));
}

#[test]
fn an_ioring_hresult_keeps_a_win32_code_and_otherwise_says_what_it_was() {
    // HRESULT_FROM_WIN32(ERROR_HANDLE_EOF)
    assert_eq!(
        hresult_error(0x8007_0026u32 as i32).raw_os_error(),
        Some(38)
    );
    assert_eq!(hresult_error(0x8007_0005u32 as i32).raw_os_error(), Some(5));
    let other = hresult_error(0x8000_4005u32 as i32);
    assert_eq!(other.raw_os_error(), None);
    assert!(other.to_string().contains("0x80004005"));
}

// ---- identity, late packets and the review's cases

/// The address of the `OVERLAPPED` of slot 0.
fn first_overlapped(h: &Harness) -> usize {
    h.engine.slab.cell(0).unwrap().rec() as usize
}

#[test]
fn a_call_that_fails_with_a_warning_status_and_queues_a_packet_ends_exactly_once() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    // The call reports failure (ERROR_MORE_DATA) and a packet follows anyway: the case the real
    // layer reads as "a packet follows"; here the sim misbehaves to check that, even then, the
    // operation ends once and the late packet is ignored.
    h.sim.fail_with_packet(Op::Read, 234);
    h.read(file, 0, 10, 1).unwrap();
    assert_eq!(h.sim.packets_waiting(), 1);
    let done = h.drain(1);
    assert_eq!(ended_clone_error(&done[0]), Some(234));
    for _ in 0..5 {
        assert!(h.pull_with(&mut |_| false).is_empty(), "nothing ends twice");
    }
    assert_eq!(h.pending(), 0);
    assert_eq!(
        h.engine.strays.load(Ordering::Relaxed),
        1,
        "the late packet was ignored"
    );
    // The slot is usable again.
    h.read(file, 0, 10, 2).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
}

fn ended_clone_error(done: &Done) -> Option<i32> {
    done.done
        .as_ref()
        .unwrap()
        .result
        .as_ref()
        .err()
        .and_then(io::Error::raw_os_error)
}

#[test]
fn a_late_packet_never_ends_the_operation_that_reused_its_slot() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.sim.fail_with_packet(Op::Read, 234);
    h.read(file, 0, 10, 1).unwrap();
    // End the first operation, but leave its packet undelivered (the poll has no room for it).
    let first = h.pull_n(1);
    assert_eq!(ended_clone_error(&first[0]), Some(234));
    assert_eq!(
        h.sim.packets_waiting() + h.engine.inbox_len(),
        1,
        "the late packet waits"
    );
    // The second operation takes the same slot; its call is pending (its completion is held).
    h.sim.hold(true);
    h.read(file, 20, 10, 2).unwrap();
    assert!(
        h.pull_with(&mut |_| false).is_empty(),
        "the late packet met a pending call"
    );
    assert_eq!(h.engine.strays.load(Ordering::Relaxed), 1);
    h.sim.release();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 10);
    assert_eq!(done.buf.bytes, content(100)[20..30]);
    assert!(h.pull_with(&mut |_| false).is_empty());
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_packet_that_arrives_while_its_call_is_returning_waits_for_the_next_poll() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    let seen: Arc<Mutex<Vec<usize>>> = Arc::default();
    let (engine, front, log) = (h.engine.clone(), h.front.clone(), seen.clone());
    // A poll on another thread, in the middle of the read call.
    h.sim.on_read(Arc::new(move || {
        let mut got = 0;
        front.reap(&*engine, &mut |_| got += 1, &mut |_| false, u64::MAX);
        log.lock().unwrap().push(got);
    }));
    h.read(file, 0, 10, 1).unwrap();
    assert_eq!(
        *seen.lock().unwrap(),
        [0],
        "the operation was not ended under its call"
    );
    h.sim.on_read(Arc::new(|| {}));
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_pool_job_that_panics_or_is_dropped_still_ends_its_operation() {
    let h = Harness::new();
    h.sim.panic_next_open();
    h.submit(
        Request::Open {
            path: "x".into(),
            spec: OpenSpec::default(),
        },
        IoBuf::default(),
        raw_then(1),
    )
    .unwrap();
    let error = h.one().raw.take().unwrap().unwrap_err();
    assert!(error.to_string().contains("did not finish"), "{error}");
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_new_socket_of_a_closed_ones_value_that_sits_on_another_port_is_refused() {
    let h = Harness::new();
    let sock = h.sim.sock();
    assert!(matches!(h.engine.join_port(sock, true), Join::Ready));
    h.engine.forget(sock);
    h.sim.reuse(sock, true);
    let Join::Refused(error) = h.engine.join_port(sock, true) else {
        panic!("a refusal");
    };
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
}

#[test]
fn a_new_file_of_a_closed_ones_value_is_offered_a_ring() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    // The old file joined the port, and closed.
    assert!(matches!(h.engine.join_port(file, false), Join::Ready));
    h.engine.forget(file);
    h.sim.reuse(file, false);
    h.read(file, 0, 10, 1).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.sim.rings_made(), 1, "a new file is not kept off a ring");
}

#[test]
fn a_socket_the_engine_makes_of_a_closed_ones_value_is_not_taken_for_it() {
    let h = Harness::new();
    let old = h.sim.sock();
    assert!(matches!(h.engine.join_port(old, true), Join::Ready));
    // It closes, and the system gives its value to the engine's new socket, which sits on another port.
    h.sim.reuse(old, true);
    h.sim.mint_next(old);
    let to = std::net::SocketAddr::from(([127, 0, 0, 1], 80));
    let new = h.engine.new_socket(to).unwrap();
    assert_eq!(new, old);
    let Join::Refused(error) = h.engine.join_port(new, true) else {
        panic!("a refusal");
    };
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
}

#[test]
fn an_accepted_socket_of_a_closed_ones_value_is_not_taken_for_it() {
    let h = Harness::new();
    let old = h.sim.sock();
    assert!(matches!(h.engine.join_port(old, true), Join::Ready));
    let listener = h.sim.sock();
    h.sim.reuse(old, true);
    h.sim.mint_next(old);
    h.submit(Request::Accept { listener }, IoBuf::default(), raw_then(1))
        .unwrap();
    let accepted = h.one().raw.take().unwrap().unwrap();
    assert_eq!(accepted, old);
    let Join::Refused(error) = h.engine.join_port(accepted, true) else {
        panic!("a refusal");
    };
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
}

#[test]
fn a_file_the_engine_opens_of_a_closed_ones_value_is_offered_a_ring() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let old = h.sim.file(&content(100));
    // The old file joined the port, and closed; the system gives its value to the engine's open.
    assert!(matches!(h.engine.join_port(old, true), Join::Ready));
    h.sim.reuse(old, false);
    h.sim.mint_next(old);
    let path = Path::new("scratch").join("reused");
    h.sim.put_file(&path, &content(100));
    h.submit(
        Request::Open {
            path,
            spec: OpenSpec::default(),
        },
        IoBuf::default(),
        raw_then(1),
    )
    .unwrap();
    let file = h.one().raw.take().unwrap().unwrap();
    assert_eq!(file, old);
    h.read(file, 0, 10, 2).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.sim.rings_made(), 1, "a new file is not kept off a ring");
}

#[test]
fn a_handle_that_belongs_to_another_port_is_taken_and_ends_with_the_refusal() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.sim.joined_elsewhere(file);
    h.read(file, 0, 10, 1).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert!(error.to_string().contains("another completion port"));
    assert_eq!(h.pending(), 0);
}

#[test]
fn handles_that_would_block_or_skip_the_port_are_refused() {
    let h = Harness::new();
    let skipping = h.sim.skipping_file(&content(10));
    assert_eq!(
        h.read(skipping, 0, 10, 1).unwrap_err().kind(),
        io::ErrorKind::InvalidInput
    );
    let sock = h.sim.synchronous_sock();
    let buf = IoBuf {
        bytes: vec![0; 4],
        filled: 0,
    };
    let error = h
        .submit(Request::Recv { sock }, buf, io_then(2))
        .unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_ring_completion_or_a_packet_ends_only_a_record_on_its_own_route() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.sim.hold(true);
    h.read(file, 0, 10, 1).unwrap();
    // A packet naming the ring-routed record's OVERLAPPED does not end it.
    h.engine
        .sys
        .post(h.engine.port.handle, first_overlapped(&h))
        .unwrap();
    assert!(h.pull_with(&mut |_| false).is_empty());
    assert_eq!(h.engine.strays.load(Ordering::Relaxed), 1);
    // A ring completion with the wrong generation, or on a record not routed through the ring,
    // ends nothing either.
    let ring = h.engine.rings[0].get().unwrap().clone();
    assert!(
        h.engine.take_token(0, 1 + 7, Some(&ring)).is_none(),
        "wrong generation"
    );
    assert!(
        h.engine.take_token(0, 1, None).is_none(),
        "a pool result for a ring record"
    );
    h.sim.release();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.pending(), 0);

    // And a port record is not ended by a ring completion naming it.
    let sock = h.sim.sock();
    h.sim.hold(true);
    h.submit(
        Request::Send {
            sock,
            piece: DEFAULT_PIECE,
        },
        IoBuf {
            bytes: vec![1; 4],
            filled: 4,
        },
        io_then(2),
    )
    .unwrap();
    assert!(
        h.engine.take_token(0, 2, Some(&ring)).is_none(),
        "a port record"
    );
    h.sim.release();
    assert_eq!(ended(h.one()).result.unwrap(), 4);
}

#[test]
fn a_write_goes_in_pieces_of_at_most_the_default_write_piece() {
    let h = Harness::new();
    let file = h.sim.file(&[]);
    let data = content(600 * 1024);
    h.write(file, 0, &data, 1).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), data.len());
    let writes: Vec<_> = h
        .sim
        .log()
        .into_iter()
        .filter(|l| l.starts_with("write"))
        .collect();
    assert_eq!(writes.len(), 3, "{writes:?}");
    assert_eq!(h.sim.file_data(file), data);
}

#[test]
fn a_flush_builds_a_bounded_number_of_entries_and_a_submission_never_waits_for_one() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let data = content(4096);
    let file = h.sim.file(&data);
    h.read(file, 0, 10, 99).unwrap(); // makes this thread's ring
    h.drain(1);
    let ring = h.engine.rings[0].get().unwrap().clone();
    let busy = ring.inner.try_claim().expect("free");
    // Another thread is submitting: this one only queues its entries (it must not wait).
    for tag in 0..40u64 {
        h.read(file, tag * 10, 10, tag).unwrap();
    }
    drop(busy);
    let done = h.drain(40);
    for (i, done) in done.into_iter().enumerate() {
        let done = ended(done);
        assert_eq!(done.buf.bytes, data[i * 10..(i + 1) * 10]);
    }
    let sizes = h.sim.submit_sizes();
    assert!(sizes.iter().all(|n| *n <= 16), "{sizes:?}");
    assert_eq!(sizes.iter().sum::<usize>(), 41);
}

#[test]
fn a_ring_that_cannot_be_read_ends_its_operations_with_the_error() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.sim.hold(true);
    h.read(file, 0, 10, 1).unwrap();
    h.read(file, 10, 10, 2).unwrap();
    h.sim.fail_pops(5);
    let done = h.drain(2);
    for done in done {
        let error = ended(done).result.unwrap_err();
        assert!(error.to_string().contains("IoRing failed"), "{error}");
    }
    assert_eq!(h.pending(), 0);
    // The thread gets a new ring for what follows.
    h.sim.fail_pops(0);
    h.sim.hold(false);
    h.sim.release();
    h.read(file, 0, 10, 3).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.sim.rings_made(), 2);
}

#[test]
fn a_truncated_datagram_ends_once_with_its_winsock_error() {
    let h = Harness::new();
    let sock = h.sim.sock();
    h.sim.mark_warning(10040);
    h.sim
        .fail_next_completion(Op::Recv, io::Error::from_raw_os_error(10040));
    let buf = IoBuf {
        bytes: vec![0; 4],
        filled: 0,
    };
    h.submit(Request::Recv { sock }, buf, io_then(1)).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.raw_os_error(), Some(10040));
    assert!(h.pull_with(&mut |_| false).is_empty());
}

#[test]
fn socket_statuses_map_to_their_winsock_errors_and_other_statuses_are_left_alone() {
    assert_eq!(socket_status_error(0xC000_0236_u32 as i32), Some(10061));
    assert_eq!(socket_status_error(0xC000_020D_u32 as i32), Some(10054));
    assert_eq!(socket_status_error(0x8000_0005_u32 as i32), Some(10040));
    assert_eq!(
        socket_status_error(0xC000_0120_u32 as i32),
        None,
        "cancelled is the Win32 995"
    );
}

#[test]
fn long_paths_become_verbatim_paths_and_others_are_left_alone() {
    assert_eq!(verbatim_path(r"C:\a\b").as_deref(), Some(r"\\?\C:\a\b"));
    assert_eq!(
        verbatim_path(r"\\server\share\f").as_deref(),
        Some(r"\\?\UNC\server\share\f")
    );
    assert_eq!(verbatim_path(r"\\?\C:\a"), None);
    assert_eq!(verbatim_path(r"relative\path"), None);
}

// ---- the second review's cases

#[test]
fn a_ring_that_breaks_while_an_issuer_is_mid_call_cannot_touch_its_record() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap(); // makes this thread's ring
    h.drain(1);
    let ring = h.engine.ring().unwrap();
    // An issuer that has begun (its slot is `Issuing`) and has not yet pushed its entry.
    let bytes = vec![0u8; 10];
    let buf = IoBuf { bytes, filled: 0 };
    let op = Engine::op(
        super::Kind::Read {
            file,
            offset: 0,
            piece: DEFAULT_PIECE,
        },
        super::Route::Ring(ring.clone()),
        buf.into(),
        io_then(2),
    );
    let held = h.engine.begin(op, super::State::Issuing).unwrap();
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    // The ring breaks now: the issuer's operation and its buffer are none of its business.
    h.engine.break_ring(&ring, &io::Error::from_raw_os_error(5));
    // SAFETY: the slot is `Issuing`: this test thread has the record.
    let len = unsafe { (*held.rec.as_ptr()).op.as_ref().unwrap().buf.len() };
    assert_eq!(len, 10, "the buffer was left alone");
    assert!(
        h.pull_with(&mut |_| false).is_empty(),
        "and the operation was not ended"
    );
    // The issuer goes on and hands its entry to the broken ring: the operation ends with an
    // error instead of hanging.
    h.engine.launch(held);
    let error = ended(h.one()).result.unwrap_err();
    assert!(error.to_string().contains("IoRing failed"), "{error}");
    assert_eq!(h.pending(), 0);
}

#[test]
fn an_inbox_of_packets_for_returning_calls_does_not_stall_the_other_completions() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    // B is pending until released.
    h.sim.hold(true);
    h.read(file, 50, 10, 2).unwrap();
    h.sim.hold(false);
    let seen: Arc<Mutex<Vec<usize>>> = Arc::default();
    let (engine, front, sim, log) = (
        h.engine.clone(),
        h.front.clone(),
        h.sim.clone(),
        seen.clone(),
    );
    // While A's call returns: a poll sees A's packet (and sets it aside), B completes, and a
    // second poll must still end B.
    h.sim.on_read(Arc::new(move || {
        let count = |front: &TestFront| {
            let mut got = 0;
            front.reap(&*engine, &mut |_| got += 1, &mut |_| false, u64::MAX);
            got
        };
        let first = count(&front);
        sim.release();
        let second = count(&front);
        log.lock().unwrap().extend([first, second]);
    }));
    h.read(file, 0, 10, 1).unwrap();
    assert_eq!(
        *seen.lock().unwrap(),
        [0, 1],
        "B ended while A's packet waited"
    );
    h.sim.on_read(Arc::new(|| {}));
    let last = h.one();
    assert_eq!(last.header().id_hash(), 1);
    assert_eq!(ended(last).result.unwrap(), 10);
}

#[test]
fn a_packet_whose_count_disagrees_with_the_call_is_ignored() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap();
    h.one();
    let slot0 = first_overlapped(&h);
    // A packet naming the slot with a count that is not the next call's.
    h.engine.sys.post(h.engine.port.handle, slot0).unwrap();
    h.read(file, 10, 10, 2).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 10);
    assert_eq!(done.buf.bytes, content(100)[10..20]);
    assert_eq!(h.engine.strays.load(Ordering::Relaxed), 1);
}

#[test]
fn a_receive_that_fails_with_a_warning_keeps_the_bytes_that_arrived() {
    let h = Harness::new();
    let sock = h.sim.sock();
    h.sim.mark_warning(10040);
    h.sim.feed(sock, &[9; 100]);
    h.sim
        .fail_next_completion(Op::Recv, io::Error::from_raw_os_error(10040));
    let buf = IoBuf {
        bytes: vec![0; 10],
        filled: 0,
    };
    h.submit(Request::Recv { sock }, buf, io_then(1)).unwrap();
    let done = ended(h.one());
    assert_eq!(done.result.unwrap_err().raw_os_error(), Some(10040));
    assert_eq!(done.buf.filled, 10, "the datagram's first bytes arrived");
    assert_eq!(done.buf.bytes, [9; 10]);
}

#[test]
fn an_operation_ended_by_the_issuers_recheck_of_a_broken_ring_leaks_its_buffer() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap(); // makes this thread's ring
    h.drain(1);
    let ring = h.engine.ring().unwrap();
    let op = Engine::op(
        super::Kind::Read {
            file,
            offset: 0,
            piece: DEFAULT_PIECE,
        },
        super::Route::Ring(ring.clone()),
        IoBuf {
            bytes: vec![0u8; 10],
            filled: 0,
        }
        .into(),
        io_then(2),
    );
    let held = h.engine.begin(op, super::State::Issuing).unwrap();
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    // The issuer's half of `launch`: its slot goes in flight and its entry is pushed ...
    h.engine.set_state(held, super::State::InFlight);
    let entry = super::Entry {
        write: false,
        file,
        // SAFETY: the slot is `InFlight` with nothing else touching the record in this test.
        buf: unsafe {
            (*held.rec.as_ptr())
                .op
                .as_mut()
                .unwrap()
                .buf
                .bytes_mut()
                .as_mut_ptr() as usize
        },
        len: 10,
        offset: 0,
        user_data: super::token(held.slot, held.generation),
    };
    assert!(ring.incoming.offer(entry).is_ok());
    // ... and a concurrent flush (which saw the ring healthy) builds it: the kernel has it.
    h.engine.flush_ring(&ring);
    assert_eq!(
        h.sim.submit_sizes().last(),
        Some(&1),
        "the entry reached the kernel"
    );
    // Then the ring breaks, and the issuer's recheck reaches the slot before `break_ring`'s scan.
    ring.broken.store(true, Ordering::Release);
    h.engine.end_if_broken(&ring, entry.user_data);
    let done = ended(h.one());
    assert!(done.result.is_err());
    assert!(
        done.buf.bytes.is_empty(),
        "the buffer the kernel may still write was not handed back"
    );
    assert_eq!(h.pending(), 0);
}

// ---- reads into caller-owned memory

fn owned(done: TypedFrame<Done>) -> IoDoneOwned<Vec<u8>> {
    done.into_inner().1.owned.expect("a read into owned memory")
}

#[test]
fn an_owned_read_is_cut_into_pieces_that_land_at_their_offsets() {
    for ioring in [false, true] {
        let h = Harness::with(Some(full_probe()), ioring, 4096);
        let data = content(3 * 4096 + 123);
        let file = h.sim.file(&data);
        h.read_owned(file, 0, vec![0; data.len()], 1).unwrap();
        let done = owned(h.one());
        assert_eq!(done.result.unwrap(), data.len());
        assert_eq!(done.buf.unwrap(), data);
        let reads = h.sim.log().iter().filter(|l| l.starts_with("read")).count();
        assert!(reads >= 4, "pieces of at most 4096 bytes: {reads}");
        assert_eq!(h.pending(), 0);
    }
}

#[test]
fn an_owned_read_that_ends_inside_the_file_reports_its_count_and_one_past_it_fails_with_the_memory_back()
 {
    let h = Harness::new();
    let data = content(100);
    let file = h.sim.file(&data);
    h.read_owned(file, 40, vec![0; 4096], 1).unwrap();
    let done = owned(h.one());
    assert_eq!(done.result.unwrap(), 60);
    assert_eq!(done.filled, 60);
    let buf = done.buf.unwrap();
    assert_eq!(buf.len(), 4096, "the whole memory comes back");
    assert_eq!(&buf[..60], &data[40..]);
    h.read_owned(file, 8192, vec![7; 64], 2).unwrap();
    let done = owned(h.one());
    assert_eq!(
        done.result.unwrap_err().kind(),
        io::ErrorKind::UnexpectedEof
    );
    assert_eq!(
        done.buf.unwrap(),
        [7; 64],
        "and so does the memory of a failed read"
    );
}

#[test]
fn an_owned_read_whose_ring_broke_leaks_its_memory_and_its_continuation_says_so() {
    use std::sync::atomic::AtomicBool;

    /// Tells when it is dropped.
    struct Watched(Vec<u8>, Arc<AtomicBool>);
    impl Drop for Watched {
        fn drop(&mut self) {
            self.1.store(true, Ordering::Release);
        }
    }

    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap(); // makes this thread's ring
    h.drain(1);
    let ring = h.engine.ring().unwrap();
    let dropped = Arc::new(AtomicBool::new(false));
    let ran: Arc<Mutex<Option<(bool, bool)>>> = Arc::default();
    let mut memory = Watched(vec![0u8; 10], dropped.clone());
    let region = Region::of(&mut memory.0);
    let ran_with = ran.clone();
    let then = Then::owned(
        memory,
        Box::new(move |done| {
            *ran_with.lock().unwrap() = Some((done.result.is_err(), done.buf.is_none()));
            FrameBox::new(
                FrameHeader::new(2),
                Done {
                    done: None,
                    raw: None,
                    owned: None,
                },
            )
        }),
    );
    let op = Engine::op(
        super::Kind::Read {
            file,
            offset: 0,
            piece: DEFAULT_PIECE,
        },
        super::Route::Ring(ring.clone()),
        Buf::Region(region),
        then,
    );
    let held = h.engine.begin(op, super::State::Issuing).unwrap();
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine.set_state(held, super::State::InFlight);
    let entry = super::Entry {
        write: false,
        file,
        // SAFETY: the slot is `InFlight` with nothing else touching the record in this test.
        buf: unsafe {
            (*held.rec.as_ptr())
                .op
                .as_mut()
                .unwrap()
                .buf
                .bytes_mut()
                .as_mut_ptr() as usize
        },
        len: 10,
        offset: 0,
        user_data: super::token(held.slot, held.generation),
    };
    assert!(ring.incoming.offer(entry).is_ok());
    h.engine.flush_ring(&ring);
    ring.broken.store(true, Ordering::Release);
    h.engine.end_if_broken(&ring, entry.user_data);
    h.drain(1);
    assert_eq!(
        *ran.lock().unwrap(),
        Some((true, true)),
        "the continuation ran with the ring's failure and no memory"
    );
    assert!(
        !dropped.load(Ordering::Acquire),
        "the memory the kernel may still write was not dropped"
    );
    assert_eq!(h.pending(), 0);
}

// ---- writes from caller-owned memory

#[test]
fn an_owned_write_is_cut_into_pieces_and_lands_at_its_offset() {
    for ioring in [false, true] {
        let options = AsyncIoOptions {
            windows_ioring: ioring,
            write_piece: 4096,
            ..AsyncIoOptions::default()
        };
        let h = Harness::with_options(Some(full_probe()), options, MAX_PIECE);
        let file = h.sim.file(&[0x55; 16]);
        let data = content(3 * 4096 + 123);
        h.write_owned(file, 16, data.clone(), 1).unwrap();
        let done = owned(h.one());
        assert_eq!(done.result.unwrap(), data.len());
        assert_eq!(done.filled, data.len());
        assert_eq!(done.buf.unwrap(), data);
        let writes = h
            .sim
            .log()
            .iter()
            .filter(|l| l.starts_with("write"))
            .count();
        assert_eq!(writes, 4, "ioring = {ioring}");
        let mut expected = vec![0x55; 16];
        expected.extend_from_slice(&data);
        assert_eq!(h.sim.file_data(file), expected);
        assert_eq!(h.pending(), 0);
    }
}

#[test]
fn an_owned_write_short_transfer_resubmits_until_complete() {
    for ioring in [false, true] {
        let h = Harness::with(Some(full_probe()), ioring, MAX_PIECE);
        h.sim.cap_transfers(1000);
        let file = h.sim.file(&[0x77; 10]);
        let data = content(2500);
        h.write_owned(file, 10, data.clone(), 1).unwrap();
        let done = owned(h.one());
        assert_eq!(done.result.unwrap(), data.len());
        assert_eq!(done.filled, data.len());
        assert_eq!(done.buf.unwrap(), data);
        let writes = h
            .sim
            .log()
            .iter()
            .filter(|l| l.starts_with("write"))
            .count();
        assert_eq!(writes, 3, "ioring = {ioring}");
        let mut expected = vec![0x77; 10];
        expected.extend_from_slice(&data);
        assert_eq!(h.sim.file_data(file), expected);
        assert_eq!(h.pending(), 0);
    }
}

#[test]
fn an_owned_write_zero_returns_memory_and_bytes_written_before_failure() {
    for ioring in [false, true] {
        let h = Harness::with(Some(full_probe()), ioring, MAX_PIECE);
        h.sim.script_write_cap(100);
        h.sim.script_write_cap(0);
        let file = h.sim.file(&[0x33; 16]);
        let data = content(250);
        h.write_owned(file, 16, data.clone(), 1).unwrap();
        let done = owned(h.one());
        assert_eq!(
            done.result.unwrap_err().kind(),
            io::ErrorKind::WriteZero,
            "ioring = {ioring}"
        );
        assert_eq!(
            done.filled, 100,
            "filled reports bytes written before WriteZero (ioring = {ioring})"
        );
        assert_eq!(done.buf.unwrap(), data);
        let mut expected = vec![0x33; 16];
        expected.extend_from_slice(&data[..100]);
        assert_eq!(h.sim.file_data(file), expected);
        assert_eq!(h.pending(), 0);
    }
}

#[test]
fn an_owned_write_failure_and_handle_refusals_preserve_memory() {
    for ioring in [false, true] {
        let h = Harness::with(Some(full_probe()), ioring, MAX_PIECE);
        let file = h.sim.file(&content(64));
        h.sim
            .fail_next_completion(Op::Write, io::Error::from_raw_os_error(112));
        let data = content(64);
        h.write_owned(file, 0, data.clone(), 1).unwrap();
        let done = owned(h.one());
        assert_eq!(done.result.unwrap_err().raw_os_error(), Some(112));
        assert_eq!(done.filled, 0);
        assert_eq!(done.buf.unwrap(), data);
        assert_eq!(h.pending(), 0);
    }

    // A handle on another port is accepted at submit and fails in completion with memory intact.
    let h = Harness::new();
    let other_port_file = h.sim.file(&content(64));
    h.sim.joined_elsewhere(other_port_file);
    let data = content(32);
    h.write_owned(other_port_file, 0, data.clone(), 2).unwrap();
    let done = owned(h.one());
    assert_eq!(done.result.unwrap_err().kind(), io::ErrorKind::InvalidInput);
    assert_eq!(done.filled, 0);
    assert_eq!(done.buf.unwrap(), data);
    assert_eq!(h.pending(), 0);

    // A synchronous handle is refused at submit with both `buf` and `then` returned uncalled.
    let sync_file = h.sim.synchronous_file(&content(32));
    let called = Arc::new(AtomicBool::new(false));
    let called_in = called.clone();
    let mut memory = vec![0xAB; 16];
    let region = Region::of(&mut memory);
    let then = Then::owned(
        memory,
        Box::new(move |_| {
            called_in.store(true, Ordering::Release);
            FrameBox::new(
                FrameHeader::new(3),
                Done {
                    done: None,
                    raw: None,
                    owned: None,
                },
            )
        }),
    );
    let refused = h
        .engine
        .submit(
            Request::Write {
                file: sync_file,
                offset: 0,
            },
            Buf::Region(region),
            then,
            None,
            &Cell::new(false),
        )
        .unwrap_err();
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert!(!called.load(Ordering::Acquire));
    assert_eq!(h.pending(), 0);
}

#[test]
fn an_owned_write_whose_ring_broke_leaks_its_memory_and_its_continuation_says_so() {
    use std::sync::atomic::AtomicUsize;

    struct Watched(Vec<u8>, Arc<AtomicUsize>);
    impl Drop for Watched {
        fn drop(&mut self) {
            self.1.fetch_add(1, Ordering::AcqRel);
        }
    }

    // 1. Ring breaks via `pop` failure (`break_ring`) while write is in flight.
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.sim.hold(true);
    let drops = Arc::new(AtomicUsize::new(0));
    let ran: Arc<Mutex<Option<(bool, bool, usize)>>> = Arc::default();
    let mut memory = Watched(vec![0x42; 32], drops.clone());
    let region = Region::of(&mut memory.0);
    let ran_with = ran.clone();
    let then = Then::owned(
        memory,
        Box::new(move |done| {
            *ran_with.lock().unwrap() =
                Some((done.result.is_err(), done.buf.is_none(), done.filled));
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    raw: None,
                    owned: None,
                },
            )
        }),
    );
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::Write { file, offset: 0 },
            Buf::Region(region),
            then,
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.sim.fail_pops(5);
    h.drain(1);
    assert_eq!(
        *ran.lock().unwrap(),
        Some((true, true, 0)),
        "continuation ran with ring failure and buf: None"
    );
    assert_eq!(
        drops.load(Ordering::Acquire),
        0,
        "memory the kernel may still read was leaked"
    );
    assert_eq!(h.pending(), 0);

    // 2. Ring breaks before issuer's `end_if_broken` recheck.
    h.sim.fail_pops(0);
    h.sim.hold(false);
    h.sim.release();
    h.read(file, 0, 10, 2).unwrap(); // makes a fresh ring
    h.drain(1);
    let ring = h.engine.ring().unwrap();
    let drops2 = Arc::new(AtomicUsize::new(0));
    let ran2: Arc<Mutex<Option<(bool, bool)>>> = Arc::default();
    let mut memory2 = Watched(vec![0x24; 16], drops2.clone());
    let region2 = Region::of(&mut memory2.0);
    let ran2_with = ran2.clone();
    let then2 = Then::owned(
        memory2,
        Box::new(move |done| {
            *ran2_with.lock().unwrap() = Some((done.result.is_err(), done.buf.is_none()));
            FrameBox::new(
                FrameHeader::new(3),
                Done {
                    done: None,
                    raw: None,
                    owned: None,
                },
            )
        }),
    );
    let op = Engine::op(
        super::Kind::Write { file, offset: 0 },
        super::Route::Ring(ring.clone()),
        Buf::Region(region2),
        then2,
    );
    let held = h.engine.begin(op, super::State::Issuing).unwrap();
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine.set_state(held, super::State::InFlight);
    let entry = super::Entry {
        write: true,
        file,
        // SAFETY: the slot is `InFlight` with nothing else touching the record in this test.
        buf: unsafe {
            (*held.rec.as_ptr())
                .op
                .as_ref()
                .unwrap()
                .buf
                .write_bytes()
                .as_ptr() as usize
        },
        len: 16,
        offset: 0,
        user_data: super::token(held.slot, held.generation),
    };
    assert!(ring.incoming.offer(entry).is_ok());
    h.engine.flush_ring(&ring);
    ring.broken.store(true, Ordering::Release);
    h.engine.end_if_broken(&ring, entry.user_data);
    h.drain(1);
    assert_eq!(*ran2.lock().unwrap(), Some((true, true)));
    assert_eq!(drops2.load(Ordering::Acquire), 0);
    assert_eq!(h.pending(), 0);
}

#[test]
fn dropping_windows_engine_with_in_flight_owned_write_leaks_memory_without_calling_then() {
    use std::sync::atomic::AtomicUsize;

    struct Watched(Vec<u8>, Arc<AtomicUsize>);
    impl Drop for Watched {
        fn drop(&mut self) {
            self.1.fetch_add(1, Ordering::AcqRel);
        }
    }

    for ioring in [false, true] {
        let h = Harness::with(Some(full_probe()), ioring, MAX_PIECE);
        let file = h.sim.file(&content(64));
        h.sim.hold(true);
        let drops = Arc::new(AtomicUsize::new(0));
        let called = Arc::new(AtomicBool::new(false));
        let called_in = called.clone();
        let mut memory = Watched(vec![0x99; 32], drops.clone());
        let region = Region::of(&mut memory.0);
        let then = Then::owned(
            memory,
            Box::new(move |_| {
                called_in.store(true, Ordering::Release);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: None,
                        owned: None,
                    },
                )
            }),
        );
        h.front.pending.fetch_add(1, Ordering::AcqRel);
        h.engine
            .submit(
                Request::Write { file, offset: 0 },
                Buf::Region(region),
                then,
                None,
                &Cell::new(false),
            )
            .unwrap();
        drop(h);
        assert_eq!(
            drops.load(Ordering::Acquire),
            0,
            "in-flight write memory must be leaked on drop (ioring = {ioring})"
        );
        assert!(!called.load(Ordering::Acquire));
    }
}

// ---- time limits and cancel of socket operations

fn recv_buf() -> IoBuf {
    IoBuf {
        bytes: vec![0; 64],
        filled: 0,
    }
}

const LIMIT: Duration = Duration::from_millis(100);

fn cancels(h: &Harness) -> usize {
    h.sim
        .log()
        .iter()
        .filter(|l| l.starts_with("cancel"))
        .count()
}

#[test]
fn a_receive_whose_limit_passed_times_out_at_the_next_poll_and_the_socket_receives_afterwards() {
    let h = Harness::new();
    let sock = h.sim.sock();
    // The call stays pending: a silent peer.
    h.sim.hold(true);
    h.submit_limited(Request::Recv { sock }, recv_buf(), io_then(1), Some(LIMIT))
        .unwrap();
    assert!(h.pull_with(&mut |_| false).is_empty());
    h.sim.advance(LIMIT - Duration::from_millis(1));
    assert!(h.pull_with(&mut |_| false).is_empty());
    assert_eq!(cancels(&h), 0, "not before the limit");
    h.sim.advance(Duration::from_millis(1));
    let done = ended(h.one());
    let error = done.result.unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::TimedOut);
    // Its own marker: an operation the OS aborted is `TimedOut` to std too, with its code.
    assert!(LimitPassed::is(&error) && !Cancelled::is(&error));
    assert!(error.raw_os_error().is_none());
    assert_eq!((done.buf.bytes.len(), done.buf.filled), (64, 0));
    assert_eq!(cancels(&h), 1);
    assert_eq!(h.pending(), 0);
    assert!(h.pull_with(&mut |_| false).is_empty(), "ends once");
    // The socket is usable.
    h.sim.hold(false);
    h.sim.feed(sock, b"hello");
    h.submit(Request::Recv { sock }, recv_buf(), io_then(2))
        .unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 5);
}

#[test]
fn limited_operations_that_finish_in_time_end_once_and_leave_no_limit_behind() {
    let h = Harness::with(None, true, 100);
    let sock = h.sim.sock();
    let listener = h.sim.sock();
    let to: SocketAddr = "127.0.0.1:9".parse().unwrap();
    h.sim.feed(sock, b"abc");
    h.submit_limited(Request::Recv { sock }, recv_buf(), io_then(1), Some(LIMIT))
        .unwrap();
    // Three pieces, bound by one limit.
    let buf = IoBuf {
        bytes: vec![1; 250],
        filled: 250,
    };
    h.submit_limited(
        Request::Send {
            sock,
            piece: DEFAULT_PIECE,
        },
        buf,
        io_then(2),
        Some(LIMIT),
    )
    .unwrap();
    h.submit_limited(
        Request::Accept { listener },
        IoBuf::default(),
        raw_then(3),
        Some(LIMIT),
    )
    .unwrap();
    h.submit_limited(
        Request::Connect { sock, to },
        IoBuf::default(),
        raw_then(4),
        Some(LIMIT),
    )
    .unwrap();
    assert_ne!(
        h.engine.next_deadline.load(Ordering::Acquire),
        super::NO_DEADLINE
    );
    let done = h.drain(4);
    let mut sizes: Vec<usize> = Vec::new();
    for d in done {
        let (_, d) = d.into_inner();
        match (d.done, d.raw) {
            (Some(io), None) => sizes.push(io.result.unwrap()),
            (None, Some(raw)) => {
                raw.unwrap();
            }
            _ => unreachable!(),
        }
    }
    sizes.sort_unstable();
    assert_eq!(sizes, [3, 250]);
    assert_eq!(
        h.engine.next_deadline.load(Ordering::Acquire),
        super::NO_DEADLINE
    );
    // Past the limit, nothing more ends and nothing is cancelled.
    h.sim.advance(LIMIT * 2);
    assert!(h.pull_with(&mut |_| false).is_empty());
    assert_eq!(cancels(&h), 0);
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_cancelled_receive_ends_once_with_the_cancelled_error() {
    let h = Harness::new();
    let sock = h.sim.sock();
    h.sim.hold(true);
    let id = h
        .submit_limited(Request::Recv { sock }, recv_buf(), io_then(1), None)
        .unwrap();
    h.engine.cancel(id);
    h.engine.cancel(id);
    let done = ended(h.one());
    let error = done.result.unwrap_err();
    assert!(Cancelled::is(&error) && !LimitPassed::is(&error));
    assert_eq!(error.kind(), io::ErrorKind::Other);
    assert!(error.raw_os_error().is_none());
    assert_eq!((done.buf.bytes.len(), done.buf.filled), (64, 0));
    assert!(h.pull_with(&mut |_| false).is_empty());
    // Ended: a cancel now is nothing.
    let before = cancels(&h);
    h.engine.cancel(id);
    assert_eq!(cancels(&h), before);
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_cancelled_send_that_is_still_pending_ends_once_with_its_buffer() {
    let h = Harness::new();
    let sock = h.sim.sock();
    h.sim.hold(true);
    let buf = IoBuf {
        bytes: vec![9; 1000],
        filled: 1000,
    };
    let id = h
        .submit_limited(
            Request::Send {
                sock,
                piece: DEFAULT_PIECE,
            },
            buf,
            io_then(1),
            None,
        )
        .unwrap();
    assert!(h.pull_with(&mut |_| false).is_empty());
    h.engine.cancel(id);
    let done = ended(h.one());
    assert!(Cancelled::is(&done.result.unwrap_err()));
    assert_eq!(done.buf.bytes.len(), 1000);
    assert!(h.pull_with(&mut |_| false).is_empty());
}

#[test]
fn a_cancel_that_loses_the_race_with_the_completion_delivers_the_real_result_once() {
    let h = Harness::new();
    let sock = h.sim.sock();
    h.sim.feed(sock, b"data");
    h.sim.hold(true);
    let id = h
        .submit_limited(Request::Recv { sock }, recv_buf(), io_then(1), None)
        .unwrap();
    // The kernel finishes the call (its packet is queued) before the cancel is made.
    h.sim.release();
    h.engine.cancel(id);
    let done = ended(h.one());
    assert_eq!(done.result.unwrap(), 4);
    assert!(h.pull_with(&mut |_| false).is_empty());
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_cancel_of_an_operation_that_ended_misses_the_one_that_took_its_slot() {
    let h = Harness::new();
    let sock = h.sim.sock();
    let old = h
        .submit_limited(Request::Recv { sock }, recv_buf(), io_then(1), None)
        .unwrap();
    h.one();
    h.sim.hold(true);
    h.sim.feed(sock, b"later");
    let new = h
        .submit_limited(Request::Recv { sock }, recv_buf(), io_then(2), None)
        .unwrap();
    assert_eq!(old.lane(), new.lane(), "the slot was reused");
    assert_ne!(old, new);
    let before = cancels(&h);
    h.engine.cancel(old);
    assert_eq!(cancels(&h), before);
    h.sim.release();
    assert_eq!(ended(h.one()).result.unwrap(), 5);
}

#[test]
fn a_limit_or_cancel_that_comes_between_two_pieces_ends_the_operation_there() {
    for timeout in [false, true] {
        let h = Harness::with(None, true, 100);
        let sock = h.sim.sock();
        let buf = IoBuf {
            bytes: vec![1; 250],
            filled: 250,
        };
        // The first piece's packet is queued, not yet polled: the operation is in flight.
        let id = h
            .submit_limited(
                Request::Send {
                    sock,
                    piece: DEFAULT_PIECE,
                },
                buf,
                io_then(1),
                timeout.then_some(LIMIT),
            )
            .unwrap();
        if timeout {
            h.sim.advance(LIMIT);
        } else {
            h.engine.cancel(id);
        }
        let done = ended(h.one());
        let error = done.result.unwrap_err();
        if timeout {
            assert_eq!(error.kind(), io::ErrorKind::TimedOut);
        } else {
            assert!(Cancelled::is(&error));
        }
        assert_eq!(h.sim.sent(sock).len(), 100, "no piece went in after it");
        assert_eq!(done.buf.bytes.len(), 250);
        assert_eq!(h.pending(), 0);
    }
}

#[test]
fn a_limited_accept_times_out_and_closes_its_socket_and_a_limited_connect_times_out() {
    let h = Harness::new();
    let listener = h.sim.sock();
    h.sim.hold(true);
    h.submit_limited(
        Request::Accept { listener },
        IoBuf::default(),
        raw_then(1),
        Some(LIMIT),
    )
    .unwrap();
    h.sim.advance(LIMIT);
    let error = h.one().raw.take().unwrap().unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::TimedOut);
    assert_eq!(
        h.sim.closed_sockets().len(),
        1,
        "the socket the accept made"
    );
    // The listener accepts afterwards.
    h.sim.hold(false);
    h.submit(Request::Accept { listener }, IoBuf::default(), raw_then(2))
        .unwrap();
    assert!(h.one().raw.take().unwrap().is_ok());

    let sock = h.sim.sock();
    let to: SocketAddr = "10.255.255.1:80".parse().unwrap();
    h.sim.hold(true);
    h.submit_limited(
        Request::Connect { sock, to },
        IoBuf::default(),
        raw_then(3),
        Some(LIMIT),
    )
    .unwrap();
    h.sim.advance(LIMIT);
    let error = h.one().raw.take().unwrap().unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::TimedOut);
    assert_eq!(h.pending(), 0);
}

#[test]
fn an_operation_the_os_aborted_is_none_of_cancel_and_limit() {
    let h = Harness::new();
    let sock = h.sim.sock();
    // `ERROR_OPERATION_ABORTED` (995), as std reads it: `TimedOut`, with its OS code.
    h.sim
        .fail_next_completion(Op::Recv, io::Error::from_raw_os_error(995));
    h.submit(Request::Recv { sock }, recv_buf(), io_then(1))
        .unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(error.raw_os_error(), Some(995));
    assert!(!Cancelled::is(&error) && !LimitPassed::is(&error));
}

#[test]
fn the_id_of_another_engine_cancels_nothing() {
    let (a, b) = (Harness::new(), Harness::new());
    let (sock_a, sock_b) = (a.sim.sock(), b.sim.sock());
    a.sim.hold(true);
    b.sim.hold(true);
    let id_a = a
        .submit_limited(Request::Recv { sock: sock_a }, recv_buf(), io_then(1), None)
        .unwrap();
    let id_b = b
        .submit_limited(Request::Recv { sock: sock_b }, recv_buf(), io_then(1), None)
        .unwrap();
    assert_ne!(id_a, id_b);
    b.engine.cancel(id_a);
    a.engine.cancel(id_b);
    assert_eq!((cancels(&a), cancels(&b)), (0, 0));
    a.engine.cancel(id_a);
    assert!(Cancelled::is(&ended(a.one()).result.unwrap_err()));
}

#[test]
fn a_cancelled_limited_operation_leaves_the_limit_set_and_ends_once() {
    let h = Harness::new();
    let sock = h.sim.sock();
    h.sim.hold(true);
    let id = h
        .submit_limited(Request::Recv { sock }, recv_buf(), io_then(1), Some(LIMIT))
        .unwrap();
    assert_eq!(
        h.engine.next_deadline.load(Ordering::Acquire),
        u64::try_from(LIMIT.as_nanos()).unwrap()
    );
    h.engine.cancel(id);
    let error = ended(h.one()).result.unwrap_err();
    assert!(Cancelled::is(&error) && !LimitPassed::is(&error));
    assert_eq!(
        h.engine.next_deadline.load(Ordering::Acquire),
        super::NO_DEADLINE
    );
    h.sim.advance(LIMIT * 2);
    assert!(h.pull_with(&mut |_| false).is_empty());
}

#[test]
fn a_send_ended_between_pieces_says_how_many_bytes_went() {
    let h = Harness::with(None, true, 100);
    let sock = h.sim.sock();
    let buf = IoBuf {
        bytes: vec![1; 250],
        filled: 250,
    };
    let id = h
        .submit_limited(
            Request::Send {
                sock,
                piece: DEFAULT_PIECE,
            },
            buf,
            io_then(1),
            None,
        )
        .unwrap();
    h.engine.cancel(id);
    let error = ended(h.one()).result.unwrap_err();
    assert_eq!(Cancelled::moved_of(&error), Some(100));
}

// ---- hand-offs to the poller

/// The ids of the frames `tags` name (the order a poll delivers them in is not the point).
fn tag_ids(tags: impl IntoIterator<Item = u64>) -> Vec<u64> {
    let mut ids: Vec<u64> = tags
        .into_iter()
        .map(|tag| FrameHeader::new(tag).id_hash())
        .collect();
    ids.sort_unstable();
    ids
}

#[test]
fn failures_from_4_submitters_are_each_delivered_once() {
    const THREADS: u64 = 4;
    const EACH: u64 = 8;
    let h = Harness::new();
    let file = h.sim.file(&content(10));
    h.front
        .pending
        .fetch_add((THREADS * EACH) as usize, Ordering::AcqRel);
    std::thread::scope(|scope| {
        for thread in 0..THREADS {
            let engine = &*h.engine;
            scope.spawn(move || {
                for i in 0..EACH {
                    let op = Engine::op(
                        super::Kind::Read {
                            file,
                            offset: 0,
                            piece: DEFAULT_PIECE,
                        },
                        super::Route::Port,
                        IoBuf::default().into(),
                        io_then(thread * 100 + i),
                    );
                    let held = engine.begin(op, super::State::Issuing).unwrap();
                    engine.fail(held, io::Error::from_raw_os_error(5));
                }
            });
        }
    });
    let done = h.drain((THREADS * EACH) as usize);
    for done in &done {
        assert!(done.done.as_ref().unwrap().result.is_err());
    }
    let got: Vec<u64> = done.iter().map(|done| done.header().id_hash()).collect();
    assert_eq!(
        got,
        tag_ids((0..THREADS).flat_map(|t| (0..EACH).map(move |i| t * 100 + i)))
    );
    assert!(h.pull_with(&mut |_| false).is_empty(), "each only once");
    assert_eq!(h.engine.strays.load(Ordering::Relaxed), 0);
    assert_eq!(h.pending(), 0);
}

#[test]
fn pool_results_from_many_threads_are_each_polled_once() {
    const JOBS: u64 = 32;
    let h = Harness::new();
    let file = h.sim.file(&content(10));
    h.front.pending.fetch_add(JOBS as usize, Ordering::AcqRel);
    let mut deliveries = Vec::new();
    for tag in 0..JOBS {
        let op = Engine::op(
            super::Kind::FileLen { file },
            super::Route::Pool,
            IoBuf::default().into(),
            raw_then(tag),
        );
        let held = h.engine.begin(op, super::State::Issuing).unwrap();
        h.engine.set_state(held, super::State::InFlight);
        deliveries.push((tag, h.engine.delivery(held)));
    }
    std::thread::scope(|scope| {
        while !deliveries.is_empty() {
            let chunk = deliveries.split_off(deliveries.len().saturating_sub(4));
            scope.spawn(move || {
                for (tag, delivery) in chunk {
                    delivery.deliver(Ok(tag as usize + 1000));
                }
            });
        }
    });
    let done = h.drain(JOBS as usize);
    let mut sums: Vec<usize> = done
        .into_iter()
        .map(|done| done.into_inner().1.raw.unwrap().unwrap())
        .collect();
    sums.sort_unstable();
    assert_eq!(
        sums,
        (0..JOBS as usize).map(|i| i + 1000).collect::<Vec<_>>()
    );
    assert!(h.pull_with(&mut |_| false).is_empty(), "each only once");
    assert_eq!(h.engine.strays.load(Ordering::Relaxed), 0);
}

#[test]
fn one_poll_walks_the_ring_of_every_submitting_thread() {
    const THREADS: u64 = 6;
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    std::thread::scope(|scope| {
        for tag in 0..THREADS {
            let h = &h;
            scope.spawn(move || h.read(file, 0, 10, tag).unwrap());
        }
    });
    assert_eq!(h.sim.rings_made(), THREADS as usize, "one ring per thread");
    assert_eq!(
        h.engine.ring_count.load(Ordering::Acquire),
        THREADS as usize
    );
    let done = h.pull_with(&mut |_| false);
    assert_eq!(
        done.len(),
        THREADS as usize,
        "a single poll took every ring's end"
    );
    let got: Vec<u64> = done.iter().map(|d| d.header().id_hash()).collect();
    let mut got = got;
    got.sort_unstable();
    assert_eq!(got, tag_ids(0..THREADS));
}

// ---- the slab and the limits, with no lock

#[test]
fn a_packet_for_a_slot_with_a_cancel_in_the_call_waits_for_the_next_poll() {
    let h = Harness::new();
    let sock = h.sim.sock();
    h.sim.feed(sock, b"data");
    h.sim.hold(true);
    let id = h
        .submit_limited(Request::Recv { sock }, recv_buf(), io_then(1), None)
        .unwrap();
    // A cancel is in its call (the slot is pinned) when the kernel finishes the operation.
    let cell = h.engine.slab.cell(id.lane()).unwrap();
    let asked = cell.ask_to_end(id.token(), super::End::Cancelled);
    assert_eq!(asked, super::slab::Asked::Cancel);
    h.sim.release();
    assert!(
        h.pull_with(&mut |_| false).is_empty(),
        "the slot stays while the cancel names its record"
    );
    assert_eq!(h.pending(), 1);
    assert_eq!(h.engine.inbox_len(), 1, "its packet waits");
    cell.unpin();
    assert_eq!(ended(h.one()).result.unwrap(), 4);
    assert_eq!(h.pending(), 0);
}

#[test]
fn limits_begun_on_8_threads_each_expire_once() {
    let h = Harness::new();
    let file = h.sim.file(&content(10));
    let now = super::sys::Sys::now_ns(&*h.sim);
    let held = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..8u64)
            .map(|thread| {
                let engine = &h.engine;
                scope.spawn(move || {
                    (0..4u64)
                        .map(|i| {
                            let mut op = Engine::op(
                                super::Kind::Read {
                                    file,
                                    offset: 0,
                                    piece: DEFAULT_PIECE,
                                },
                                super::Route::Port,
                                IoBuf::default().into(),
                                io_then(thread * 10 + i),
                            );
                            op.deadline = Some(now + 100 + thread * 4 + i);
                            let held = engine.begin(op, super::State::Issuing).unwrap();
                            engine.set_state(held, super::State::InFlight);
                            held.slot
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().unwrap())
            .collect::<Vec<_>>()
    });
    assert_eq!(held.len(), 32);
    h.front.pending.fetch_add(32, Ordering::AcqRel);
    assert_eq!(h.engine.next_deadline.load(Ordering::Acquire), now + 100);
    // Nothing before the first limit.
    h.sim.advance(Duration::from_nanos(99));
    h.pull_with(&mut |_| false);
    for slot in &held {
        assert_eq!(h.engine.slab.cell(*slot).unwrap().load().end(), None);
    }
    // Half of them pass.
    h.sim.advance(Duration::from_nanos(1 + 15));
    h.pull_with(&mut |_| false);
    let ended = held
        .iter()
        .filter(|slot| {
            h.engine.slab.cell(**slot).unwrap().load().end() == Some(super::End::TimedOut)
        })
        .count();
    assert_eq!(ended, 16);
    assert_eq!(
        h.engine.next_deadline.load(Ordering::Acquire),
        now + 100 + 16
    );
    h.sim.advance(Duration::from_nanos(100));
    h.pull_with(&mut |_| false);
    assert_eq!(
        h.engine.next_deadline.load(Ordering::Acquire),
        super::NO_DEADLINE
    );
}

#[test]
fn a_ring_that_breaks_while_another_thread_submits_hands_nothing_to_the_kernel() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 99).unwrap(); // makes this thread's ring
    h.drain(1);
    let ring = h.engine.rings[0].get().unwrap().clone();
    let submits = h.sim.submit_sizes().len();
    let busy = ring.inner.try_claim().expect("free");
    for tag in 0..3u64 {
        h.read(file, tag * 10, 10, tag).unwrap();
    }
    // The ring breaks while the claim is held elsewhere: its operations end at once ...
    h.engine.break_ring(&ring, &io::Error::from_raw_os_error(5));
    drop(busy);
    // ... and the entries that were waiting are dropped by the next flush, not built.
    h.engine.flush_ring(&ring);
    assert_eq!(h.sim.submit_sizes().len(), submits);
    for done in h.drain(3) {
        let error = ended(done).result.unwrap_err();
        assert!(error.to_string().contains("IoRing failed"), "{error}");
    }
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_handle_value_the_system_gave_again_joins_the_port_again() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap();
    h.drain(1);
    // The caller closes the handle and says so; the same value comes back as a new handle.
    h.engine.forget(file);
    h.sim.reuse(file, false);
    h.read(file, 0, 10, 2).unwrap();
    h.drain(1);
    let joins = h
        .sim
        .log()
        .iter()
        .filter(|l| l.starts_with("associate"))
        .count();
    assert_eq!(joins, 2);
}

#[test]
fn a_rest_offered_while_the_owner_builds_is_submitted_once() {
    use std::sync::atomic::AtomicBool;
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.read(file, 0, 10, 1).unwrap(); // makes this thread's ring
    h.drain(1);
    let ring = h.engine.ring().unwrap();
    // A second operation, in flight and with its entry built, but not yet offered.
    let op = Engine::op(
        super::Kind::Read {
            file,
            offset: 10,
            piece: DEFAULT_PIECE,
        },
        super::Route::Ring(ring.clone()),
        IoBuf {
            bytes: vec![0u8; 10],
            filled: 0,
        }
        .into(),
        io_then(2),
    );
    let held = h.engine.begin(op, super::State::Issuing).unwrap();
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine.set_state(held, super::State::InFlight);
    let entry = super::Entry {
        write: false,
        file,
        // SAFETY: the slot is `InFlight` with nothing else touching the record in this test.
        buf: unsafe {
            (*held.rec.as_ptr())
                .op
                .as_mut()
                .unwrap()
                .buf
                .bytes_mut()
                .as_mut_ptr() as usize
        },
        len: 10,
        offset: 10,
        user_data: super::token(held.slot, held.generation),
    };
    // Another thread offers it after the owner's last look at the queue and before the owner lets
    // go: the owner is in its submit then.
    let offered = Arc::new(AtomicBool::new(false));
    {
        let (ring, offered) = (ring.clone(), offered.clone());
        h.sim.on_submit(Arc::new(move || {
            if !offered.swap(true, Ordering::AcqRel) {
                assert!(ring.incoming.offer(entry).is_ok());
            }
        }));
    }
    let before = h.sim.submit_sizes().len();
    h.read(file, 0, 10, 3).unwrap();
    assert!(offered.load(Ordering::Acquire));
    // Without waiting for a poll, the owner looked again and submitted the rest, once.
    assert_eq!(h.sim.submit_sizes()[before..], [1, 1]);
    assert_eq!(h.drain(2).len(), 2);
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_ring_that_breaks_while_a_slot_is_being_made_ends_what_is_in_flight() {
    let h = Harness::with(Some(full_probe()), true, MAX_PIECE);
    let file = h.sim.file(&content(100));
    h.sim.hold(true);
    h.read(file, 0, 10, 1).unwrap();
    let ring = h.engine.ring().unwrap();
    // Another thread counted the first slot of the next chunk and is not done making the chunk.
    while h.engine.slab.made() < 65 {
        h.engine.slab.reserve_without_chunk();
    }
    assert!(h.engine.slab.cell(64).is_none());
    h.engine.break_ring(&ring, &io::Error::from_raw_os_error(5));
    let error = ended(h.one()).result.unwrap_err();
    assert!(error.to_string().contains("IoRing failed"), "{error}");
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "two polls are inside one engine")]
fn a_poll_inside_a_poll_is_refused_in_debug() {
    let h = Harness::new();
    // SAFETY: no poll runs in this test.
    let _first = unsafe { h.engine.poller.enter() };
    // SAFETY: deliberately not sound: this is the second entry the debug check must refuse.
    let _second = unsafe { h.engine.poller.enter() };
}

#[test]
fn a_file_a_ring_serves_is_taken_by_the_port_route_and_ends_with_the_refusal() {
    // Where the claim says a ring serves the file and this thread reaches the port route, the
    // operation is taken and ends with the error.
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    h.engine.routes.claim(file, RouteState::Ring);
    h.read(file, 0, 10, 1).unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert!(error.to_string().contains("IoRing"), "{error}");
    assert!(!h.sim.log().iter().any(|l| l.starts_with("associate")));
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_handle_the_set_cannot_hold_is_taken_and_ends_with_an_error() {
    let h = Harness::new();
    h.sim.mint_next(usize::MAX);
    let to = std::net::SocketAddr::from(([127, 0, 0, 1], 80));
    let sock = h.engine.new_socket(to).unwrap();
    assert_eq!(sock, usize::MAX);
    h.submit(
        Request::Recv { sock },
        IoBuf {
            bytes: vec![0; 4],
            filled: 0,
        },
        io_then(1),
    )
    .unwrap();
    let error = ended(h.one()).result.unwrap_err();
    assert!(error.to_string().contains("too many handles"), "{error}");
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_handle_of_a_closed_engine_made_one_that_was_not_forgotten_is_joined_again() {
    let h = Harness::new();
    let sock = h.sim.sock();
    assert!(matches!(h.engine.join_port(sock, true), Join::Ready));
    // The engine's socket closes without `forget`, and the system gives its value to the
    // caller's new socket, which is on no port.
    h.sim.reuse(sock, false);
    h.sim.feed(sock, b"abcd");
    h.submit(
        Request::Recv { sock },
        IoBuf {
            bytes: vec![0; 4],
            filled: 0,
        },
        io_then(1),
    )
    .unwrap();
    assert_eq!(
        h.sim
            .log()
            .iter()
            .filter(|l| l.starts_with("associate"))
            .count(),
        2,
        "the new handle joined the port"
    );
    assert_eq!(ended(h.one()).result.unwrap(), 4);
}

#[test]
fn a_socket_of_a_value_a_ring_once_served_joins_the_port() {
    let h = Harness::new();
    let sock = h.sim.sock();
    // An earlier file of this value was served by a ring and closed.
    h.engine.routes.claim(sock, RouteState::Ring);
    assert!(matches!(h.engine.join_port(sock, true), Join::Ready));
    assert_eq!(h.engine.routes.get(sock), Some(RouteState::Joined));
}

#[test]
fn a_held_operation_gets_the_real_error_when_the_claimers_associate_fails() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    // `ERROR_INVALID_HANDLE` (6): a non-87 error, not "belongs to another completion port".
    h.sim.fail_associate(file, 6);
    let (engine, front) = (h.engine.clone(), h.front.clone());
    let (first, second) = with_second_operation_inside_associate(
        &h,
        || h.read(file, 0, 10, 1),
        move || {
            front.pending.fetch_add(1, Ordering::AcqRel);
            engine
                .submit(
                    Request::Read {
                        file,
                        offset: 10,
                        piece: DEFAULT_PIECE,
                    },
                    IoBuf {
                        bytes: vec![0; 10],
                        filled: 0,
                    }
                    .into(),
                    io_then(2),
                    None,
                    &Cell::new(false),
                )
                .map(|_| ())
                .map_err(|refused| refused.error)
        },
    );
    first.unwrap();
    second.lock().unwrap().take().unwrap().unwrap();
    let done = h.drain(2);
    assert_eq!(
        done.iter()
            .map(|d| d.header().id_hash())
            .collect::<Vec<_>>(),
        tag_ids([1, 2])
    );
    for done in done {
        let error = ended(done).result.unwrap_err();
        assert_eq!(error.raw_os_error(), Some(6), "{error}");
        assert!(
            !error.to_string().contains("another completion port"),
            "{error}"
        );
    }
    assert_eq!(h.engine.routes.get(file), None, "no claim is left");
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_held_operation_succeeds_when_a_transient_associate_error_clears() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    // `ERROR_NOT_ENOUGH_MEMORY` (8) on the claimer's attempt, cleared before the poll retries.
    h.sim.fail_associate(file, 8);
    let (engine, front, sim) = (h.engine.clone(), h.front.clone(), h.sim.clone());
    let (first, second) = with_second_operation_inside_associate(
        &h,
        || h.read(file, 0, 10, 1),
        move || {
            front.pending.fetch_add(1, Ordering::AcqRel);
            let started = engine
                .submit(
                    Request::Read {
                        file,
                        offset: 10,
                        piece: DEFAULT_PIECE,
                    },
                    IoBuf {
                        bytes: vec![0; 10],
                        filled: 0,
                    }
                    .into(),
                    io_then(2),
                    None,
                    &Cell::new(false),
                )
                .map(|_| ())
                .map_err(|refused| refused.error);
            sim.fail_associate(file, 0);
            started
        },
    );
    first.unwrap();
    second.lock().unwrap().take().unwrap().unwrap();
    let mut done = h.drain(2).into_iter();
    let first_done = ended(done.next().unwrap());
    let second_done = ended(done.next().unwrap());
    assert_eq!(first_done.result.unwrap_err().raw_os_error(), Some(8));
    assert_eq!(second_done.result.unwrap(), 10);
    assert_eq!(h.engine.routes.get(file), Some(RouteState::Joined));
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_forget_during_a_join_does_not_lose_the_joined_state() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    let engine = h.engine.clone();
    let (first, forgot) = with_second_operation_inside_associate(
        &h,
        || h.read(file, 0, 10, 1),
        move || {
            engine.forget(file);
            Ok(())
        },
    );
    first.unwrap();
    forgot.lock().unwrap().take().unwrap().unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.engine.routes.get(file), Some(RouteState::Joined));
    // A later operation sees the handle as joined and succeeds rather than being refused.
    h.read(file, 10, 10, 2).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_forget_and_competing_submit_during_a_join_do_not_corrupt_either_operation() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    let (engine, front) = (h.engine.clone(), h.front.clone());
    let (first, second) = with_second_operation_inside_associate(
        &h,
        || h.read(file, 0, 10, 1),
        move || {
            engine.forget(file);
            front.pending.fetch_add(1, Ordering::AcqRel);
            engine
                .submit(
                    Request::Read {
                        file,
                        offset: 10,
                        piece: DEFAULT_PIECE,
                    },
                    IoBuf {
                        bytes: vec![0; 10],
                        filled: 0,
                    }
                    .into(),
                    io_then(2),
                    None,
                    &Cell::new(false),
                )
                .map(|_| ())
                .map_err(|refused| refused.error)
        },
    );
    first.unwrap();
    second.lock().unwrap().take().unwrap().unwrap();
    let done = h.drain(2);
    assert_eq!(
        done.iter()
            .map(|d| d.header().id_hash())
            .collect::<Vec<_>>(),
        tag_ids([1, 2])
    );
    for done in done {
        assert_eq!(ended(done).result.unwrap(), 10);
    }
    assert_eq!(h.engine.routes.get(file), Some(RouteState::Joined));
    let joins = h
        .sim
        .log()
        .iter()
        .filter(|l| l.starts_with("associate"))
        .count();
    assert_eq!(joins, 1, "the handle joined the port once");
    assert_eq!(h.pending(), 0);
}

#[test]
fn a_stale_join_guard_never_clears_or_advances_another_claim() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    // A wins a `Joining` claim, then its claim is cleared and C claims `Joining` with a new token.
    let Claim::Won(token_a) = h.engine.routes.claim(file, RouteState::Joining) else {
        panic!("A wins first claim");
    };
    let guard_a = JoinClaim {
        routes: &h.engine.routes,
        handle: file,
        token: token_a,
        settled: false,
    };
    assert!(
        h.engine
            .routes
            .clear_token(file, token_a, RouteState::Joining)
    );
    let Claim::Won(token_c) = h.engine.routes.claim(file, RouteState::Joining) else {
        panic!("C wins second claim");
    };
    // Dropping A's stale guard does not clear C's `Joining` claim.
    drop(guard_a);
    assert_eq!(h.engine.routes.get(file), Some(RouteState::Joining));
    // Trying to settle with A's stale token does not advance C's `Joining` claim.
    let stale_settle = JoinClaim {
        routes: &h.engine.routes,
        handle: file,
        token: token_a,
        settled: false,
    };
    assert!(!stale_settle.settle());
    assert_eq!(h.engine.routes.get(file), Some(RouteState::Joining));
    // C's own guard settles C's claim to `Joined`.
    let guard_c = JoinClaim {
        routes: &h.engine.routes,
        handle: file,
        token: token_c,
        settled: false,
    };
    assert!(guard_c.settle());
    assert_eq!(h.engine.routes.get(file), Some(RouteState::Joined));
}

#[test]
fn join_port_restores_joined_if_claim_was_cleared_before_settling() {
    let h = Harness::new();
    let file = h.sim.file(&content(100));
    let engine = h.engine.clone();
    let (first, cleared) = with_second_operation_inside_associate(
        &h,
        || h.read(file, 0, 10, 1),
        move || {
            assert!(engine.routes.clear_if(file, RouteState::Joining));
            Ok(())
        },
    );
    first.unwrap();
    cleared.lock().unwrap().take().unwrap().unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.engine.routes.get(file), Some(RouteState::Joined));
    // A subsequent read succeeds rather than hitting a false "another completion port" error.
    h.read(file, 10, 10, 2).unwrap();
    assert_eq!(ended(h.one()).result.unwrap(), 10);
    assert_eq!(h.pending(), 0);
}

fn tracked_win_io_then(tag: u64) -> (Then, Arc<AtomicBool>) {
    struct Guard(Arc<AtomicBool>);
    impl Drop for Guard {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }
    let dropped = Arc::new(AtomicBool::new(false));
    let guard = Guard(dropped.clone());
    let then = Then::Io(Box::new(move |done| {
        let _guard = &guard;
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: Some(done),
                raw: None,
                owned: None,
            },
        )
    }));
    (then, dropped)
}

fn tracked_win_raw_then(tag: u64) -> (Then, Arc<AtomicBool>) {
    struct Guard(Arc<AtomicBool>);
    impl Drop for Guard {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }
    let dropped = Arc::new(AtomicBool::new(false));
    let guard = Guard(dropped.clone());
    let then = Then::Raw(Box::new(move |result| {
        let _guard = &guard;
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: None,
                raw: Some(result),
                owned: None,
            },
        )
    }));
    (then, dropped)
}

#[test]
fn refused_submissions_hand_back_continuation_and_buffer_without_dropping() {
    let h = Harness::new();
    let sync_file = h.sim.synchronous_file(&content(32));
    let skip_file = h.sim.skipping_file(&content(32));
    let sync_sock = h.sim.synchronous_sock();
    let listener = h.sim.sock();
    let sock = h.sim.sock();
    let addr: SocketAddr = "127.0.0.1:8080".parse().unwrap();
    let taken = Cell::new(false);

    // Non-overlapped file on Read and Write.
    for req in [
        Request::Read {
            file: sync_file,
            offset: 0,
            piece: DEFAULT_PIECE,
        },
        Request::Write {
            file: sync_file,
            offset: 0,
        },
        Request::Read {
            file: skip_file,
            offset: 0,
            piece: DEFAULT_PIECE,
        },
    ] {
        let (then, dropped) = tracked_win_io_then(1);
        let refused = h
            .engine
            .submit(
                req,
                IoBuf {
                    bytes: vec![1, 2, 3, 4],
                    filled: 4,
                }
                .into(),
                then,
                None,
                &taken,
            )
            .unwrap_err();
        assert!(!taken.get());
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        let Buf::Vec(buf) = refused.buf else {
            panic!("expected IoBuf back");
        };
        assert_eq!(buf.bytes, vec![1, 2, 3, 4]);
        let Then::Io(then) = refused.then else {
            panic!("expected Then::Io back");
        };
        let frame = then(IoDone {
            buf,
            result: Err(refused.error),
        });
        assert_eq!(frame.header().id_hash(), 1);
        assert!(dropped.load(Ordering::Acquire));
    }

    // Non-overlapped socket on Send, Recv, SendTo, Accept, Connect.
    for (req, (then, dropped), buf) in [
        (
            Request::Send {
                sock: sync_sock,
                piece: DEFAULT_PIECE,
            },
            tracked_win_io_then(2),
            IoBuf {
                bytes: vec![9; 4],
                filled: 4,
            },
        ),
        (
            Request::Recv { sock: sync_sock },
            tracked_win_io_then(2),
            IoBuf {
                bytes: vec![9; 4],
                filled: 4,
            },
        ),
        (
            Request::SendTo {
                sock: sync_sock,
                to: addr,
            },
            tracked_win_io_then(2),
            IoBuf {
                bytes: vec![9; 4],
                filled: 4,
            },
        ),
        (
            Request::Accept {
                listener: sync_sock,
            },
            tracked_win_raw_then(2),
            IoBuf::default(),
        ),
        (
            Request::Connect {
                sock: sync_sock,
                to: addr,
            },
            tracked_win_raw_then(2),
            IoBuf::default(),
        ),
    ] {
        let refused = h
            .engine
            .submit(req, buf.into(), then, None, &taken)
            .unwrap_err();
        assert!(!taken.get());
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        drop(refused);
        assert!(dropped.load(Ordering::Acquire));
    }

    // `accept_socket` failure on Accept returns continuation uncalled.
    h.sim.fail_accept_socket(Some(10024));
    let (then, dropped) = tracked_win_raw_then(3);
    let refused = h
        .engine
        .submit(
            Request::Accept { listener },
            IoBuf::default().into(),
            then,
            None,
            &taken,
        )
        .unwrap_err();
    assert!(!taken.get());
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.raw_os_error(), Some(10024));
    drop(refused);
    assert!(dropped.load(Ordering::Acquire));
    h.sim.fail_accept_socket(None);

    // `bind_any` failure on Connect returns continuation uncalled.
    h.sim.fail_bind_any(Some(10048));
    let (then, dropped) = tracked_win_raw_then(4);
    let refused = h
        .engine
        .submit(
            Request::Connect { sock, to: addr },
            IoBuf::default().into(),
            then,
            None,
            &taken,
        )
        .unwrap_err();
    assert!(!taken.get());
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.raw_os_error(), Some(10048));
    drop(refused);
    assert!(dropped.load(Ordering::Acquire));
    h.sim.fail_bind_any(None);

    // `OpenAt` refusal on non-Windows returns continuation uncalled.
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        let (then, dropped) = tracked_win_raw_then(5);
        let refused = h
            .engine
            .submit(
                Request::OpenAt {
                    path: PathBuf::from("x"),
                    flags: 0,
                    mode: 0,
                },
                IoBuf::default().into(),
                then,
                None,
                &taken,
            )
            .unwrap_err();
        assert!(!taken.get());
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        drop(refused);
        assert!(dropped.load(Ordering::Acquire));
    }
}

#[test]
fn slab_full_refusal_hands_back_continuation_and_closes_accept_socket() {
    let sim = Arc::new(Sim::new());
    sim.set_probe(None);
    sim.hold(true);
    let engine =
        Engine::with_capacity(sim.clone(), &AsyncIoOptions::default(), MAX_PIECE, 1).unwrap();
    let file = sim.file(&content(32));
    let listener = sim.sock();
    let taken = Cell::new(false);

    // Occupy the single slab slot.
    engine
        .submit(
            Request::Read {
                file,
                offset: 0,
                piece: DEFAULT_PIECE,
            },
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            io_then(1),
            None,
            &taken,
        )
        .unwrap();
    assert!(taken.get());

    // A second Read is refused with slab full, returning both `buf` and `then` without dropping.
    let taken_read = Cell::new(false);
    let (then, dropped) = tracked_win_io_then(2);
    let refused = engine
        .submit(
            Request::Read {
                file,
                offset: 8,
                piece: DEFAULT_PIECE,
            },
            IoBuf {
                bytes: vec![7; 12],
                filled: 0,
            }
            .into(),
            then,
            None,
            &taken_read,
        )
        .unwrap_err();
    assert!(!taken_read.get());
    assert!(!dropped.load(Ordering::Acquire));
    assert!(refused.error.to_string().contains("too many operations"));
    let Buf::Vec(buf) = refused.buf else {
        panic!("expected IoBuf back");
    };
    assert_eq!(buf.bytes, vec![7; 12]);
    drop(refused.then);
    assert!(dropped.load(Ordering::Acquire));

    // A refused Accept closes the freshly minted accept socket and returns `then` undropped.
    let closed_before = sim.closed_sockets().len();
    let taken_accept = Cell::new(false);
    let (then, dropped) = tracked_win_raw_then(3);
    let refused = engine
        .submit(
            Request::Accept { listener },
            IoBuf::default().into(),
            then,
            None,
            &taken_accept,
        )
        .unwrap_err();
    assert!(!taken_accept.get());
    assert!(!dropped.load(Ordering::Acquire));
    assert!(refused.error.to_string().contains("too many operations"));
    assert_eq!(
        sim.closed_sockets().len(),
        closed_before + 1,
        "freshly created accept socket must be closed on slab-full refusal"
    );
    drop(refused);
    assert!(dropped.load(Ordering::Acquire));
}

#[test]
fn rename_durable_routes_through_durable_sys_path_and_accounts_pending() {
    for h in [
        Harness::new(),
        Harness::with(Some(full_probe()), true, MAX_PIECE),
    ] {
        let dir = Path::new("scratch");
        let a = dir.join("a.part");
        let b = dir.join("target.bin");
        let c = dir.join("c.part");
        h.sim.put_file(&a, b"first");
        h.sim.put_file(&c, b"replacement");

        // Move into place when `b` does not exist.
        h.submit(
            Request::RenameDurable {
                from: a.clone(),
                to: b.clone(),
            },
            IoBuf::default(),
            raw_then(1),
        )
        .unwrap();
        assert_eq!(h.pending(), 1);
        assert!(h.one().raw.take().unwrap().is_ok());
        assert_eq!(h.pending(), 0);
        assert!(!h.sim.path_exists(&a));
        assert_eq!(h.sim.path_data(&b).as_deref(), Some(b"first".as_slice()));
        assert_eq!(h.sim.durable_renames(), 1);
        let log = h.sim.log();
        assert!(
            log.iter().any(|entry| entry.starts_with("rename_durable ")),
            "expected rename_durable log entry, got {log:?}"
        );
        assert!(
            !log.iter().any(|entry| entry.starts_with("rename ")),
            "rename_durable must not call plain Sys::rename, got {log:?}"
        );

        // Atomically replace existing destination `b`.
        h.submit(
            Request::RenameDurable {
                from: c.clone(),
                to: b.clone(),
            },
            IoBuf::default(),
            raw_then(2),
        )
        .unwrap();
        assert_eq!(h.pending(), 1);
        assert!(h.one().raw.take().unwrap().is_ok());
        assert_eq!(h.pending(), 0);
        assert!(!h.sim.path_exists(&c));
        assert_eq!(
            h.sim.path_data(&b).as_deref(),
            Some(b"replacement".as_slice())
        );
        assert_eq!(h.sim.durable_renames(), 2);

        // Missing source fails with NotFound without touching destination.
        h.submit(
            Request::RenameDurable {
                from: dir.join("missing.part"),
                to: b.clone(),
            },
            IoBuf::default(),
            raw_then(3),
        )
        .unwrap();
        assert_eq!(h.pending(), 1);
        let err = h.one().raw.take().unwrap().unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::NotFound);
        assert_eq!(h.pending(), 0);
        assert_eq!(
            h.sim.path_data(&b).as_deref(),
            Some(b"replacement".as_slice())
        );

        // Pool failure ends the operation with an error and clears pending.
        h.sim.fail_pool();
        h.submit(
            Request::RenameDurable {
                from: b.clone(),
                to: dir.join("other.bin"),
            },
            IoBuf::default(),
            raw_then(4),
        )
        .unwrap();
        assert_eq!(h.pending(), 1);
        assert!(h.one().raw.take().unwrap().is_err());
        assert_eq!(h.pending(), 0);
    }
}

#[test]
fn rename_durable_slab_full_refusal_hands_back_continuation_uncalled() {
    let sim = Arc::new(Sim::new());
    sim.set_probe(None);
    sim.hold(true);
    let engine =
        Engine::with_capacity(sim.clone(), &AsyncIoOptions::default(), MAX_PIECE, 1).unwrap();
    let file = sim.file(&content(32));

    // Occupy the only slab slot.
    let taken_first = Cell::new(false);
    engine
        .submit(
            Request::Read {
                file,
                offset: 0,
                piece: DEFAULT_PIECE,
            },
            IoBuf {
                bytes: vec![0; 16],
                filled: 0,
            }
            .into(),
            io_then(1),
            None,
            &taken_first,
        )
        .unwrap();
    assert!(taken_first.get());

    // A RenameDurable submission against a full slab is refused without calling or dropping `then`.
    let taken = Cell::new(false);
    let (then, dropped) = tracked_win_raw_then(2);
    let refused = engine
        .submit(
            Request::RenameDurable {
                from: Path::new("a").to_path_buf(),
                to: Path::new("b").to_path_buf(),
            },
            IoBuf::default().into(),
            then,
            None,
            &taken,
        )
        .unwrap_err();
    assert!(!taken.get());
    assert!(!dropped.load(Ordering::Acquire));
    assert!(refused.error.to_string().contains("too many operations"));
    drop(refused);
    assert!(dropped.load(Ordering::Acquire));
    assert_eq!(sim.durable_renames(), 0);
}

#[test]
fn dir_ops_create_dir_ok_exists_missing_parent_and_empty_path() {
    let h = Harness::new();
    h.sim.put_dir(Path::new("/root"));

    let run_create = |path: &Path| -> io::Result<()> {
        let out: Arc<Mutex<Option<io::Result<()>>>> = Arc::default();
        let store = out.clone();
        h.submit(
            Request::CreateDir {
                path: path.to_owned(),
            },
            IoBuf::default(),
            Then::Unit(Box::new(move |res| {
                *store.lock().unwrap() = Some(res);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: None,
                        owned: None,
                    },
                )
            })),
        )
        .unwrap();
        assert_eq!(h.front.pending(), 1);
        let frames = h.pull_n(10);
        assert_eq!(frames.len(), 1);
        assert_eq!(h.front.pending(), 0);
        out.lock().unwrap().take().unwrap()
    };

    run_create(Path::new("/root/sub")).unwrap();
    assert!(h.sim.dir_exists(Path::new("/root/sub")));

    let exists = run_create(Path::new("/root/sub")).unwrap_err();
    assert_eq!(exists.kind(), io::ErrorKind::AlreadyExists);

    let missing_parent = run_create(Path::new("/root/missing/child")).unwrap_err();
    assert_eq!(missing_parent.kind(), io::ErrorKind::NotFound);

    let empty = run_create(Path::new("")).unwrap_err();
    assert_eq!(empty.kind(), io::ErrorKind::NotFound);
}

#[test]
fn dir_ops_create_dir_all_nested_idempotent_symlink_file_conflict_and_empty_path() {
    let h = Harness::new();
    h.sim.put_dir(Path::new("/root"));
    h.sim.put_file(Path::new("/root/file.txt"), b"hello");
    h.sim.put_dir(Path::new("/root/target_dir"));
    h.sim
        .put_symlink(Path::new("/root/dir_link"), Path::new("/root/target_dir"));

    let run_create_all = |path: &Path| -> io::Result<()> {
        let out: Arc<Mutex<Option<io::Result<()>>>> = Arc::default();
        let store = out.clone();
        h.submit(
            Request::CreateDirAll {
                path: path.to_owned(),
            },
            IoBuf::default(),
            Then::Unit(Box::new(move |res| {
                *store.lock().unwrap() = Some(res);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: None,
                        owned: None,
                    },
                )
            })),
        )
        .unwrap();
        assert_eq!(h.front.pending(), 1);
        let frames = h.pull_n(10);
        assert_eq!(frames.len(), 1);
        assert_eq!(h.front.pending(), 0);
        out.lock().unwrap().take().unwrap()
    };

    run_create_all(Path::new("/root/a/b/c")).unwrap();
    assert!(h.sim.dir_exists(Path::new("/root/a/b/c")));

    // Idempotent on existing directory and symlink to directory.
    run_create_all(Path::new("/root/a/b/c")).unwrap();
    run_create_all(Path::new("/root/dir_link")).unwrap();

    // File conflict at target and at intermediate ancestor.
    let target_file = run_create_all(Path::new("/root/file.txt")).unwrap_err();
    assert_eq!(target_file.kind(), io::ErrorKind::AlreadyExists);

    let mid_file = run_create_all(Path::new("/root/file.txt/sub")).unwrap_err();
    assert_eq!(mid_file.kind(), io::ErrorKind::NotADirectory);

    // Empty path fails in completion with NotFound.
    let empty = run_create_all(Path::new("")).unwrap_err();
    assert_eq!(empty.kind(), io::ErrorKind::NotFound);
}

#[test]
fn dir_ops_list_empty_mixed_missing_file_and_empty_path() {
    use std::collections::HashMap;
    use std::ffi::OsString;

    let h = Harness::new();
    h.sim.put_dir(Path::new("/empty"));
    h.sim.put_dir(Path::new("/mixed/sub"));
    h.sim.put_file(Path::new("/mixed/a.txt"), b"data");
    h.sim
        .put_symlink(Path::new("/mixed/link"), Path::new("/mixed/a.txt"));

    let run_list = |path: &Path| -> io::Result<Vec<DirEntry>> {
        let out: Arc<Mutex<Option<io::Result<Vec<DirEntry>>>>> = Arc::default();
        let store = out.clone();
        h.submit(
            Request::ListDir {
                path: path.to_owned(),
            },
            IoBuf::default(),
            Then::DirList(Box::new(move |res| {
                *store.lock().unwrap() = Some(res);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: None,
                        owned: None,
                    },
                )
            })),
        )
        .unwrap();
        assert_eq!(h.front.pending(), 1);
        let frames = h.pull_n(10);
        assert_eq!(frames.len(), 1);
        assert_eq!(h.front.pending(), 0);
        out.lock().unwrap().take().unwrap()
    };

    assert!(run_list(Path::new("/empty")).unwrap().is_empty());

    let by_name: HashMap<OsString, DirEntryKind> = run_list(Path::new("/mixed"))
        .unwrap()
        .into_iter()
        .map(|e| (e.name, e.kind))
        .collect();
    assert_eq!(by_name.len(), 3);
    assert_eq!(
        by_name.get(&OsString::from("a.txt")),
        Some(&DirEntryKind::File)
    );
    assert_eq!(
        by_name.get(&OsString::from("sub")),
        Some(&DirEntryKind::Dir)
    );
    assert_eq!(
        by_name.get(&OsString::from("link")),
        Some(&DirEntryKind::Symlink)
    );

    let missing = run_list(Path::new("/missing")).unwrap_err();
    assert_eq!(missing.kind(), io::ErrorKind::NotFound);

    let not_dir = run_list(Path::new("/mixed/a.txt")).unwrap_err();
    assert_eq!(not_dir.kind(), io::ErrorKind::NotADirectory);

    let empty = run_list(Path::new("")).unwrap_err();
    assert_eq!(empty.kind(), io::ErrorKind::NotFound);
}

#[test]
fn dir_ops_refusals_and_pool_failure_keep_pending_exact_and_return_then_uncalled() {
    struct DropFlag(Arc<AtomicBool>);
    impl Drop for DropFlag {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    let h = Harness::new();
    let taken = Cell::new(false);

    // NUL byte in path refused at submit with continuation untouched and uncalled.
    for (req, is_list) in [
        (
            Request::ListDir {
                path: Path::new("bad\0dir").to_owned(),
            },
            true,
        ),
        (
            Request::CreateDir {
                path: Path::new("bad\0dir").to_owned(),
            },
            false,
        ),
        (
            Request::CreateDirAll {
                path: Path::new("bad\0dir").to_owned(),
            },
            false,
        ),
    ] {
        let dropped = Arc::new(AtomicBool::new(false));
        let flag = DropFlag(dropped.clone());
        let then = if is_list {
            Then::DirList(Box::new(move |_| {
                let _ = &flag;
                unreachable!("refused continuation must not run")
            }))
        } else {
            Then::Unit(Box::new(move |_| {
                let _ = &flag;
                unreachable!("refused continuation must not run")
            }))
        };
        let refused = h
            .engine
            .submit(req, IoBuf::default().into(), then, None, &taken)
            .unwrap_err();
        assert!(!taken.get());
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        drop(refused);
        assert!(dropped.load(Ordering::Acquire));
    }
    assert_eq!(h.front.pending(), 0);

    // Pool refusal delivers error in completion for `list` and leaves pending == 0.
    h.sim.fail_pool();
    let out: Arc<Mutex<Option<io::Result<Vec<DirEntry>>>>> = Arc::default();
    let store = out.clone();
    h.submit(
        Request::ListDir {
            path: Path::new("/any").to_owned(),
        },
        IoBuf::default(),
        Then::DirList(Box::new(move |res| {
            *store.lock().unwrap() = Some(res);
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    raw: None,
                    owned: None,
                },
            )
        })),
    )
    .unwrap();
    assert_eq!(h.front.pending(), 1);
    assert_eq!(h.pull_n(10).len(), 1);
    assert_eq!(h.front.pending(), 0);
    assert!(out.lock().unwrap().take().unwrap().is_err());
}

#[test]
fn vectored_send_completes_inline_and_overflow_with_short_writes_and_piece_clamping() {
    use crate::{INLINE_IO_SLICES, IoDoneVectored, OwnedSlice, VectoredBuf};
    use bytes::Bytes;

    struct VecDone(Option<IoDoneVectored>);
    impl Frame for VecDone {}

    let h = Harness::new();
    let sock = h.sim.sock();

    // Part 1: 3 inline slices with send_piece = 10 and scripted short writes crossing boundaries.
    let mut vbuf = VectoredBuf::new();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"012345")))
        .unwrap(); // 6
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"ABCDEFGHIJK")))
        .unwrap(); // 11
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"abcdefgh")))
        .unwrap(); // 8 (total 25)

    // First window is [6, 4] (clamped to 10); script short write of 8 -> crosses slice 0 into
    // slice 1 offset 2. Next window is [9, 1] (clamped to 10); script full 10 -> crosses into
    // slice 2 offset 1. Final window is [7]; finishes all 25 bytes.
    h.sim.script_send_cap(8);
    h.sim.script_send_cap(10);

    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::SendVectored { sock, piece: 10 },
            vbuf.into(),
            Then::Vectored(Box::new(|done| {
                FrameBox::new(FrameHeader::new(1), VecDone(Some(done)))
            })),
            None,
            &Cell::new(false),
        )
        .unwrap();

    let mut frames = Vec::new();
    for _ in 0..10 {
        h.front.reap(
            &*h.engine,
            &mut |f| frames.push(f),
            &mut |_| false,
            u64::MAX,
        );
        if !frames.is_empty() {
            break;
        }
    }
    assert_eq!(frames.len(), 1);
    let done = frames
        .pop()
        .unwrap()
        .downcast::<VecDone>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert_eq!(done.result.unwrap(), 25);
    assert_eq!(done.buf.len(), 3);
    assert_eq!(done.buf.total_bytes(), 25);
    assert_eq!(h.sim.sent(sock), b"012345ABCDEFGHIJKabcdefgh");
    assert_eq!(
        h.sim.vectored_windows(),
        vec![vec![6, 4], vec![9, 1], vec![7]]
    );
    assert_eq!(h.front.pending(), 0);

    // Part 2: overflow (> INLINE_IO_SLICES) with 12 slices in a single large window.
    let sock2 = h.sim.sock();
    let mut big = VectoredBuf::new();
    let mut expected = Vec::new();
    for i in 0..(INLINE_IO_SLICES + 4) {
        let piece = vec![b'a' + i as u8; 3];
        expected.extend_from_slice(&piece);
        big.push(OwnedSlice::from_bytes(Bytes::from(piece)))
            .unwrap();
    }
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::SendVectored {
                sock: sock2,
                piece: 1024,
            },
            big.into(),
            Then::Vectored(Box::new(|done| {
                FrameBox::new(FrameHeader::new(2), VecDone(Some(done)))
            })),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    assert_eq!(frames.len(), 1);
    let done = frames
        .pop()
        .unwrap()
        .downcast::<VecDone>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert_eq!(done.result.unwrap(), expected.len());
    assert_eq!(h.sim.sent(sock2), expected);

    // Part 3: 0-byte send ends with WriteZero.
    let sock3 = h.sim.sock();
    h.sim.script_send_cap(0);
    let mut one = VectoredBuf::new();
    one.push(OwnedSlice::from_bytes(Bytes::from_static(b"hello")))
        .unwrap();
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::SendVectored {
                sock: sock3,
                piece: 1024,
            },
            one.into(),
            Then::Vectored(Box::new(|done| {
                FrameBox::new(FrameHeader::new(3), VecDone(Some(done)))
            })),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let done = frames
        .pop()
        .unwrap()
        .downcast::<VecDone>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert_eq!(done.result.unwrap_err().kind(), io::ErrorKind::WriteZero);
    assert_eq!(done.buf.total_bytes(), 5);
}

#[test]
fn vectored_send_cancel_and_limit_passed_and_buf_leak_and_nodelay_and_io_frame() {
    use std::sync::atomic::AtomicUsize;

    use crate::{IoDoneVectored, IoFrame, IoMemory, OwnedSlice, VectoredBuf};
    use bytes::Bytes;

    struct FrameOutcome<O>(Option<O>);
    impl<O: Send + 'static> Frame for FrameOutcome<O> {}
    impl<O: Send + 'static> IoFrame<O> for FrameOutcome<O> {
        fn complete_io(&mut self, _header: &mut FrameHeader, outcome: O) {
            self.0 = Some(outcome);
        }
    }

    let h = Harness::new();

    // 1. Cancel in-flight vectored send via CancelIoEx (held packet) + IoFrame delivery.
    let sock = h.sim.sock();
    h.sim.hold(true);
    let mut vbuf = VectoredBuf::new();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"part1")))
        .unwrap();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"part2")))
        .unwrap();
    let frame = TypedFrame::new(FrameHeader::new(10), FrameOutcome::<IoDoneVectored>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    let id = h
        .engine
        .submit(
            Request::SendVectored { sock, piece: 4 },
            vbuf.into(),
            Then::vectored_frame(frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.engine.cancel(id);
    let mut frames = Vec::new();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    assert_eq!(frames.len(), 1);
    let done = frames
        .pop()
        .unwrap()
        .downcast::<FrameOutcome<IoDoneVectored>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    let err = done.result.unwrap_err();
    assert!(Cancelled::is(&err));
    assert_eq!(Cancelled::moved_of(&err), Some(0));
    assert_eq!(done.buf.total_bytes(), 10);

    // 2. LimitPassed between pieces reports exact bytes moved before deadline.
    let sock2 = h.sim.sock();
    h.sim.hold(true);
    let mut vbuf2 = VectoredBuf::new();
    vbuf2
        .push(OwnedSlice::from_bytes(Bytes::from_static(b"aaaa")))
        .unwrap();
    vbuf2
        .push(OwnedSlice::from_bytes(Bytes::from_static(b"bbbb")))
        .unwrap();
    let frame2 = TypedFrame::new(FrameHeader::new(11), FrameOutcome::<IoDoneVectored>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    let _id2 = h
        .engine
        .submit(
            Request::SendVectored {
                sock: sock2,
                piece: 4,
            },
            vbuf2.into(),
            Then::vectored_frame(frame2),
            Some(Duration::from_millis(50)),
            &Cell::new(false),
        )
        .unwrap();
    // Advance clock past deadline while piece 1 is held, then release piece 1 so piece 1 succeeds
    // (4 bytes moved) and piece 2 sees the expired deadline before submitting.
    h.sim.release();
    h.sim.advance(Duration::from_millis(100));
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    assert_eq!(frames.len(), 1);
    let done2 = frames
        .pop()
        .unwrap()
        .downcast::<FrameOutcome<IoDoneVectored>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    let err2 = done2.result.unwrap_err();
    assert!(LimitPassed::is(&err2));
    assert_eq!(LimitPassed::moved_of(&err2), Some(4));
    assert_eq!(done2.buf.total_bytes(), 8);

    // 3. recv + connect frame_with completions through Windows Engine.
    let sock3 = h.sim.sock();
    h.sim.feed(sock3, b"ping");
    let recv_frame = TypedFrame::new(FrameHeader::new(12), FrameOutcome::<IoDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::Recv { sock: sock3 },
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            Then::io_frame(recv_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let recv_done = frames
        .pop()
        .unwrap()
        .downcast::<FrameOutcome<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert_eq!(recv_done.result.unwrap(), 4);
    assert_eq!(&recv_done.buf.bytes[..recv_done.buf.filled], b"ping");

    let sock4 = h.sim.sock();
    let conn_frame = TypedFrame::new(FrameHeader::new(13), FrameOutcome::<io::Result<()>>(None));
    let addr: SocketAddr = "127.0.0.1:8080".parse().unwrap();
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::Connect {
                sock: sock4,
                to: addr,
            },
            IoBuf::default().into(),
            Then::unit_frame(conn_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let conn_done = frames
        .pop()
        .unwrap()
        .downcast::<FrameOutcome<io::Result<()>>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(conn_done.is_ok());

    // 4. set_tcp_nodelay records true/false and rejects unknown socket.
    assert_eq!(h.sim.tcp_nodelay(sock3), None);
    h.engine.set_tcp_nodelay(sock3, true).unwrap();
    assert_eq!(h.sim.tcp_nodelay(sock3), Some(true));
    h.engine.set_tcp_nodelay(sock3, false).unwrap();
    assert_eq!(h.sim.tcp_nodelay(sock3), Some(false));
    assert!(h.engine.set_tcp_nodelay(0xDEAD_BEEF, true).is_err());

    // 5. Buf::Vectored leak forgets backing IoMemory owners so the kernel never reads freed memory.
    struct LeakTrack {
        data: Vec<u8>,
        drops: Arc<AtomicUsize>,
    }
    impl Drop for LeakTrack {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
        }
    }
    // SAFETY: `Vec<u8>` heap allocation does not move or retag uniquely when moved.
    unsafe impl IoMemory for LeakTrack {
        fn as_mut_ptr(&mut self) -> *mut u8 {
            self.data.as_mut_ptr()
        }
        fn len(&self) -> usize {
            self.data.len()
        }
    }
    let drops = Arc::new(AtomicUsize::new(0));
    let mut leak_vbuf = VectoredBuf::new();
    leak_vbuf
        .push(OwnedSlice::from_io_memory(LeakTrack {
            data: vec![1, 2, 3, 4],
            drops: drops.clone(),
        }))
        .unwrap();
    let mut buf = Buf::Vectored(leak_vbuf);
    buf.leak();
    drop(buf);
    assert_eq!(
        drops.load(Ordering::Relaxed),
        0,
        "leaked VectoredBuf must not drop backing slice memory"
    );
    assert_eq!(h.front.pending(), 0);
}

#[test]
fn udp_send_recv_pktinfo_ecn_gso_gro_ctrunc_cancel_limit_and_io_frame() {
    use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
    use std::num::NonZeroU16;

    use super::sim::SimUdpDatagram;
    use crate::{
        EcnCodepoint, IoFrame, UdpGsoRejected, UdpRecvDone, UdpSendDone, UdpSendMeta,
        UdpSocketOptions,
    };

    struct UdpFrame<O>(Option<O>);
    impl<O: Send + 'static> Frame for UdpFrame<O> {}
    impl<O: Send + 'static> IoFrame<O> for UdpFrame<O> {
        fn complete_io(&mut self, _header: &mut FrameHeader, outcome: O) {
            self.0 = Some(outcome);
        }
    }

    let h = Harness::new();
    let bind: SocketAddr = "127.0.0.1:0".parse().unwrap();
    let (sock, caps) = h
        .engine
        .udp_socket_bind(bind, UdpSocketOptions::default())
        .unwrap();
    assert_eq!(caps.max_gso_segments, 64);
    assert!(caps.gro_supported);
    assert!(caps.pktinfo_supported);
    assert!(caps.ecn_supported);

    // 1. Send UDP with PKTINFO, ECN, and GSO stride via IoFrame.
    let peer: SocketAddr = "127.0.0.1:9000".parse().unwrap();
    let meta = UdpSendMeta {
        peer,
        local_ip: Some(IpAddr::V4(Ipv4Addr::LOCALHOST)),
        ecn: Some(EcnCodepoint::Ect0),
        gso_stride: NonZeroU16::new(1200),
    };
    let send_frame = TypedFrame::new(FrameHeader::new(1), UdpFrame::<UdpSendDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::SendUdp { sock, meta },
            IoBuf {
                bytes: vec![0xAB; 2400],
                filled: 2400,
            }
            .into(),
            Then::udp_send_frame(send_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    let mut frames = Vec::new();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let done = frames
        .pop()
        .unwrap()
        .downcast::<UdpFrame<UdpSendDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert_eq!(done.result.unwrap(), 2400);
    let sent = h.sim.udp_sent(sock);
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].peer, peer);
    assert_eq!(sent[0].local_ip, Some(IpAddr::V4(Ipv4Addr::LOCALHOST)));
    assert_eq!(sent[0].ecn, Some(EcnCodepoint::Ect0));
    assert_eq!(sent[0].gso_stride, Some(1200));

    // 2. Kernel GSO rejection maps to UdpGsoRejected.
    h.sim.reject_next_gso();
    let gso_frame = TypedFrame::new(FrameHeader::new(2), UdpFrame::<UdpSendDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::SendUdp { sock, meta },
            IoBuf {
                bytes: vec![0xCD; 2400],
                filled: 2400,
            }
            .into(),
            Then::udp_send_frame(gso_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let gso_done = frames
        .pop()
        .unwrap()
        .downcast::<UdpFrame<UdpSendDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    let gso_err = gso_done.result.unwrap_err();
    assert!(
        UdpGsoRejected::is(&gso_err),
        "expected UdpGsoRejected, got {gso_err:?}"
    );

    // 3. Receive coalesced GRO datagram with IPv6 PKTINFO and ECN via IoFrame.
    let v6_peer: SocketAddr = "[::1]:4433".parse().unwrap();
    h.sim.feed_udp(
        sock,
        SimUdpDatagram {
            data: vec![0x55; 2400],
            peer: v6_peer,
            local_ip: Some(IpAddr::V6(Ipv6Addr::LOCALHOST)),
            ecn: Some(EcnCodepoint::Ce),
            gro_stride: Some(1200),
            ctrunc: false,
        },
    );
    let recv_frame = TypedFrame::new(FrameHeader::new(3), UdpFrame::<UdpRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::RecvUdp { sock },
            IoBuf {
                bytes: vec![0u8; 4096],
                filled: 0,
            }
            .into(),
            Then::udp_recv_frame(recv_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let recv_done = frames
        .pop()
        .unwrap()
        .downcast::<UdpFrame<UdpRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    let rmeta = recv_done.result.unwrap();
    assert_eq!(rmeta.peer, v6_peer);
    assert_eq!(rmeta.local_ip, Some(IpAddr::V6(Ipv6Addr::LOCALHOST)));
    assert_eq!(rmeta.ecn, Some(EcnCodepoint::Ce));
    assert_eq!(rmeta.gro_stride, 1200);
    assert_eq!(rmeta.bytes_received, 2400);
    assert_eq!(recv_done.buf.filled, 2400);

    // 4. MSG_CTRUNC fails closed.
    h.sim.feed_udp(
        sock,
        SimUdpDatagram {
            data: b"trunc".to_vec(),
            peer,
            local_ip: None,
            ecn: None,
            gro_stride: None,
            ctrunc: true,
        },
    );
    let ctrunc_frame = TypedFrame::new(FrameHeader::new(4), UdpFrame::<UdpRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::RecvUdp { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::udp_recv_frame(ctrunc_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let ctrunc_done = frames
        .pop()
        .unwrap()
        .downcast::<UdpFrame<UdpRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(
        ctrunc_done
            .result
            .unwrap_err()
            .to_string()
            .contains("MSG_CTRUNC")
    );

    // 5. Cancel and LimitPassed on recv_udp_frame.
    h.sim.hold(true);
    h.sim.feed_udp(
        sock,
        SimUdpDatagram {
            data: b"late".to_vec(),
            peer,
            local_ip: None,
            ecn: None,
            gro_stride: None,
            ctrunc: false,
        },
    );
    let cancel_frame = TypedFrame::new(FrameHeader::new(5), UdpFrame::<UdpRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    let id = h
        .engine
        .submit(
            Request::RecvUdp { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::udp_recv_frame(cancel_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.engine.cancel(id);
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let cancelled = frames
        .pop()
        .unwrap()
        .downcast::<UdpFrame<UdpRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(Cancelled::is(&cancelled.result.unwrap_err()));

    h.sim.feed_udp(
        sock,
        SimUdpDatagram {
            data: b"timeout".to_vec(),
            peer,
            local_ip: None,
            ecn: None,
            gro_stride: None,
            ctrunc: false,
        },
    );
    let lim_frame = TypedFrame::new(FrameHeader::new(6), UdpFrame::<UdpRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    let _id2 = h
        .engine
        .submit(
            Request::RecvUdp { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::udp_recv_frame(lim_frame),
            Some(Duration::from_millis(10)),
            &Cell::new(false),
        )
        .unwrap();
    h.sim.advance(Duration::from_millis(50));
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let timed_out = frames
        .pop()
        .unwrap()
        .downcast::<UdpFrame<UdpRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(LimitPassed::is(&timed_out.result.unwrap_err()));
    assert_eq!(h.front.pending(), 0);
}

#[test]
fn ktls_recv_control_demux_eof_ctrunc_missing_cmsg_cancel_limit_and_send_control() {
    use super::super::{IoFrame, TlsRecordType, TlsRecvDone};
    use super::sim::SimTlsRecord;

    struct TlsFrame<O: Send + 'static>(Option<O>);
    impl<O: Send + 'static> Frame for TlsFrame<O> {}
    impl<O: Send + 'static> IoFrame<O> for TlsFrame<O> {
        fn complete_io(&mut self, _header: &mut FrameHeader, outcome: O) {
            self.0 = Some(outcome);
        }
    }

    let h = Harness::new();
    let sock = h.sim.sock();
    let mut frames = Vec::new();

    // 1. RecvTls APPLICATION_DATA (23), HANDSHAKE (22), ALERT (21), and clean EOF.
    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: b"app-payload".to_vec(),
            record_type: Some(TlsRecordType::APPLICATION_DATA),
            ctrunc: false,
        },
    );
    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: vec![4, 0, 0, 1, 9],
            record_type: Some(TlsRecordType::HANDSHAKE),
            ctrunc: false,
        },
    );
    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: vec![1, 0],
            record_type: Some(TlsRecordType::ALERT),
            ctrunc: false,
        },
    );
    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: Vec::new(),
            record_type: None,
            ctrunc: false,
        },
    );

    // First via closure (Then::TlsRecv).
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    let captured = Arc::new(Mutex::new(None));
    let cap_clone = captured.clone();
    h.engine
        .submit(
            Request::RecvTls { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::TlsRecv(Box::new(move |done| {
                *cap_clone.lock().unwrap() = Some(done);
                FrameBox::new(FrameHeader::new(1), TlsFrame::<TlsRecvDone>(None))
            })),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    frames.clear();
    let app = captured.lock().unwrap().take().unwrap();
    assert_eq!(app.result.unwrap(), (11, TlsRecordType::APPLICATION_DATA));
    assert_eq!(app.buf.filled, 11);
    assert_eq!(&app.buf.bytes[..11], b"app-payload");

    // Next three via zero-alloc Then::tls_recv_frame.
    for (tag, expected_len, expected_ty, expected_bytes) in [
        (
            2u64,
            5usize,
            TlsRecordType::HANDSHAKE,
            &b"\x04\x00\x00\x01\x09"[..],
        ),
        (3u64, 2usize, TlsRecordType::ALERT, &b"\x01\x00"[..]),
        (4u64, 0usize, TlsRecordType::APPLICATION_DATA, &b""[..]),
    ] {
        let frame = TypedFrame::new(FrameHeader::new(tag), TlsFrame::<TlsRecvDone>(None));
        h.front.pending.fetch_add(1, Ordering::AcqRel);
        h.engine
            .submit(
                Request::RecvTls { sock },
                IoBuf {
                    bytes: vec![0u8; 64],
                    filled: 0,
                }
                .into(),
                Then::tls_recv_frame(frame),
                None,
                &Cell::new(false),
            )
            .unwrap();
        h.front.reap(
            &*h.engine,
            &mut |f| frames.push(f),
            &mut |_| false,
            u64::MAX,
        );
        let done = frames
            .pop()
            .unwrap()
            .downcast::<TlsFrame<TlsRecvDone>>()
            .unwrap()
            .into_inner()
            .1
            .0
            .unwrap();
        assert_eq!(done.result.unwrap(), (expected_len, expected_ty));
        assert_eq!(done.buf.filled, expected_len);
        assert_eq!(&done.buf.bytes[..expected_len], expected_bytes);
    }

    // 2. MSG_CTRUNC fails closed.
    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: b"trunc".to_vec(),
            record_type: Some(TlsRecordType::APPLICATION_DATA),
            ctrunc: true,
        },
    );
    let ctrunc_frame = TypedFrame::new(FrameHeader::new(5), TlsFrame::<TlsRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::RecvTls { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::tls_recv_frame(ctrunc_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let ctrunc_done = frames
        .pop()
        .unwrap()
        .downcast::<TlsFrame<TlsRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(
        ctrunc_done
            .result
            .unwrap_err()
            .to_string()
            .contains("MSG_CTRUNC")
    );

    // 3. Missing TLS_GET_RECORD_TYPE on non-EOF fails closed with InvalidData.
    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: b"no-cmsg".to_vec(),
            record_type: None,
            ctrunc: false,
        },
    );
    let missing_frame = TypedFrame::new(FrameHeader::new(6), TlsFrame::<TlsRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::RecvTls { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::tls_recv_frame(missing_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let missing_done = frames
        .pop()
        .unwrap()
        .downcast::<TlsFrame<TlsRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert_eq!(
        missing_done.result.unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );

    // 4. SendTlsControl (ALERT close_notify [1, 0]) via Then::io_frame.
    let send_frame = TypedFrame::new(FrameHeader::new(7), TlsFrame::<IoDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    h.engine
        .submit(
            Request::SendTlsControl {
                sock,
                record_type: TlsRecordType::ALERT,
            },
            IoBuf {
                bytes: vec![1, 0],
                filled: 2,
            }
            .into(),
            Then::io_frame(send_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let send_done = frames
        .pop()
        .unwrap()
        .downcast::<TlsFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert_eq!(send_done.result.unwrap(), 2);
    assert_eq!(
        h.sim.tls_control_sent(sock),
        vec![(TlsRecordType::ALERT, vec![1, 0])]
    );

    // 5. Cancel and LimitPassed on RecvTls.
    h.sim.hold(true);
    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: b"late".to_vec(),
            record_type: Some(TlsRecordType::APPLICATION_DATA),
            ctrunc: false,
        },
    );
    let cancel_frame = TypedFrame::new(FrameHeader::new(8), TlsFrame::<TlsRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    let id = h
        .engine
        .submit(
            Request::RecvTls { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::tls_recv_frame(cancel_frame),
            None,
            &Cell::new(false),
        )
        .unwrap();
    h.engine.cancel(id);
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let cancelled = frames
        .pop()
        .unwrap()
        .downcast::<TlsFrame<TlsRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(Cancelled::is(&cancelled.result.unwrap_err()));

    h.sim.feed_tls(
        sock,
        SimTlsRecord {
            data: b"timeout".to_vec(),
            record_type: Some(TlsRecordType::APPLICATION_DATA),
            ctrunc: false,
        },
    );
    let lim_frame = TypedFrame::new(FrameHeader::new(9), TlsFrame::<TlsRecvDone>(None));
    h.front.pending.fetch_add(1, Ordering::AcqRel);
    let _id2 = h
        .engine
        .submit(
            Request::RecvTls { sock },
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            }
            .into(),
            Then::tls_recv_frame(lim_frame),
            Some(Duration::from_millis(10)),
            &Cell::new(false),
        )
        .unwrap();
    h.sim.advance(Duration::from_millis(50));
    h.front.reap(
        &*h.engine,
        &mut |f| frames.push(f),
        &mut |_| false,
        u64::MAX,
    );
    let timed_out = frames
        .pop()
        .unwrap()
        .downcast::<TlsFrame<TlsRecvDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(LimitPassed::is(&timed_out.result.unwrap_err()));
    assert_eq!(h.front.pending(), 0);
}

#[test]
fn win_udp_cmsg_unmaps_ipv4_mapped_ipv6_to_ip_pktinfo_and_ip_ecn() {
    use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

    use super::super::udp::UDP_CMSG_WORDS;
    use super::super::{EcnCodepoint, UdpSendMeta};
    use super::sys::{
        WIN_IP_ECN, WIN_IP_PKTINFO, WIN_IPPROTO_IP, WIN_IPPROTO_IPV6, WIN_IPV6_ECN,
        WIN_IPV6_PKTINFO, WsaCmsgHdr, encode_win_udp_send_cmsg,
    };

    let collect_win_cmsgs = |meta: &UdpSendMeta| -> Vec<(i32, i32)> {
        let mut buf = [0u64; UDP_CMSG_WORDS];
        let total = encode_win_udp_send_cmsg(&mut buf, meta) as usize;
        let align = size_of::<usize>();
        let hdr_len = (size_of::<WsaCmsgHdr>() + align - 1) & !(align - 1);
        let base = buf.as_ptr().cast::<u8>();
        let mut off = 0usize;
        let mut out = Vec::new();
        while off + hdr_len <= total {
            // SAFETY: `off + size_of::<WsaCmsgHdr>() <= total <= UDP_CMSG_BYTES`.
            let chdr = unsafe { std::ptr::read_unaligned(base.add(off).cast::<WsaCmsgHdr>()) };
            out.push((chdr.cmsg_level, chdr.cmsg_type));
            if chdr.cmsg_level == WIN_IPPROTO_IP && chdr.cmsg_type == WIN_IP_PKTINFO {
                let mut octets = [0u8; 4];
                // SAFETY: `WIN_IP_PKTINFO` payload starts with 4-byte IPv4 address.
                unsafe {
                    std::ptr::copy_nonoverlapping(base.add(off + hdr_len), octets.as_mut_ptr(), 4);
                }
                assert_eq!(octets, Ipv4Addr::LOCALHOST.octets());
            }
            off += (chdr.cmsg_len + align - 1) & !(align - 1);
        }
        out
    };

    let mapped_ip = IpAddr::V6(Ipv4Addr::LOCALHOST.to_ipv6_mapped());
    let mapped_peer = SocketAddr::new(mapped_ip, 5555);
    assert_eq!(
        collect_win_cmsgs(&UdpSendMeta {
            peer: mapped_peer,
            local_ip: Some(mapped_ip),
            ecn: Some(EcnCodepoint::Ect0),
            gso_stride: None,
        }),
        vec![
            (WIN_IPPROTO_IP, WIN_IP_PKTINFO),
            (WIN_IPPROTO_IP, WIN_IP_ECN),
        ]
    );
    assert_eq!(
        collect_win_cmsgs(&UdpSendMeta {
            peer: mapped_peer,
            local_ip: None,
            ecn: Some(EcnCodepoint::Ce),
            gso_stride: None,
        }),
        vec![(WIN_IPPROTO_IP, WIN_IP_ECN)]
    );
    assert_eq!(
        collect_win_cmsgs(&UdpSendMeta {
            peer: SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 5555),
            local_ip: Some(IpAddr::V6(Ipv6Addr::LOCALHOST)),
            ecn: Some(EcnCodepoint::Ect1),
            gso_stride: None,
        }),
        vec![
            (WIN_IPPROTO_IPV6, WIN_IPV6_PKTINFO),
            (WIN_IPPROTO_IPV6, WIN_IPV6_ECN),
        ]
    );
}

#[test]
fn win_engine_rejects_max_rings_above_8bit_limit_and_honors_configured_ring_bounds() {
    use super::WIN_MAX_RINGS;

    let sim = Arc::new(Sim::new());
    let over = AsyncIoOptions {
        max_rings: WIN_MAX_RINGS + 1,
        ..AsyncIoOptions::default()
    };
    let err = Engine::new(sim.clone(), &over, MAX_PIECE)
        .err()
        .expect("max_rings > 256 must fail on Windows engine");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    let msg = err.to_string();
    assert!(
        msg.contains("max_rings"),
        "error {msg:?} must name max_rings"
    );
    assert!(
        msg.contains(&(WIN_MAX_RINGS + 1).to_string()),
        "error {msg:?} must include rejected value"
    );
    assert!(
        msg.contains(&WIN_MAX_RINGS.to_string()),
        "error {msg:?} must include limit {WIN_MAX_RINGS}"
    );

    let custom = AsyncIoOptions {
        ring_entries: 32,
        max_rings: 2,
        max_ops_per_slab: 64,
        slab_min_chunk: 64,
        slab_max_chunk: 64,
        iocp_batch: 128,
        ioring_flush_entries: 8,
        ..AsyncIoOptions::default()
    };
    let engine = Engine::new(sim, &custom, MAX_PIECE).expect("valid custom win options");
    assert_eq!(engine.rings.len(), 2);
    assert_eq!(engine.ring_entries, 32);
    assert_eq!(engine.iocp_batch, 128);
    assert_eq!(engine.ioring_flush_entries, 8);
}
