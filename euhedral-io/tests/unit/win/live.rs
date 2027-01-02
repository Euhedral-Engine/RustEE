//! The engine on a real Windows: files opened for overlapped I/O, loopback sockets, open and
//! rename on the pool. Every test runs twice: with IoRing where the OS has it, and forced onto
//! the completion port. Compiled and run on Windows only.

// Test fixtures: blocking files and sockets (the peers), outside any lattice.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream, UdpSocket};
use std::os::windows::fs::OpenOptionsExt;
use std::os::windows::io::{AsRawHandle, AsRawSocket};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameHeader};
use euhedral_core::generics::LatticeSource;

use super::real::RealSys;
use super::sys::Sys;
use crate::Continuation;
use crate::{
    AsyncIo, AsyncIoOptions, Create, DirEntry, DirEntryKind, IoBackend, IoBuf, IoDone, IoDoneOwned,
    IoThen, OpenSpec, OwnedFile, OwnedSock,
};

const FILE_FLAG_OVERLAPPED: u32 = 0x4000_0000;

/// A completion frame: carries what the operation ended with.
struct Done {
    done: Option<IoDone>,
    raw: Option<std::io::Result<()>>,
}

impl Frame for Done {}

fn then(tag: u64) -> IoThen {
    Box::new(move |done| {
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: Some(done),
                raw: None,
            },
        )
    })
}

fn unit_then(tag: u64) -> Continuation<std::io::Result<()>> {
    Box::new(move |result| {
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: None,
                raw: Some(result),
            },
        )
    })
}

/// What the engine should use on this machine: file reads and writes through a ring.
fn expected_ring_use(windows_ioring: bool) -> (bool, bool) {
    let Some(probe) = RealSys::new()
        .ring_probe()
        .filter(|p| windows_ioring && !p.emulated)
    else {
        return (false, false);
    };
    (
        probe.read,
        probe.write && probe.version >= super::sys::IORING_VERSION_3,
    )
}

/// Runs a test body with IoRing (where the OS has it) and then forced onto the port.
fn both(body: impl Fn(&Arc<AsyncIo>)) {
    for windows_ioring in [true, false] {
        let io = AsyncIo::open_with_options(AsyncIoOptions {
            windows_ioring,
            positional_io: false,
            ..AsyncIoOptions::default()
        })
        .unwrap();
        let ring = expected_ring_use(windows_ioring);
        assert_eq!(io.engine.transport().ring_use(), ring);
        let expected_backend = if ring == (true, true) {
            IoBackend::IoRing
        } else {
            IoBackend::Iocp
        };
        assert_eq!(io.backend(), expected_backend);
        body(&io);
        assert_eq!(io.pending(), 0, "windows_ioring = {windows_ioring}");
    }
}

/// Polls as a worker does until `count` completions came out (10 s at most).
fn poll(io: &AsyncIo, count: usize) -> Vec<Done> {
    let mut out = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(10);
    while out.len() < count {
        assert!(Instant::now() < deadline, "the operations did not complete");
        io.reap();
        io.pull(
            &mut |frame| out.push(frame.downcast::<Done>().expect("a Done frame")),
            &mut |_| false,
            u64::MAX,
        );
    }
    out.sort_by_key(|done| done.header().id_hash());
    out.into_iter().map(|done| done.into_inner().1).collect()
}

fn one(io: &AsyncIo) -> Done {
    poll(io, 1).pop().unwrap()
}

fn content(len: usize, seed: u64) -> Vec<u8> {
    let mut state = seed | 1;
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect()
}

fn buf(len: usize) -> IoBuf {
    IoBuf {
        bytes: vec![0; len],
        filled: 0,
    }
}

/// A scratch path: `TEST_TMPDIR`, or beside the test binary, under `target/`.
fn scratch(name: &str) -> PathBuf {
    let dir = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("the test binary's path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("a target directory")
            .join("euhedral-graph-scratch")
    });
    dir.join(format!(
        "{name}-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ))
}

/// A file of `content` opened for overlapped I/O.
fn overlapped_file(name: &str, content: &[u8]) -> (PathBuf, std::fs::File) {
    let path = scratch(name);
    std::fs::write(&path, content).unwrap();
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .custom_flags(FILE_FLAG_OVERLAPPED)
        .open(&path)
        .unwrap();
    (path, file)
}

/// Prints what this machine offers, so a CI log says which engine the default run exercised.
#[test]
fn the_machines_ring_is_reported() {
    let probe = RealSys::new().ring_probe();
    eprintln!("IoRing on this machine: {probe:?}");
}

#[test]
fn backend_reports_expected_windows_engine() {
    let default_io = AsyncIo::open().unwrap();
    let expected = if expected_ring_use(true) == (true, true) {
        IoBackend::IoRing
    } else {
        IoBackend::Iocp
    };
    assert_eq!(default_io.backend(), expected);

    let iocp_io = AsyncIo::open_with_options(AsyncIoOptions {
        windows_ioring: false,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    assert_eq!(iocp_io.backend(), IoBackend::Iocp);
}

#[test]
fn a_file_read_in_several_pieces_and_a_tail_that_ends_inside() {
    both(|io| {
        let data = content(3 * 256 * 1024 + 4321, 3);
        let (path, file) = overlapped_file("pieces", &data);
        io.read(file.as_raw_handle(), 0, buf(data.len()), then(1))
            .unwrap();
        io.read(file.as_raw_handle(), 100, buf(data.len()), then(2))
            .unwrap();
        let done = poll(io, 2);
        let a = done[0].done.as_ref().unwrap();
        assert_eq!(a.result.as_ref().unwrap(), &data.len());
        assert_eq!(a.buf.bytes, data);
        let b = done[1].done.as_ref().unwrap();
        assert_eq!(b.result.as_ref().unwrap(), &(data.len() - 100));
        assert_eq!(&b.buf.bytes[..b.buf.filled], &data[100..]);
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

/// Reads into memory the caller owns: cut into pieces, short at the end of the file, and
/// returned on failure.
#[test]
fn a_read_into_owned_memory_lands_in_place_and_returns_the_memory() {
    both(|io| {
        let data = content(3 * 256 * 1024 + 4321, 4);
        let (path, file) = overlapped_file("owned", &data);
        let landed = Arc::new(Mutex::new(Vec::<(u64, IoDoneOwned<Vec<u8>>)>::new()));
        let read = |offset: u64, len: usize, tag: u64| {
            let landed = landed.clone();
            io.read_into(
                file.as_raw_handle(),
                offset,
                vec![0xAA; len],
                Box::new(move |done| {
                    landed.lock().unwrap().push((tag, done));
                    FrameBox::new(
                        FrameHeader::new(tag),
                        Done {
                            done: None,
                            raw: None,
                        },
                    )
                }),
            )
            .unwrap();
        };
        read(0, data.len(), 1);
        read(100, data.len(), 2);
        read(1 << 30, 64, 3);
        poll(io, 3);
        let mut landed = std::mem::take(&mut *landed.lock().unwrap());
        landed.sort_by_key(|(tag, _)| *tag);
        let [(_, whole), (_, tail), (_, past)] = &mut landed[..] else {
            panic!("three reads ended");
        };
        assert_eq!(whole.result.as_ref().unwrap(), &data.len());
        assert_eq!(whole.buf.as_deref(), Some(&data[..]));
        assert_eq!(tail.result.as_ref().unwrap(), &(data.len() - 100));
        assert_eq!(
            &tail.buf.as_ref().unwrap()[..data.len() - 100],
            &data[100..]
        );
        assert_eq!(
            past.result.as_ref().unwrap_err().kind(),
            std::io::ErrorKind::UnexpectedEof
        );
        assert_eq!(past.buf.as_deref(), Some(&[0xAA; 64][..]));
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn a_read_past_the_end_of_the_file_fails_with_unexpected_eof() {
    both(|io| {
        let (path, file) = overlapped_file("eof", &[0; 100]);
        io.read(file.as_raw_handle(), 8192, buf(4096), then(1))
            .unwrap();
        let error = one(io).done.unwrap().result.unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::UnexpectedEof, "{error}");
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn a_write_lands_at_its_offset_in_pieces() {
    both(|io| {
        let (path, file) = overlapped_file("write", &[7; 16]);
        let data = content(2 * 256 * 1024 + 11, 5);
        let write = IoBuf {
            bytes: data.clone(),
            filled: data.len(),
        };
        io.write(file.as_raw_handle(), 16, write, then(1)).unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), data.len());
        drop(file);
        let on_disk = std::fs::read(&path).unwrap();
        assert_eq!(&on_disk[..16], &[7; 16]);
        assert_eq!(&on_disk[16..], &data[..]);
        std::fs::remove_file(path).unwrap();
    });
}

/// Writes from memory the caller owns: cut into pieces at a non-zero offset, returning the
/// memory intact on completion, and refusing an empty region without starting anything.
#[test]
fn a_write_from_owned_memory_lands_at_its_offset_in_pieces_and_returns_the_memory() {
    both(|io| {
        let (path, file) = overlapped_file("write-owned", &[7; 16]);
        let data = content(2 * 256 * 1024 + 11, 6);
        let landed = Arc::new(Mutex::new(None::<IoDoneOwned<Vec<u8>>>));
        let slot = landed.clone();
        io.write_from(
            file.as_raw_handle(),
            16,
            data.clone(),
            Box::new(move |done| {
                *slot.lock().unwrap() = Some(done);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: None,
                    },
                )
            }),
        )
        .unwrap();
        poll(io, 1);
        let done = landed.lock().unwrap().take().expect("write_from ended");
        assert_eq!(done.result.unwrap(), data.len());
        assert_eq!(done.filled, data.len());
        assert_eq!(done.buf.as_deref(), Some(&data[..]));

        let refused = io
            .write_from(
                file.as_raw_handle(),
                0,
                Vec::<u8>::new(),
                Box::new(|_| unreachable!("empty write_from is refused")),
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), std::io::ErrorKind::InvalidInput);
        assert!(refused.buf.is_empty());

        drop(file);
        let on_disk = std::fs::read(&path).unwrap();
        assert_eq!(&on_disk[..16], &[7; 16]);
        assert_eq!(&on_disk[16..], &data[..]);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn a_handle_opened_without_overlapped_io_is_refused() {
    both(|io| {
        let path = scratch("sync");
        std::fs::write(&path, [1; 10]).unwrap();
        let file = std::fs::File::open(&path).unwrap();
        let refused = io
            .read(file.as_raw_handle(), 0, buf(10), then(1))
            .unwrap_err();
        assert_eq!(refused.error.kind(), std::io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.bytes.len(), 10);
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn file_len_gives_the_size_of_an_open_file() {
    both(|io| {
        let (path, file) = overlapped_file("sized", &content(12345, 7));
        let slot: Arc<Mutex<Option<std::io::Result<u64>>>> = Arc::default();
        let put = slot.clone();
        io.file_len(
            file.as_raw_handle(),
            Box::new(move |result| {
                *put.lock().unwrap() = Some(result);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: Some(Ok(())),
                    },
                )
            }),
        )
        .unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        assert_eq!(slot.lock().unwrap().take().unwrap().unwrap(), 12345);
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn open_write_and_rename_make_an_atomic_save() {
    both(|io| {
        let target = scratch("saved");
        let temp = scratch("saved.tmp");
        std::fs::write(&target, b"old").unwrap();
        let opened: Arc<Mutex<Option<std::io::Result<OwnedFile>>>> = Arc::default();
        let slot = opened.clone();
        let spec = OpenSpec {
            read: false,
            write: true,
            create: Create::Truncate,
            ..OpenSpec::default()
        };
        io.open_path(
            &temp,
            spec,
            Box::new(move |result| {
                *slot.lock().unwrap() = Some(result);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: Some(Ok(())),
                    },
                )
            }),
        )
        .unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        let file = opened.lock().unwrap().take().unwrap().unwrap();
        let write = IoBuf {
            bytes: b"new contents".to_vec(),
            filled: 12,
        };
        io.write(file.as_raw_handle(), 0, write, then(2)).unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), 12);
        drop(file);
        io.rename(&temp, &target, unit_then(3)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        assert_eq!(std::fs::read(&target).unwrap(), b"new contents");
        assert!(!temp.exists());
        std::fs::remove_file(target).unwrap();

        // A missing file is an error, not a hang.
        let missing = scratch("missing");
        io.open_path(
            &missing,
            OpenSpec::default(),
            Box::new(|result: std::io::Result<OwnedFile>| {
                FrameBox::new(
                    FrameHeader::new(4),
                    Done {
                        done: None,
                        raw: Some(result.map(|_| ())),
                    },
                )
            }),
        )
        .unwrap();
        let error = one(io).raw.unwrap().unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::NotFound);
    });
}

#[test]
fn sync_data_and_sync_all_flush_open_file_and_fail_on_invalid_handle() {
    both(|io| {
        let (path, file) = overlapped_file("sync-live", b"initial");
        let payload = b"flushed payload".to_vec();
        io.write(
            file.as_raw_handle(),
            0,
            IoBuf {
                filled: payload.len(),
                bytes: payload.clone(),
            },
            then(1),
        )
        .unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), payload.len());

        io.sync_data(file.as_raw_handle(), unit_then(2)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());

        io.sync_all(file.as_raw_handle(), unit_then(3)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());

        // Null handle is never a valid file handle: fails in completion with ERROR_INVALID_HANDLE (6).
        let bad_handle = std::ptr::null_mut();
        io.sync_data(bad_handle, unit_then(4)).unwrap();
        assert_eq!(one(io).raw.unwrap().unwrap_err().raw_os_error(), Some(6));

        io.sync_all(bad_handle, unit_then(5)).unwrap();
        assert_eq!(one(io).raw.unwrap().unwrap_err().raw_os_error(), Some(6));

        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn truncate_shrinks_grows_zeroes_and_fails_on_bad_or_readonly_handle() {
    both(|io| {
        let (path, file) = overlapped_file("trunc-live", b"0123456789abcdef");

        // Shrink.
        io.truncate(file.as_raw_handle(), 5, unit_then(1)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        assert_eq!(std::fs::read(&path).unwrap(), b"01234");

        // Grow: zero-extended.
        io.truncate(file.as_raw_handle(), 12, unit_then(2)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        let mut expected = b"01234".to_vec();
        expected.resize(12, 0);
        assert_eq!(std::fs::read(&path).unwrap(), expected);

        // Truncate to zero.
        io.truncate(file.as_raw_handle(), 0, unit_then(3)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        assert!(std::fs::read(&path).unwrap().is_empty());

        // Invalid handle fails in completion with ERROR_INVALID_HANDLE (6).
        io.truncate(std::ptr::null_mut(), 0, unit_then(4)).unwrap();
        assert_eq!(one(io).raw.unwrap().unwrap_err().raw_os_error(), Some(6));

        // Read-only handle fails in completion with ERROR_ACCESS_DENIED (5).
        let readonly = std::fs::File::open(&path).unwrap();
        io.truncate(readonly.as_raw_handle(), 4, unit_then(5))
            .unwrap();
        assert_eq!(one(io).raw.unwrap().unwrap_err().raw_os_error(), Some(5));

        drop(readonly);
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn unlink_removes_file_and_fails_on_missing_path_or_directory() {
    both(|io| {
        let path = scratch("unlink-live");
        std::fs::write(&path, b"remove me").unwrap();

        io.unlink(&path, unit_then(1)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        assert_eq!(
            std::fs::metadata(&path).unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );

        // Missing file completes with NotFound (ERROR_FILE_NOT_FOUND = 2).
        io.unlink(&path, unit_then(2)).unwrap();
        let err = one(io).raw.unwrap().unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::NotFound);

        // Directory fails in completion and remains intact.
        let dir = path.with_extension("dir");
        std::fs::create_dir(&dir).unwrap();
        io.unlink(&dir, unit_then(3)).unwrap();
        assert!(one(io).raw.unwrap().is_err());
        assert!(dir.is_dir());
        std::fs::remove_dir(&dir).unwrap();
    });
}

fn loopback_pair() -> (TcpStream, TcpStream) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (server, _) = listener.accept().unwrap();
    (client, server)
}

#[test]
fn a_send_and_a_receive_over_loopback() {
    both(|io| {
        let (client, mut server) = loopback_pair();
        let data = content(300_000, 9);
        let send = IoBuf {
            bytes: data.clone(),
            filled: data.len(),
        };
        io.send(client.as_raw_socket(), send, then(1)).unwrap();
        // Drain the peer as the send proceeds.
        let mut got = Vec::new();
        let mut chunk = vec![0u8; 64 * 1024];
        let mut sent = false;
        let deadline = Instant::now() + Duration::from_secs(10);
        while got.len() < data.len() {
            assert!(Instant::now() < deadline, "the send did not finish");
            io.reap();
            io.pull(
                &mut |frame| {
                    let done = frame.downcast::<Done>().unwrap().into_inner().1;
                    assert_eq!(done.done.unwrap().result.unwrap(), data.len());
                    sent = true;
                },
                &mut |_| false,
                u64::MAX,
            );
            server.set_nonblocking(true).unwrap();
            match server.read(&mut chunk) {
                Ok(n) => got.extend_from_slice(&chunk[..n]),
                Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {}
                Err(error) => panic!("{error}"),
            }
        }
        assert_eq!(got, data);
        while !sent {
            poll_until_sent(io, &mut sent);
        }

        server.set_nonblocking(false).unwrap();
        server.write_all(b"hello").unwrap();
        io.recv(client.as_raw_socket(), buf(64), then(2)).unwrap();
        let done = one(io).done.unwrap();
        assert_eq!(done.result.unwrap(), 5);
        assert_eq!(&done.buf.bytes[..done.buf.filled], b"hello");

        drop(server);
        io.recv(client.as_raw_socket(), buf(64), then(3)).unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), 0, "the peer's end");
    });
}

fn poll_until_sent(io: &AsyncIo, sent: &mut bool) {
    io.reap();
    io.pull(
        &mut |frame| {
            let done = frame.downcast::<Done>().unwrap().into_inner().1;
            assert!(done.done.unwrap().result.is_ok());
            *sent = true;
        },
        &mut |_| false,
        u64::MAX,
    );
}

/// An unconnected overlapped stream socket of `listener`'s family (std has no such socket).
fn unconnected_socket(listener: &TcpListener) -> usize {
    RealSys::new()
        .accept_socket(listener.as_raw_socket() as usize)
        .unwrap()
}

#[test]
fn an_accepted_socket_carries_bytes_both_ways() {
    both(|io| {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let accepted: Arc<Mutex<Option<std::io::Result<OwnedSock>>>> = Arc::default();
        let slot = accepted.clone();
        io.accept(
            listener.as_raw_socket(),
            Box::new(move |result| {
                *slot.lock().unwrap() = Some(result);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: Some(Ok(())),
                    },
                )
            }),
        )
        .unwrap();
        let mut client = TcpStream::connect(addr).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        let server = accepted.lock().unwrap().take().unwrap().unwrap();

        let send = IoBuf {
            bytes: b"ping".to_vec(),
            filled: 4,
        };
        io.send(server.as_raw_socket(), send, then(2)).unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), 4);
        let mut got = [0u8; 4];
        client.read_exact(&mut got).unwrap();
        assert_eq!(&got, b"ping");

        client.write_all(b"pong").unwrap();
        io.recv(server.as_raw_socket(), buf(16), then(3)).unwrap();
        let done = one(io).done.unwrap();
        assert_eq!(&done.buf.bytes[..done.buf.filled], b"pong");
    });
}

#[test]
fn a_socket_forgotten_while_open_is_refused_afterwards_and_nothing_hangs() {
    both(|io| {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        let sent = |tag| IoBuf {
            bytes: vec![tag; 4],
            filled: 4,
        };
        // The first operation joins the socket to the port.
        io.send(stream.as_raw_socket(), sent(1), then(1)).unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), 4);
        let mut got = [0u8; 4];
        peer.read_exact(&mut got).unwrap();
        // Forgotten while still open: the system refuses its next join, and the engine no longer takes that for
        // its own. The operation is taken and ends with the refusal (nothing is in flight, so nothing can hang).
        io.forget_socket(stream.as_raw_socket());
        io.send(stream.as_raw_socket(), sent(2), then(2)).unwrap();
        let error = one(io).done.unwrap().result.unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidInput, "{error}");
        assert_eq!(io.pending(), 0);
    });
}

#[test]
fn a_connect_through_the_engine_reaches_the_listener() {
    both(|io| {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let socket = unconnected_socket(&listener);
        io.connect(socket as _, addr, unit_then(1)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        let (mut peer, _) = listener.accept().unwrap();

        let send = IoBuf {
            bytes: b"hello".to_vec(),
            filled: 5,
        };
        io.send(socket as _, send, then(2)).unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), 5);
        let mut got = [0u8; 5];
        peer.read_exact(&mut got).unwrap();
        assert_eq!(&got, b"hello");
        RealSys::new().close_socket(socket);
    });
}

#[test]
fn a_connect_to_a_closed_port_is_refused() {
    both(|io| {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let closed = {
            let other = TcpListener::bind("127.0.0.1:0").unwrap();
            other.local_addr().unwrap()
        };
        let socket = unconnected_socket(&listener);
        io.connect(socket as _, closed, unit_then(1)).unwrap();
        let error = one(io).raw.unwrap().unwrap_err();
        assert_eq!(
            error.kind(),
            std::io::ErrorKind::ConnectionRefused,
            "{error}"
        );
        RealSys::new().close_socket(socket);
    });
}

#[test]
fn a_datagram_reaches_its_address() {
    both(|io| {
        let receiver = UdpSocket::bind("127.0.0.1:0").unwrap();
        receiver
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        let sender = UdpSocket::bind("127.0.0.1:0").unwrap();
        let datagram = b"a datagram".to_vec();
        let send = IoBuf {
            filled: datagram.len(),
            bytes: datagram.clone(),
        };
        io.send_to(
            sender.as_raw_socket(),
            receiver.local_addr().unwrap(),
            send,
            then(1),
        )
        .unwrap();
        assert_eq!(one(io).done.unwrap().result.unwrap(), datagram.len());
        let mut got = [0u8; 64];
        let n = receiver.recv(&mut got).unwrap();
        assert_eq!(&got[..n], &datagram[..]);
    });
}

#[test]
fn threads_submit_to_their_own_rings_and_every_read_ends_once() {
    both(|io| {
        let data = content(64 * 4096, 11);
        let (path, file) = overlapped_file("threads", &data);
        let raw = file.as_raw_handle() as usize;
        let io_ref = io.clone();
        let handles: Vec<_> = (0..8u64)
            .map(|i| {
                let io = io_ref.clone();
                #[allow(clippy::disallowed_methods)] // submitting threads, as lattice workers are
                std::thread::spawn(move || {
                    io.read(raw as _, i * 4096, buf(4096), then(i)).unwrap();
                })
            })
            .collect();
        for handle in handles {
            handle.join().unwrap();
        }
        let rings = io
            .engine
            .transport()
            .ring_count
            .load(std::sync::atomic::Ordering::Acquire);
        assert_eq!(
            rings,
            if io.engine.transport().ring_use().0 {
                8
            } else {
                0
            },
            "a ring per submitting thread"
        );
        for (i, done) in poll(io, 8).into_iter().enumerate() {
            let done = done.done.unwrap();
            assert_eq!(done.result.unwrap(), 4096);
            assert_eq!(done.buf.bytes, data[i * 4096..(i + 1) * 4096]);
        }
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn a_datagram_larger_than_the_buffer_ends_once_with_wsaemsgsize() {
    // The call reports failure and the I/O manager queues a packet for it anyway (a warning
    // status): the operation must still end once, and its slot must stay sound.
    both(|io| {
        let receiver = UdpSocket::bind("127.0.0.1:0").unwrap();
        let sender = UdpSocket::bind("127.0.0.1:0").unwrap();
        let to = receiver.local_addr().unwrap();
        for round in 0..20u64 {
            sender.send_to(&[7u8; 100], to).unwrap();
            std::thread::sleep(Duration::from_millis(5));
            io.recv(receiver.as_raw_socket(), buf(10), then(round))
                .unwrap();
            let error = one(io).done.unwrap().result.unwrap_err();
            assert_eq!(
                error.raw_os_error(),
                Some(10040),
                "WSAEMSGSIZE, round {round}"
            );
            // Nothing else ends, however long the port is polled.
            let mut extra = Vec::new();
            io.reap();
            io.pull(&mut |frame| extra.push(frame), &mut |_| false, u64::MAX);
            assert!(extra.is_empty());
        }
        // The slots still work: a datagram that fits.
        sender.send_to(b"fits", to).unwrap();
        std::thread::sleep(Duration::from_millis(5));
        io.recv(receiver.as_raw_socket(), buf(10), then(99))
            .unwrap();
        let done = one(io).done.unwrap();
        assert_eq!(&done.buf.bytes[..done.buf.filled], b"fits");
        assert_eq!(io.engine.transport().stray_count(), 0);
    });
}

#[test]
fn a_file_joined_to_a_port_is_served_by_the_port_not_a_ring() {
    // IoRing refuses a handle that belongs to a completion port (ERROR_INVALID_PARAMETER), so the
    // engine keeps such a handle on the port.
    let io = AsyncIo::open().unwrap();
    let data = content(8 * 4096, 21);
    let (path, file) = overlapped_file("ring-vs-port", &data);
    let raw = file.as_raw_handle() as usize;
    let transport = io.engine.transport();
    transport.sys.associate(transport.port.handle, raw).unwrap();
    transport.mark_joined(raw);
    for i in 0..4u64 {
        io.read(file.as_raw_handle(), i * 4096, buf(4096), then(i))
            .unwrap();
    }
    for (i, done) in poll(&io, 4).into_iter().enumerate() {
        let done = done.done.unwrap();
        assert!(done.result.is_ok(), "read {i}: {:?}", done.result);
        assert_eq!(done.buf.bytes, data[i * 4096..(i + 1) * 4096]);
    }
    assert_eq!(
        transport
            .ring_count
            .load(std::sync::atomic::Ordering::Acquire),
        0,
        "no ring was made for it"
    );
    drop(file);
    std::fs::remove_file(path).unwrap();
}

#[test]
fn a_handle_that_skips_the_port_on_success_is_refused() {
    both(|io| {
        let (path, file) = overlapped_file("skip", &[0; 100]);
        // SAFETY: a file handle this test owns.
        let set = unsafe {
            windows_sys::Win32::Storage::FileSystem::SetFileCompletionNotificationModes(
                file.as_raw_handle(),
                1,
            )
        };
        assert_ne!(set, 0);
        let refused = io
            .read(file.as_raw_handle(), 0, buf(10), then(1))
            .unwrap_err();
        assert_eq!(
            refused.error.kind(),
            std::io::ErrorKind::InvalidInput,
            "{refused}"
        );
        assert_eq!(refused.buf.bytes.len(), 10);
        drop(file);
        std::fs::remove_file(path).unwrap();
    });
}

#[test]
fn a_path_past_the_ordinary_limit_opens_as_a_verbatim_path() {
    both(|io| {
        let mut dir = scratch("long");
        for _ in 0..5 {
            dir.push("d".repeat(60));
        }
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("file.bin");
        assert!(path.as_os_str().len() > 260);
        std::fs::write(&path, b"long path").unwrap();
        let opened: Arc<Mutex<Option<std::io::Result<OwnedFile>>>> = Arc::default();
        let slot = opened.clone();
        io.open_path(
            &path,
            OpenSpec::default(),
            Box::new(move |result| {
                *slot.lock().unwrap() = Some(result);
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        raw: Some(Ok(())),
                    },
                )
            }),
        )
        .unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        let file = opened.lock().unwrap().take().unwrap().unwrap();
        io.read(file.as_raw_handle(), 0, buf(9), then(2)).unwrap();
        assert_eq!(one(io).done.unwrap().buf.bytes, b"long path");
    });
}

#[test]
fn rename_durable_moves_replaces_propagates_errors_and_refuses_bad_inputs() {
    use std::path::Path;
    use std::sync::atomic::{AtomicBool, Ordering};

    both(|io| {
        let target = scratch("durable_target");
        let temp1 = scratch("durable_temp1");
        let temp2 = scratch("durable_temp2");
        let _ = std::fs::remove_file(&target);
        std::fs::write(&temp1, b"initial durable").unwrap();

        // Move into place when target does not yet exist.
        io.rename_durable(&temp1, &target, unit_then(1)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        assert!(!temp1.exists());
        assert_eq!(std::fs::read(&target).unwrap(), b"initial durable");

        // Atomically replace existing target.
        std::fs::write(&temp2, b"replaced durable contents").unwrap();
        io.rename_durable(&temp2, &target, unit_then(2)).unwrap();
        assert!(one(io).raw.unwrap().is_ok());
        assert!(!temp2.exists());
        assert_eq!(
            std::fs::read(&target).unwrap(),
            b"replaced durable contents"
        );

        // Missing source fails with NotFound without touching target.
        let missing = scratch("durable_missing");
        let _ = std::fs::remove_file(&missing);
        io.rename_durable(&missing, &target, unit_then(3)).unwrap();
        let err = one(io).raw.unwrap().unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::NotFound);
        assert_eq!(
            std::fs::read(&target).unwrap(),
            b"replaced durable contents"
        );

        // Interior NUL byte in `from` or `to` is refused without calling `then`.
        for (from, to) in [
            (Path::new("bad\0from"), target.as_path()),
            (target.as_path(), Path::new("bad\0to")),
        ] {
            let called = Arc::new(AtomicBool::new(false));
            let called_ref = called.clone();
            let refused = io
                .rename_durable(
                    from,
                    to,
                    Box::new(move |_| {
                        called_ref.store(true, Ordering::Release);
                        FrameBox::new(
                            FrameHeader::new(4),
                            Done {
                                done: None,
                                raw: None,
                            },
                        )
                    }),
                )
                .unwrap_err();
            assert_eq!(refused.error.kind(), std::io::ErrorKind::InvalidInput);
            assert!(!called.load(Ordering::Acquire));
            drop(refused);
            assert!(!called.load(Ordering::Acquire));
        }

        std::fs::remove_file(&target).unwrap();
    });

    // Completed source refuses `rename_durable` on both IoRing and IOCP modes.
    for windows_ioring in [true, false] {
        let io = AsyncIo::open_with_options(AsyncIoOptions {
            windows_ioring,
            ..AsyncIoOptions::default()
        })
        .unwrap();
        io.complete();
        let called = Arc::new(AtomicBool::new(false));
        let called_ref = called.clone();
        let refused = io
            .rename_durable(
                Path::new("a"),
                Path::new("b"),
                Box::new(move |_| {
                    called_ref.store(true, Ordering::Release);
                    FrameBox::new(
                        FrameHeader::new(5),
                        Done {
                            done: None,
                            raw: None,
                        },
                    )
                }),
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), std::io::ErrorKind::Other);
        assert!(!called.load(Ordering::Acquire));
        drop(refused);
        assert!(!called.load(Ordering::Acquire));
    }
}

#[test]
fn remove_dir_preserves_files_and_removes_empty_directories() {
    both(|io| {
        let dir = scratch("remove-dir");
        io.create_dir_mode(&dir, 0o700, unit_then(1)).unwrap();
        one(io).raw.unwrap().unwrap();
        let file = dir.join("data");
        std::fs::write(&file, b"keep").unwrap();
        for path in [&dir, &file] {
            io.remove_dir(path, unit_then(2)).unwrap();
            one(io).raw.unwrap().unwrap_err();
        }
        assert_eq!(std::fs::read(&file).unwrap(), b"keep");
        io.unlink(&file, unit_then(3)).unwrap();
        one(io).raw.unwrap().unwrap();
        io.remove_dir(&dir, unit_then(4)).unwrap();
        one(io).raw.unwrap().unwrap();
        assert!(!dir.try_exists().unwrap());
        io.remove_dir(&dir, unit_then(5)).unwrap();
        assert_eq!(
            one(io).raw.unwrap().unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );
    });
}

#[test]
fn create_dir_and_create_dir_all_work_and_report_errors() {
    both(|io| {
        let root = scratch("dir-ops-create");
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();

        let single = root.join("single");
        io.create_dir(&single, unit_then(1)).unwrap();
        one(io).raw.unwrap().unwrap();
        assert!(single.is_dir());

        io.create_dir(&single, unit_then(2)).unwrap();
        assert_eq!(
            one(io).raw.unwrap().unwrap_err().kind(),
            std::io::ErrorKind::AlreadyExists
        );

        let missing_parent = root.join("missing").join("child");
        io.create_dir(&missing_parent, unit_then(3)).unwrap();
        assert_eq!(
            one(io).raw.unwrap().unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );

        let nested = root.join("a").join("b").join("c");
        io.create_dir_all(&nested, unit_then(4)).unwrap();
        one(io).raw.unwrap().unwrap();
        assert!(nested.is_dir());

        // Idempotent on existing directory.
        io.create_dir_all(&nested, unit_then(5)).unwrap();
        one(io).raw.unwrap().unwrap();

        // Fails on file target and intermediate file.
        let file = root.join("file.bin");
        std::fs::write(&file, b"data").unwrap();
        io.create_dir_all(&file, unit_then(6)).unwrap();
        assert!(one(io).raw.unwrap().is_err());

        io.create_dir_all(&file.join("sub"), unit_then(7)).unwrap();
        assert!(one(io).raw.unwrap().is_err());

        // Empty path fails with NotFound.
        io.create_dir_all(std::path::Path::new(""), unit_then(8))
            .unwrap();
        assert_eq!(
            one(io).raw.unwrap().unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );

        let _ = std::fs::remove_dir_all(&root);
    });
}

#[test]
fn list_enumerates_empty_and_mixed_directories_and_reports_errors() {
    use std::collections::HashMap;
    use std::ffi::OsString;

    both(|io| {
        let root = scratch("dir-ops-list");
        let _ = std::fs::remove_dir_all(&root);
        let empty = root.join("empty");
        let mixed = root.join("mixed");
        std::fs::create_dir_all(&empty).unwrap();
        std::fs::create_dir_all(mixed.join("subdir")).unwrap();
        std::fs::write(mixed.join("alpha.txt"), b"abc").unwrap();

        let run_list = |path: &std::path::Path| -> std::io::Result<Vec<DirEntry>> {
            let slot: Arc<Mutex<Option<std::io::Result<Vec<DirEntry>>>>> = Arc::default();
            let store = slot.clone();
            io.list(
                path,
                Box::new(move |res| {
                    *store.lock().unwrap() = Some(res);
                    FrameBox::new(
                        FrameHeader::new(1),
                        Done {
                            done: None,
                            raw: Some(Ok(())),
                        },
                    )
                }),
            )
            .unwrap();
            let _ = one(io);
            slot.lock().unwrap().take().unwrap()
        };

        assert!(run_list(&empty).unwrap().is_empty());

        let by_name: HashMap<OsString, DirEntryKind> = run_list(&mixed)
            .unwrap()
            .into_iter()
            .map(|e| (e.name, e.kind))
            .collect();
        assert_eq!(by_name.len(), 2);
        assert!(!by_name.contains_key(&OsString::from(".")));
        assert!(!by_name.contains_key(&OsString::from("..")));
        assert_eq!(
            by_name.get(&OsString::from("alpha.txt")),
            Some(&DirEntryKind::File)
        );
        assert_eq!(
            by_name.get(&OsString::from("subdir")),
            Some(&DirEntryKind::Dir)
        );

        assert_eq!(
            run_list(&root.join("no-such-dir")).unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );
        assert!(run_list(&mixed.join("alpha.txt")).is_err());
        assert_eq!(
            run_list(std::path::Path::new("")).unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );

        let _ = std::fs::remove_dir_all(&root);
    });
}
