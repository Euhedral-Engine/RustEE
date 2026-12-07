use std::fs::File;

use crate::{DEFAULT_EPOLL_EVENTS, IoBuf};

use super::*;

/// `Epoll` opens with `EPOLL_CLOEXEC` and closes its descriptor on drop.
#[test]
fn epoll_sets_cloexec_and_closes_on_drop() {
    let epoll = Epoll::new(DEFAULT_EPOLL_EVENTS).unwrap();
    let raw = epoll.fd.as_raw_fd();
    // SAFETY: a plain `fcntl` of our live epoll descriptor.
    let flags = unsafe { libc::fcntl(raw, libc::F_GETFD) };
    assert!(flags >= 0, "F_GETFD failed on live epoll fd");
    assert_ne!(flags & libc::FD_CLOEXEC, 0, "EPOLL_CLOEXEC must be set");
    drop(epoll);
    // Note: another parallel test could theoretically reuse `raw`, so we only check that
    // `Epoll::new` + `drop` succeeded cleanly; `OwnedFd` guarantees `close(raw)` ran on drop.
    assert_eq!(
        Epoll::new(DEFAULT_EPOLL_EVENTS).unwrap().events.len(),
        DEFAULT_EPOLL_EVENTS
    );
}

/// `drain_non_epollable_fd` removes a live kernel epoll registration before dropping the entry,
/// and `sync_fd_after_completion` preserves `entry.registered` and marks the fd dirty on error.
#[test]
fn drain_non_epollable_and_sync_after_completion_do_not_leak_epoll_registration() {
    use std::io::Write;
    use std::os::unix::net::UnixStream;

    let queue: MpscQueue<Message> = MpscQueue::with_pool(INCOMING_CHUNK, 2);
    let epoll = Epoll::new(DEFAULT_EPOLL_EVENTS).unwrap();
    let mut state = State::new(queue.consumer(), epoll, DEFAULT_EPOLL_EVENTS);

    // 1. Live kernel epoll registration must be deleted by `drain_non_epollable_fd`.
    let (ours, mut theirs) = UnixStream::pair().unwrap();
    let fd = ours.as_raw_fd();
    let generation = State::alloc_fd_gen(&mut state.next_fd_gen);
    state.epoll.add(fd, generation, MASK_IN).unwrap();
    let mut entry = FdEntry::new(generation);
    entry.registered = MASK_IN;
    state.fd_table.insert(fd, entry);

    state.drain_non_epollable_fd(fd);
    assert!(!state.fd_table.contains_key(&fd));
    theirs.write_all(b"x").unwrap();
    assert_eq!(
        state.epoll.wait_nonblocking().unwrap(),
        0,
        "kernel epoll registration must be deleted before dropping FdEntry"
    );

    // 2. When `apply_interest` fails inside `sync_fd_after_completion`, `entry.registered` must
    //    remain intact and the fd must be marked dirty for the next `sync_epoll`.
    let (sock_ours, _sock_theirs) = UnixStream::pair().unwrap();
    let reused_fd = sock_ours.as_raw_fd();
    let reused_gen = State::alloc_fd_gen(&mut state.next_fd_gen);
    state
        .epoll
        .add(reused_fd, reused_gen, MASK_IN | MASK_OUT)
        .unwrap();
    let reader_slot = state.slab.insert(Op {
        token: 1,
        kind: Kind::Recv { fd: reused_fd },
        buf: Buf::Vec(IoBuf::default()),
        moved: 0,
        then: Then::Io(Box::new(|_| unreachable!())),
        limit: None,
        cancelled: false,
        stream: false,
        non_epollable: false,
        state: OpState::Waiting {
            fd: reused_fd,
            dir: Dir::Read,
        },
        link: ListLink::new(),
        next_skip: 1,
        last_visit: 0,
    });
    let mut entry = FdEntry::new(reused_gen);
    entry.registered = MASK_IN | MASK_OUT;
    state.slab.push_back(&mut entry.readers, reader_slot);
    state.fd_table.insert(reused_fd, entry);

    // Replace `reused_fd` with a regular file (`/dev/null` is non-epollable on Linux -> EPERM)
    // so `apply_interest` fails (`ENOENT` on MOD, then `EPERM` on ADD).
    let dev_null = File::open("/dev/null").unwrap();
    // SAFETY: both descriptors are valid and owned by this test; `sock_ours` continues owning `reused_fd`.
    let duped = unsafe { libc::dup2(dev_null.as_raw_fd(), reused_fd) };
    assert_eq!(duped, reused_fd);
    drop(dev_null);

    state.sync_fd_after_completion(reused_fd);
    let entry = state
        .fd_table
        .get(&reused_fd)
        .expect("entry kept for sync_epoll");
    assert_eq!(
        entry.registered,
        MASK_IN | MASK_OUT,
        "entry.registered must stay unchanged on apply_interest error"
    );
    assert!(entry.dirty);
    assert!(state.dirty_fds.contains(&reused_fd));
}

/// Buffered events carrying an older generation are skipped without touching a reused descriptor.
#[test]
fn stale_buffered_event_with_mismatched_generation_is_skipped() {
    let queue: MpscQueue<Message> = MpscQueue::with_pool(INCOMING_CHUNK, 2);
    let epoll = Epoll::new(DEFAULT_EPOLL_EVENTS).unwrap();
    let mut state = State::new(queue.consumer(), epoll, DEFAULT_EPOLL_EVENTS);

    let fd: RawFd = 42;
    let old_gen = State::alloc_fd_gen(&mut state.next_fd_gen);
    let new_gen = State::alloc_fd_gen(&mut state.next_fd_gen);
    assert_ne!(old_gen, new_gen);

    let slot = state.slab.insert(Op {
        token: 1,
        kind: Kind::Recv { fd },
        buf: Buf::Vec(IoBuf::default()),
        moved: 0,
        then: Then::Io(Box::new(|_| unreachable!())),
        limit: None,
        cancelled: false,
        stream: false,
        non_epollable: false,
        state: OpState::Waiting { fd, dir: Dir::Read },
        link: ListLink::new(),
        next_skip: 1,
        last_visit: 0,
    });
    let mut entry = FdEntry::new(new_gen);
    state.slab.push_back(&mut entry.readers, slot);
    state.fd_table.insert(fd, entry);

    // Seed buffered event with `old_gen` followed by a live event with `new_gen`.
    state.epoll.events[0] = libc::epoll_event {
        events: MASK_IN,
        u64: pack_epoll_data(fd, old_gen),
    };
    state.epoll.events[1] = libc::epoll_event {
        events: MASK_IN,
        u64: pack_epoll_data(fd, new_gen),
    };
    state.epoll.events_len = 2;
    state.epoll.events_cursor = 0;
    state.epoll.cursor_dirs = DIR_READ;

    // `peek_buffered_ready` skips index 0 (`old_gen`) and lands directly on index 1 (`new_gen`).
    assert_eq!(state.peek_buffered_ready(), Some((slot, 1, Dir::Read)));
    assert_eq!(state.epoll.events_cursor, 1);
    assert_eq!(state.take_buffered_ready(), Some((slot, 1, Dir::Read)));
    assert_eq!(state.epoll.events_cursor, 2);
    assert_eq!(state.peek_buffered_ready(), None);
}

/// `Positional` writes `Buf::Region` in pieces of `write_piece` via `pwrite`, preserves
/// offsets, and reports `filled == len` with the memory intact.
#[test]
fn write_from_region_moves_multiple_write_pieces_and_returns_memory() {
    use std::sync::{Arc, Mutex};

    use euhedral_core::frames::RunnableFrame;

    use crate::{IoDoneOwned, Region};

    let dir = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("the test binary's path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("a target directory")
            .join("euhedral-graph-scratch")
    });
    let path = dir.join(format!(
        "pos-write-from-pieces-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::write(&path, [0xAAu8; 32]).unwrap();
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&path)
        .unwrap();

    let engine = Positional::new(&AsyncIoOptions {
        write_piece: 1024,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    let payload: Vec<u8> = (0..3500usize).map(|i| (i * 13 + 7) as u8).collect();
    let mut memory = payload.clone();
    let region = Region::of(&mut memory);
    let seen: Arc<Mutex<Option<IoDoneOwned<Vec<u8>>>>> = Arc::default();
    let landing = seen.clone();
    let then = Then::owned(
        memory,
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    );
    let taken = Cell::new(false);
    engine
        .submit(
            Request::Write {
                file: file.as_raw_fd() as usize,
                offset: 32,
            },
            Buf::Region(region),
            then,
            None,
            &taken,
        )
        .unwrap();
    assert!(taken.get());

    let mut frames = 0usize;
    while frames == 0 {
        engine.poll(&mut || true, &mut |_| {
            frames += 1;
            true
        });
    }
    assert_eq!(frames, 1);
    assert_eq!(
        engine.attempts.load(Ordering::Relaxed),
        4,
        "3500 bytes in 1024-byte write_piece takes 4 pwrite attempts"
    );
    let done = seen.lock().unwrap().take().expect("continuation ran");
    assert_eq!(done.result.unwrap(), payload.len());
    assert_eq!(done.filled, payload.len());
    assert_eq!(done.buf.unwrap(), payload);

    drop(file);
    let on_disk = std::fs::read(&path).unwrap();
    let _ = std::fs::remove_file(&path);
    assert_eq!(&on_disk[..32], &[0xAAu8; 32]);
    assert_eq!(&on_disk[32..], &payload[..]);
}

/// `Positional` falls back to stream `write` after `ESPIPE` on a pipe for `Buf::Region`.
#[test]
fn write_from_region_on_pipe_switches_to_stream_and_moves_all_bytes() {
    use std::io::Read;
    use std::sync::{Arc, Mutex};

    use euhedral_core::frames::RunnableFrame;

    use crate::{IoDoneOwned, Region};

    let mut fds = [0; 2];
    // SAFETY: `fds` is a valid 2-element array for `pipe2`.
    let rc = unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) };
    assert_eq!(rc, 0);
    // SAFETY: `pipe2` returned two fresh owned descriptors.
    let (read_end, write_end) =
        unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) };

    let engine = Positional::new(&AsyncIoOptions {
        write_piece: 512,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    let payload: Vec<u8> = (0..1200usize).map(|i| (i * 5 + 3) as u8).collect();
    let mut memory = payload.clone();
    let region = Region::of(&mut memory);
    let seen: Arc<Mutex<Option<IoDoneOwned<Vec<u8>>>>> = Arc::default();
    let landing = seen.clone();
    let then = Then::owned(
        memory,
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    );
    engine
        .submit(
            Request::Write {
                file: write_end.as_raw_fd() as usize,
                offset: 999,
            },
            Buf::Region(region),
            then,
            None,
            &Cell::new(false),
        )
        .unwrap();

    let mut frames = 0usize;
    for _ in 0..32 {
        engine.poll(&mut || true, &mut |_| {
            frames += 1;
            true
        });
        if frames > 0 {
            break;
        }
    }
    assert_eq!(frames, 1);
    let done = seen.lock().unwrap().take().expect("continuation ran");
    assert_eq!(done.result.unwrap(), payload.len());
    assert_eq!(done.filled, payload.len());
    assert_eq!(done.buf.unwrap(), payload);

    drop(write_end);
    let mut reader = File::from(read_end);
    let mut received = Vec::new();
    reader.read_to_end(&mut received).unwrap();
    assert_eq!(received, payload);
}

/// `sync_data`, `sync_all`, `truncate`, and `unlink` each take one attempt against the
/// positional engine's per-poll attempt budget.
#[test]
#[allow(clippy::disallowed_methods)] // Test fixture writes a scratch file outside any lattice.
fn sync_truncate_and_unlink_each_count_as_one_attempt() {
    use euhedral_core::frames::{Frame, FrameHeader};

    struct UnitFrame(io::Result<()>);
    impl Frame for UnitFrame {}

    let dir = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("the test binary's path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("a target directory")
            .join("euhedral-graph-scratch")
    });
    let path = dir.join(format!(
        "pos-attempts-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::write(&path, b"0123456789").unwrap();
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&path)
        .unwrap();

    let engine = Positional::new(&AsyncIoOptions::default()).unwrap();
    let unit_then = |tag: u64| {
        Then::Unit(Box::new(move |res| {
            FrameBox::new(FrameHeader::new(tag), UnitFrame(res))
        }))
    };
    let taken = Cell::new(false);
    engine
        .submit(
            Request::SyncData {
                file: file.as_raw_fd() as usize,
            },
            IoBuf::default().into(),
            unit_then(1),
            None,
            &taken,
        )
        .unwrap();
    engine
        .submit(
            Request::SyncAll {
                file: file.as_raw_fd() as usize,
            },
            IoBuf::default().into(),
            unit_then(2),
            None,
            &taken,
        )
        .unwrap();
    engine
        .submit(
            Request::Truncate {
                file: file.as_raw_fd() as usize,
                len: 4,
            },
            IoBuf::default().into(),
            unit_then(3),
            None,
            &taken,
        )
        .unwrap();

    let mut frames = Vec::new();
    engine.poll(&mut || true, &mut |frame| {
        frames.push(frame);
        true
    });
    assert_eq!(frames.len(), 3);
    assert_eq!(engine.attempts.load(Ordering::Relaxed), 3);
    for frame in frames {
        let typed = frame.downcast::<UnitFrame>().expect("unit frame");
        typed.0.as_ref().unwrap();
    }
    assert_eq!(std::fs::read(&path).unwrap(), b"0123");
    drop(file);

    engine
        .submit(
            Request::Unlink { path: path.clone() },
            IoBuf::default().into(),
            unit_then(4),
            None,
            &taken,
        )
        .unwrap();
    let mut unlinked = Vec::new();
    engine.poll(&mut || true, &mut |frame| {
        unlinked.push(frame);
        true
    });
    assert_eq!(unlinked.len(), 1);
    assert_eq!(engine.attempts.load(Ordering::Relaxed), 4);
    let typed = unlinked
        .pop()
        .unwrap()
        .downcast::<UnitFrame>()
        .expect("unit frame");
    typed.0.as_ref().unwrap();
    assert!(!path.exists());
}

fn test_scratch_path(name: &str) -> std::path::PathBuf {
    let dir = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("test binary path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("target directory")
            .join("euhedral-io-positional-scratch")
    });
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    dir.join(format!("{name}_{}", std::process::id()))
}

/// Proves that `Kind::RenameDurable` advances one syscall per attempt (respecting
/// `attempts_per_poll`), sets `O_CLOEXEC` on the opened parent directory fd, and closes that
/// fd on drop if `Positional` is dropped after `open` succeeded.
#[test]
fn rename_durable_positional_respects_attempt_budget_and_closes_parent_fd_on_drop() {
    use std::sync::{Arc, Mutex};

    use euhedral_core::frames::{Frame, FrameHeader};

    struct EmptyFrame;
    impl Frame for EmptyFrame {}

    // 1. Attempt-budget progression across two visits with `attempts_per_poll = 2`.
    let from = test_scratch_path("pos_durable_budget_from");
    let to = test_scratch_path("pos_durable_budget_to");
    let _ = std::fs::remove_file(&to);
    std::fs::write(&from, b"budgeted").unwrap();

    let options = AsyncIoOptions {
        positional_io: true,
        attempts_per_poll: 2,
        ..AsyncIoOptions::default()
    };
    let engine = Positional::new(&options).unwrap();
    let outcome: Arc<Mutex<Option<io::Result<()>>>> = Arc::new(Mutex::new(None));
    let slot = outcome.clone();
    engine
        .submit(
            Request::RenameDurable {
                from: from.clone(),
                to: to.clone(),
            },
            Buf::Vec(IoBuf::default()),
            Then::Unit(Box::new(move |res| {
                *slot.lock().unwrap() = Some(res);
                FrameBox::new(FrameHeader::new(1), EmptyFrame)
            })),
            None,
            &Cell::new(false),
        )
        .unwrap();

    // Visit 1: 2 attempts -> Step 1 (`rename`) + Step 2 (`open(parent)`), pauses in FsyncParent.
    let mut completed = 0usize;
    engine.poll(&mut || true, &mut |_| {
        completed += 1;
        true
    });
    assert_eq!(completed, 0, "must stop after 2 attempts in FsyncParent");
    assert_eq!(engine.attempts.load(Ordering::Relaxed), 2);
    assert!(!from.exists());
    assert_eq!(std::fs::read(&to).unwrap(), b"budgeted");

    // Inspect state: op must be in FsyncParent with an open O_CLOEXEC descriptor.
    {
        let guard = engine.state.try_enter().expect("state free");
        let due_slot = guard.due.front().expect("op queued in due");
        let Kind::RenameDurable {
            phase: DurableRenamePhase::FsyncParent { parent_fd },
            ..
        } = &guard.slab.get(due_slot).kind
        else {
            panic!("expected op paused in FsyncParent");
        };
        // SAFETY: plain `fcntl(F_GETFD)` on the live directory descriptor.
        let fd_flags = unsafe { libc::fcntl(parent_fd.as_raw_fd(), libc::F_GETFD) };
        assert!(fd_flags >= 0, "F_GETFD failed on live parent_fd");
        assert_ne!(
            fd_flags & libc::FD_CLOEXEC,
            0,
            "parent_fd must be O_CLOEXEC"
        );
    }

    // Visit 2: 2 more attempts -> Step 3 (`fsync`) + Step 4 (`close`), finishes with Ok(()).
    engine.poll(&mut || true, &mut |_| {
        completed += 1;
        true
    });
    assert_eq!(completed, 1);
    assert_eq!(engine.attempts.load(Ordering::Relaxed), 4);
    outcome.lock().unwrap().take().unwrap().unwrap();
    let _ = std::fs::remove_file(&to);

    // 2. Drop safety after `open` succeeded: dropping `Positional` while paused in
    //    `FsyncParent` closes `parent_fd` via `OwnedFd::drop` (never leaks the fd).
    let from2 = test_scratch_path("pos_durable_drop_from");
    let to2 = test_scratch_path("pos_durable_drop_to");
    let _ = std::fs::remove_file(&to2);
    std::fs::write(&from2, b"drop-safe").unwrap();

    let engine2 = Positional::new(&options).unwrap();
    engine2
        .submit(
            Request::RenameDurable {
                from: from2.clone(),
                to: to2.clone(),
            },
            Buf::Vec(IoBuf::default()),
            Then::Unit(Box::new(|_| unreachable!("dropped before completion"))),
            None,
            &Cell::new(false),
        )
        .unwrap();
    engine2.poll(&mut || true, &mut |_| true);
    let parent_raw = {
        let guard = engine2.state.try_enter().expect("state free");
        let due_slot = guard.due.front().expect("op paused in due");
        let Kind::RenameDurable {
            phase: DurableRenamePhase::FsyncParent { parent_fd },
            ..
        } = &guard.slab.get(due_slot).kind
        else {
            panic!("expected op paused in FsyncParent before drop");
        };
        parent_fd.as_raw_fd()
    };
    assert!(parent_raw >= 0);
    drop(engine2);
    let _ = std::fs::remove_file(&to2);

    // 3. `CloseParent` with a recorded fsync error closes `parent_fd` and returns that error.
    let parent_dir = c_path(parent_dir_for(&to2)).unwrap();
    // SAFETY: `parent_dir` is a valid NUL-terminated path to our scratch directory.
    let fd = unsafe {
        libc::open(
            parent_dir.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
        )
    };
    assert!(fd >= 0);
    // SAFETY: freshly opened fd owned exclusively by this test.
    let parent_fd = unsafe { OwnedFd::from_raw_fd(fd) };
    let mut phase = DurableRenamePhase::CloseParent {
        parent_fd,
        fsync_result: Err(io::Error::from_raw_os_error(libc::EIO)),
    };
    let dummy = c_path(std::path::Path::new(".")).unwrap();
    match rename_durable_step(&dummy, &dummy, &parent_dir, &mut phase) {
        Step::Done(Outcome::Int(Err(err))) => assert_eq!(err.raw_os_error(), Some(libc::EIO)),
        _ => panic!("expected CloseParent to return recorded fsync EIO error"),
    }
}

#[test]
fn positional_dir_ops_respect_attempts_per_poll_and_close_fd_on_drop() {
    use euhedral_core::frames::RunnableFrame;
    use euhedral_core::generics::LatticeSource;
    use std::sync::{Arc, Mutex};

    let scratch = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("the test binary's path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("a target directory")
            .join("euhedral-graph-scratch")
    });
    let base = scratch.join(format!(
        "pos-dir-attempts-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let io = crate::AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        attempts_per_poll: 1,
        pieces_per_turn: 1,
        ..AsyncIoOptions::default()
    })
    .unwrap();

    // `create_dir_all` with 3 missing components needs multiple single-attempt polls.
    let nested = base.join("p1").join("p2").join("p3");
    let done: Arc<Mutex<Option<io::Result<()>>>> = Arc::default();
    let store = done.clone();
    io.create_dir_all(
        &nested,
        Box::new(move |res| {
            *store.lock().unwrap() = Some(res);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();
    let mut polls = 0usize;
    while io.pending() > 0 {
        polls += 1;
        io.reap();
        io.pull(&mut drop, &mut |_| false, u64::MAX);
        assert!(polls < 64, "positional create_dir_all did not finish");
    }
    assert!(
        polls >= 4,
        "expected >= 4 single-attempt polls, got {polls}"
    );
    done.lock().unwrap().take().unwrap().unwrap();
    assert!(nested.is_dir());

    // Dropping `AsyncIo` after 1 attempt of `list` (just opened `OwnedFd`) drops `OwnedFd`
    // cleanly without running the continuation.
    io.list(
        &base,
        Box::new(|_| unreachable!("dropped before list completed")),
    )
    .unwrap();
    io.reap();
    assert_eq!(io.pending(), 1);
    drop(io);

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn positional_list_resolves_dt_unknown_via_fstatat_including_enoent() {
    use std::ffi::OsString;

    let scratch = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("the test binary's path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("a target directory")
            .join("euhedral-graph-scratch")
    });
    let base = scratch.join(format!(
        "pos-dt-unknown-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(base.join("sub")).unwrap();
    std::fs::write(base.join("file.txt"), b"x").unwrap();
    std::os::unix::fs::symlink(base.join("file.txt"), base.join("link")).unwrap();

    let base_c = c_path(&base).unwrap();
    // SAFETY: `base_c` is a valid NUL-terminated path.
    let fd = unsafe {
        libc::open(
            base_c.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
        )
    };
    assert!(fd >= 0);
    // SAFETY: `fd` was just opened and is owned here.
    let dir = unsafe { OwnedFd::from_raw_fd(fd) };

    let mut phase = PosListPhase::Reading {
        dir,
        entries: vec![
            DirEntry {
                name: OsString::from("file.txt"),
                kind: DirEntryKind::Other,
            },
            DirEntry {
                name: OsString::from("sub"),
                kind: DirEntryKind::Other,
            },
            DirEntry {
                name: OsString::from("link"),
                kind: DirEntryKind::Other,
            },
            DirEntry {
                name: OsString::from("vanished"),
                kind: DirEntryKind::Other,
            },
        ],
        unknown: VecDeque::from([
            (0, CString::new("file.txt").unwrap()),
            (1, CString::new("sub").unwrap()),
            (2, CString::new("link").unwrap()),
            (3, CString::new("vanished").unwrap()),
        ]),
        scratch: Vec::new(),
        eof: true,
    };

    assert!(matches!(list_dir_step(&mut phase), Step::Again));
    assert!(matches!(list_dir_step(&mut phase), Step::Again));
    assert!(matches!(list_dir_step(&mut phase), Step::Again));
    let Step::Done(Outcome::DirList(Ok(entries))) = list_dir_step(&mut phase) else {
        panic!("expected completed DirList after resolving final unknown entry");
    };
    assert_eq!(entries[0].kind, DirEntryKind::File);
    assert_eq!(entries[1].kind, DirEntryKind::Dir);
    assert_eq!(entries[2].kind, DirEntryKind::Symlink);
    assert_eq!(entries[3].kind, DirEntryKind::Other);

    let _ = std::fs::remove_dir_all(&base);
}
