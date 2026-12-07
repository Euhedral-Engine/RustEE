//! Warm steady-state `recv_frame_with` + `send_vectored_frame_with` over loopback allocates zero
//! times on `IoUring`. This binary installs a counting global allocator, so it holds one test and
//! runs alone.
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
#![allow(unsafe_code)]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "integration test opens local loopback TCP sockets"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use bytes::Bytes;
use euhedral_core::frames::{Frame, FrameHeader, TypedFrame};
use euhedral_core::generics::LatticeSource;
use euhedral_io::{
    AsyncIo, AsyncIoOptions, IoBackend, IoBuf, IoDone, IoDoneVectored, IoFrame, OpOptions,
    OwnedSlice, VectoredBuf,
};

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

struct Counting;

// SAFETY: forwards every call unchanged to `System`; the counter is an atomic.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: forwarded from caller.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: forwarded from caller.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: forwarded from caller.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

struct RecvFrame {
    outcome: Option<IoDone>,
}

impl Frame for RecvFrame {}

impl IoFrame<IoDone> for RecvFrame {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

struct SendFrame {
    outcome: Option<IoDoneVectored>,
}

impl Frame for SendFrame {}

impl IoFrame<IoDoneVectored> for SendFrame {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDoneVectored) {
        self.outcome = Some(outcome);
    }
}

#[test]
fn warm_recv_and_send_vectored_frame_with_allocate_nothing() {
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(std::hint::black_box(Box::new(42u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "counting allocator is live"
    );

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    if io.backend() != IoBackend::IoUring {
        return;
    }

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
    let addr = listener.local_addr().expect("listener addr");
    let client = TcpStream::connect(addr).expect("connect client");
    let (server, _) = listener.accept().expect("accept server");
    io.set_tcp_nodelay(client.as_raw_fd(), true)
        .expect("client nodelay");
    io.set_tcp_nodelay(server.as_raw_fd(), true)
        .expect("server nodelay");

    const EXPECTED: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\npong";
    let mut vbuf = VectoredBuf::new();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(
        b"HTTP/1.1 200 OK\r\n",
    )))
    .unwrap();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(
        b"Content-Length: 4\r\n",
    )))
    .unwrap();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"\r\n")))
        .unwrap();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"pong")))
        .unwrap();
    assert_eq!(vbuf.total_bytes(), EXPECTED.len());

    let recv_buf = IoBuf {
        bytes: vec![0u8; 128],
        filled: 0,
    };
    let mut recv_frame = Some(TypedFrame::new(
        FrameHeader::new(1),
        RecvFrame { outcome: None },
    ));
    let mut send_frame = Some(TypedFrame::new(
        FrameHeader::new(2),
        SendFrame { outcome: None },
    ));
    let mut send_buf = Some(vbuf);
    let mut recv_slot = Some(recv_buf);

    let deadline = Instant::now() + Duration::from_secs(10);

    let mut round_trip = |verify: bool| {
        let sf = send_frame.take().unwrap();
        let sb = send_buf.take().unwrap();
        let rf = recv_frame.take().unwrap();
        let mut rb = recv_slot.take().unwrap();
        rb.filled = 0;

        io.recv_frame_with(server.as_raw_fd(), rb, OpOptions::default(), rf)
            .expect("submit recv_frame_with");
        io.send_vectored_frame_with(client.as_raw_fd(), sb, OpOptions::default(), sf)
            .expect("submit send_vectored_frame_with");

        let mut got_send = false;
        let mut got_recv = false;
        while !(got_send && got_recv) {
            assert!(Instant::now() < deadline, "round trip timed out");
            io.reap();
            io.pull(
                &mut |frame| match frame.header().id_hash() {
                    1 => {
                        let mut typed = frame.downcast::<RecvFrame>().expect("RecvFrame");
                        let done = typed.parts_mut().1.outcome.take().expect("IoDone");
                        let n = done.result.expect("recv ok");
                        if verify {
                            assert_eq!(n, EXPECTED.len());
                            assert_eq!(&done.buf.bytes[..n], EXPECTED);
                        }
                        recv_slot = Some(done.buf);
                        recv_frame = Some(typed);
                        got_recv = true;
                    }
                    2 => {
                        let mut typed = frame.downcast::<SendFrame>().expect("SendFrame");
                        let done = typed.parts_mut().1.outcome.take().expect("IoDoneVectored");
                        let n = done.result.expect("send ok");
                        if verify {
                            assert_eq!(n, EXPECTED.len());
                        }
                        send_buf = Some(done.buf);
                        send_frame = Some(typed);
                        got_send = true;
                    }
                    other => panic!("unexpected frame id {other}"),
                },
                &mut |_| false,
                u64::MAX,
            );
        }
        // Handle the unlikely TCP loopback split case without allocating if recv returned partial.
        while recv_slot.as_ref().unwrap().filled < EXPECTED.len() {
            let rb = recv_slot.take().unwrap();
            let already = rb.filled;
            let rf = recv_frame.take().unwrap();
            io.recv_frame_with(server.as_raw_fd(), rb, OpOptions::default(), rf)
                .expect("submit tail recv_frame_with");
            let mut done_tail = false;
            while !done_tail {
                assert!(Instant::now() < deadline, "tail recv timed out");
                io.reap();
                io.pull(
                    &mut |frame| {
                        let mut typed = frame.downcast::<RecvFrame>().expect("RecvFrame");
                        let mut done = typed.parts_mut().1.outcome.take().expect("IoDone");
                        let n = done.result.expect("tail recv ok");
                        done.buf.filled = already + n;
                        recv_slot = Some(done.buf);
                        recv_frame = Some(typed);
                        done_tail = true;
                    },
                    &mut |_| false,
                    u64::MAX,
                );
            }
        }
    };

    // Warm up the ring, op slab, and SPSC queue pool.
    for _ in 0..16 {
        round_trip(true);
    }
    assert_eq!(io.pending(), 0);

    const ROUNDS: usize = 200;
    let before = ALLOCATIONS.load(Ordering::Relaxed);
    for _ in 0..ROUNDS {
        round_trip(false);
    }
    let allocs = ALLOCATIONS.load(Ordering::Relaxed) - before;
    assert_eq!(
        allocs, 0,
        "steady-state recv_frame_with + send_vectored_frame_with ({ROUNDS} rounds) allocated {allocs} times"
    );
    assert_eq!(io.pending(), 0);
    io.complete_gracefully();
}
