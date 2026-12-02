//! Loopback integration tests for `IoFrame`, `OwnedSlice`, `VectoredBuf`, `send_vectored_with`,
//! `send_vectored_frame_with`, `recv_frame_with`, `send_frame_with`, `accept_frame_with`,
//! `connect_frame_with`, and `set_tcp_nodelay` across both `IoUring` and forced `Positional`.
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
#![allow(unsafe_code)]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "loopback integration tests open local sockets and read from peer threads"
)]

use std::io::{self, Read};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream};
use std::num::NonZeroU16;
use std::os::fd::{AsRawFd, RawFd};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use bytes::Bytes;
use euhedral_core::frames::{Frame, FrameBox, FrameHeader, TypedFrame};
use euhedral_core::generics::LatticeSource;
use euhedral_io::{
    AsyncIo, AsyncIoOptions, Cancelled, EcnCodepoint, INLINE_IO_SLICES, IoBackend, IoBuf, IoDone,
    IoDoneVectored, IoFrame, IoMemory, KtlsCipherInfo, KtlsProbe, LimitPassed, MAX_IO_SLICES,
    OpOptions, OwnedSlice, OwnedSock, TlsRecordType, TlsRecvDone, UdpGsoRejected, UdpRecvDone,
    UdpSendDone, UdpSendMeta, UdpSocketOptions, VectoredBuf,
};

struct OutcomeFrame<O> {
    outcome: Option<O>,
}

impl<O: Send + 'static> OutcomeFrame<O> {
    fn new(tag: u64) -> TypedFrame<Self> {
        TypedFrame::new(FrameHeader::new(tag), Self { outcome: None })
    }
}

impl<O: Send + 'static> Frame for OutcomeFrame<O> {}

impl<O: Send + 'static> IoFrame<O> for OutcomeFrame<O> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: O) {
        self.outcome = Some(outcome);
    }
}

fn backends_with(send_piece: usize) -> Vec<Arc<AsyncIo>> {
    let mut out = Vec::new();
    let default_io = AsyncIo::open_with_options(AsyncIoOptions {
        send_piece,
        ..AsyncIoOptions::default()
    })
    .expect("open default AsyncIo");
    out.push(default_io);

    let positional_io = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        send_piece,
        ..AsyncIoOptions::default()
    })
    .expect("open positional AsyncIo");
    assert_eq!(positional_io.backend(), IoBackend::Positional);
    out.push(positional_io);
    out
}

fn pull_until(io: &AsyncIo, count: usize) -> Vec<FrameBox> {
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut frames = Vec::with_capacity(count);
    while frames.len() < count {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for {count} completions on {:?}",
            io.backend()
        );
        io.reap();
        io.pull(&mut |f| frames.push(f), &mut |_| false, u64::MAX);
    }
    frames
}

fn get_tcp_nodelay(fd: RawFd) -> io::Result<bool> {
    let mut val: libc::c_int = 0;
    let mut len = size_of::<libc::c_int>() as libc::socklen_t;
    // SAFETY: `val` is a valid writable `c_int` and `len` holds its byte size.
    let rc = unsafe {
        libc::getsockopt(
            fd,
            libc::IPPROTO_TCP,
            libc::TCP_NODELAY,
            std::ptr::from_mut(&mut val).cast(),
            &raw mut len,
        )
    };
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(val != 0)
    }
}

#[test]
fn accept_connect_send_recv_frame_with_over_loopback() {
    for io in backends_with(euhedral_io::DEFAULT_PIECE) {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
        let addr: SocketAddr = listener.local_addr().expect("listener addr");
        let client_sock = io.socket_for(addr).expect("socket_for");

        let accept_frame = OutcomeFrame::<io::Result<OwnedSock>>::new(1);
        let connect_frame = OutcomeFrame::<io::Result<()>>::new(2);

        io.accept_frame_with(listener.as_raw_fd(), OpOptions::default(), accept_frame)
            .expect("submit accept_frame_with");
        io.connect_frame_with(
            client_sock.as_raw_fd(),
            addr,
            OpOptions::default(),
            connect_frame,
        )
        .expect("submit connect_frame_with");

        let frames = pull_until(&io, 2);
        let mut accepted: Option<OwnedSock> = None;
        let mut connected = false;
        for frame in frames {
            match frame.header().id_hash() {
                1 => {
                    let typed = frame
                        .downcast::<OutcomeFrame<io::Result<OwnedSock>>>()
                        .expect("accept frame type");
                    accepted = Some(typed.into_inner().1.outcome.unwrap().expect("accept ok"));
                }
                2 => {
                    let typed = frame
                        .downcast::<OutcomeFrame<io::Result<()>>>()
                        .expect("connect frame type");
                    typed.into_inner().1.outcome.unwrap().expect("connect ok");
                    connected = true;
                }
                other => panic!("unexpected frame id {other}"),
            }
        }
        assert!(connected);
        let server_sock = accepted.expect("accepted socket");

        // Toggle TCP_NODELAY on the connected socket and verify via getsockopt.
        io.set_tcp_nodelay(client_sock.as_raw_fd(), true)
            .expect("enable nodelay");
        assert!(get_tcp_nodelay(client_sock.as_raw_fd()).unwrap());
        io.set_tcp_nodelay(client_sock.as_raw_fd(), false)
            .expect("disable nodelay");
        assert!(!get_tcp_nodelay(client_sock.as_raw_fd()).unwrap());
        assert!(io.set_tcp_nodelay(-1, true).is_err());

        // send_frame_with + recv_frame_with.
        let payload = b"frame-based round trip".to_vec();
        let send_buf = IoBuf {
            filled: payload.len(),
            bytes: payload.clone(),
        };
        let recv_buf = IoBuf {
            bytes: vec![0; 64],
            filled: 0,
        };
        io.send_frame_with(
            client_sock.as_raw_fd(),
            send_buf,
            OpOptions::default(),
            OutcomeFrame::<IoDone>::new(3),
        )
        .expect("submit send_frame_with");
        io.recv_frame_with(
            server_sock.as_raw_fd(),
            recv_buf,
            OpOptions::default(),
            OutcomeFrame::<IoDone>::new(4),
        )
        .expect("submit recv_frame_with");

        let mut sent = false;
        let mut received = Vec::new();
        for frame in pull_until(&io, 2) {
            let tag = frame.header().id_hash();
            let done = frame
                .downcast::<OutcomeFrame<IoDone>>()
                .expect("IoDone frame")
                .into_inner()
                .1
                .outcome
                .unwrap();
            match tag {
                3 => {
                    assert_eq!(done.result.unwrap(), payload.len());
                    sent = true;
                }
                4 => {
                    let n = done.result.unwrap();
                    assert_eq!(done.buf.filled, n);
                    received.extend_from_slice(&done.buf.bytes[..n]);
                }
                other => panic!("unexpected tag {other}"),
            }
        }
        assert!(sent);
        while received.len() < payload.len() {
            io.recv_frame_with(
                server_sock.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 64],
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<IoDone>::new(5),
            )
            .expect("submit follow-up recv_frame_with");
            let frame = pull_until(&io, 1).pop().unwrap();
            let done = frame
                .downcast::<OutcomeFrame<IoDone>>()
                .unwrap()
                .into_inner()
                .1
                .outcome
                .unwrap();
            let n = done.result.unwrap();
            received.extend_from_slice(&done.buf.bytes[..n]);
        }
        assert_eq!(received, payload);
        assert_eq!(io.pending(), 0);
    }
}

struct TrackedRegion {
    bytes: Vec<u8>,
    drops: Arc<AtomicUsize>,
}

impl Drop for TrackedRegion {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}

// SAFETY: `Vec<u8>` owns a stable heap allocation that does not move or uniquely retag on move.
unsafe impl IoMemory for TrackedRegion {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.bytes.as_mut_ptr()
    }

    fn len(&self) -> usize {
        self.bytes.len()
    }
}

#[test]
fn send_vectored_inline_overflow_io_memory_and_piece_clamping() {
    // Use tiny send_piece = 7 to exercise multi-piece clamping across slice boundaries on both
    // IoUring and Positional.
    for io in backends_with(7) {
        for slice_count in [
            3usize,
            INLINE_IO_SLICES,
            INLINE_IO_SLICES + 4,
            MAX_IO_SLICES,
        ] {
            let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
            let addr = listener.local_addr().expect("addr");
            let client = TcpStream::connect(addr).expect("connect client");
            let (mut server, _) = listener.accept().expect("accept server");

            let drops = Arc::new(AtomicUsize::new(0));
            let mut vbuf = VectoredBuf::new();
            let mut expected = Vec::new();
            for i in 0..slice_count {
                let len = (i % 9) + 1;
                let data: Vec<u8> = (0..len).map(|j| ((i * 13 + j) & 0xFF) as u8).collect();
                expected.extend_from_slice(&data);
                let slice = if i % 2 == 0 {
                    OwnedSlice::from_bytes(Bytes::from(data))
                } else {
                    OwnedSlice::from_io_memory(TrackedRegion {
                        bytes: data,
                        drops: drops.clone(),
                    })
                };
                vbuf.push(slice).expect("within MAX_IO_SLICES");
            }
            let io_mem_count = slice_count / 2;
            let expected_len = expected.len();

            // Read on a peer thread so TCP buffers never stall even for larger totals.
            let reader = thread::spawn(move || {
                let mut got = vec![0u8; expected_len];
                server.read_exact(&mut got).expect("read_exact");
                got
            });

            // Alternate between closure `send_vectored_with` and frame `send_vectored_frame_with`.
            let returned_buf = if slice_count % 2 == 0 {
                let frame = OutcomeFrame::<IoDoneVectored>::new(slice_count as u64);
                io.send_vectored_frame_with(client.as_raw_fd(), vbuf, OpOptions::default(), frame)
                    .expect("submit send_vectored_frame_with");
                let out = pull_until(&io, 1).pop().unwrap();
                let done = out
                    .downcast::<OutcomeFrame<IoDoneVectored>>()
                    .expect("IoDoneVectored frame")
                    .into_inner()
                    .1
                    .outcome
                    .unwrap();
                assert_eq!(done.result.unwrap(), expected_len);
                done.buf
            } else {
                struct DoneHolder(Option<IoDoneVectored>);
                impl Frame for DoneHolder {}
                io.send_vectored_with(
                    client.as_raw_fd(),
                    vbuf,
                    OpOptions::default(),
                    Box::new(move |done| {
                        FrameBox::new(FrameHeader::new(slice_count as u64), DoneHolder(Some(done)))
                    }),
                )
                .expect("submit send_vectored_with");
                let out = pull_until(&io, 1).pop().unwrap();
                let done = out
                    .downcast::<DoneHolder>()
                    .expect("DoneHolder")
                    .into_inner()
                    .1
                    .0
                    .unwrap();
                assert_eq!(done.result.unwrap(), expected_len);
                done.buf
            };

            assert_eq!(returned_buf.len(), slice_count);
            assert_eq!(returned_buf.total_bytes(), expected_len);
            assert_eq!(drops.load(Ordering::Relaxed), 0);
            drop(returned_buf);
            assert_eq!(drops.load(Ordering::Relaxed), io_mem_count);

            let got = reader.join().expect("reader thread");
            assert_eq!(got, expected);
            assert_eq!(io.pending(), 0);
        }
    }
}

#[test]
fn cancel_recv_frame_with_returns_cancelled_and_reusable_frame() {
    for io in backends_with(euhedral_io::DEFAULT_PIECE) {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
        let addr = listener.local_addr().expect("addr");
        let client = TcpStream::connect(addr).expect("connect client");
        let (_server, _) = listener.accept().expect("accept server");

        let id = io
            .recv_frame_with(
                client.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 32],
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<IoDone>::new(77),
            )
            .expect("submit recv_frame_with");

        io.cancel(id);
        let frame = pull_until(&io, 1).pop().unwrap();
        assert_eq!(frame.header().id_hash(), 77);
        let done = frame
            .downcast::<OutcomeFrame<IoDone>>()
            .unwrap()
            .into_inner()
            .1
            .outcome
            .unwrap();
        let err = done.result.expect_err("cancelled recv must error");
        assert!(Cancelled::is(&err), "expected Cancelled, got {err:?}");
        assert_eq!(done.buf.bytes.len(), 32);
        assert_eq!(done.buf.filled, 0);
        assert_eq!(io.pending(), 0);
    }
}

#[test]
fn zero_limit_recv_frame_with_on_silent_peer_ends_with_limit_passed() {
    for io in backends_with(euhedral_io::DEFAULT_PIECE) {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
        let addr = listener.local_addr().expect("addr");
        let client = TcpStream::connect(addr).expect("connect client");
        let (_server, _) = listener.accept().expect("accept server");

        io.recv_frame_with(
            client.as_raw_fd(),
            IoBuf {
                bytes: vec![0; 16],
                filled: 0,
            },
            OpOptions {
                limit: Some(Duration::ZERO),
            },
            OutcomeFrame::<IoDone>::new(88),
        )
        .expect("submit limited recv_frame_with");

        let frame = pull_until(&io, 1).pop().unwrap();
        assert_eq!(frame.header().id_hash(), 88);
        let done = frame
            .downcast::<OutcomeFrame<IoDone>>()
            .unwrap()
            .into_inner()
            .1
            .outcome
            .unwrap();
        let err = done
            .result
            .expect_err("zero-limit recv on silent peer must time out");
        assert!(
            LimitPassed::is(&err),
            "expected LimitPassed on {:?}, got {err:?}",
            io.backend()
        );
        assert_eq!(done.buf.bytes.len(), 16);
        assert_eq!(done.buf.filled, 0);
        assert_eq!(io.pending(), 0);
    }
}

fn local_sock_addr(fd: RawFd) -> SocketAddr {
    // SAFETY: `sockaddr_storage` is plain old data; all zeros is valid.
    let mut storage: libc::sockaddr_storage = unsafe { std::mem::zeroed() };
    let mut len = size_of::<libc::sockaddr_storage>() as libc::socklen_t;
    // SAFETY: `storage` is writable for `len` bytes.
    let rc =
        unsafe { libc::getsockname(fd, std::ptr::from_mut(&mut storage).cast(), &raw mut len) };
    assert_eq!(rc, 0, "getsockname failed: {}", io::Error::last_os_error());
    match i32::from(storage.ss_family) {
        libc::AF_INET => {
            // SAFETY: `AF_INET` storage holds `sockaddr_in`.
            let sin = unsafe { *std::ptr::from_ref(&storage).cast::<libc::sockaddr_in>() };
            SocketAddr::from((
                Ipv4Addr::from(sin.sin_addr.s_addr.to_ne_bytes()),
                u16::from_be(sin.sin_port),
            ))
        }
        libc::AF_INET6 => {
            // SAFETY: `AF_INET6` storage holds `sockaddr_in6`.
            let sin6 = unsafe { *std::ptr::from_ref(&storage).cast::<libc::sockaddr_in6>() };
            SocketAddr::from((
                Ipv6Addr::from(sin6.sin6_addr.s6_addr),
                u16::from_be(sin6.sin6_port),
            ))
        }
        other => panic!("unexpected family {other}"),
    }
}

#[test]
fn udp_bind_send_recv_pktinfo_ecn_gso_and_refusals_over_loopback() {
    for io in backends_with(euhedral_io::DEFAULT_PIECE) {
        let (sock_a, caps_a) = io
            .udp_socket_bind("127.0.0.1:0".parse().unwrap(), UdpSocketOptions::default())
            .expect("bind UDP v4 A");
        let (sock_b, caps_b) = io
            .udp_socket_bind("127.0.0.1:0".parse().unwrap(), UdpSocketOptions::default())
            .expect("bind UDP v4 B");
        let addr_a = local_sock_addr(sock_a.as_raw_fd());
        let addr_b = local_sock_addr(sock_b.as_raw_fd());

        // Refusal: filled > bytes.len() and empty GSO send return frame + buf untouched.
        let bad_frame = OutcomeFrame::<UdpSendDone>::new(901);
        let refused = io
            .send_udp_frame_with(
                sock_a.as_raw_fd(),
                IoBuf {
                    bytes: vec![1, 2],
                    filled: 3,
                },
                UdpSendMeta {
                    peer: addr_b,
                    local_ip: None,
                    ecn: None,
                    gso_stride: None,
                },
                OpOptions::default(),
                bad_frame,
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.bytes, vec![1, 2]);
        assert_eq!(refused.then.header().id_hash(), 901);

        let gso_empty = OutcomeFrame::<UdpSendDone>::new(902);
        let refused = io
            .send_udp_frame_with(
                sock_a.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 16],
                    filled: 0,
                },
                UdpSendMeta {
                    peer: addr_b,
                    local_ip: None,
                    ecn: None,
                    gso_stride: NonZeroU16::new(1200),
                },
                OpOptions::default(),
                gso_empty,
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.then.header().id_hash(), 902);

        // IPv4 send + recv with PKTINFO and ECN via *_frame_with.
        let payload = b"udp-v4-pktinfo-ecn".to_vec();
        io.recv_udp_frame_with(
            sock_b.as_raw_fd(),
            IoBuf {
                bytes: vec![0; 256],
                filled: 0,
            },
            OpOptions::default(),
            OutcomeFrame::<UdpRecvDone>::new(10),
        )
        .expect("submit recv_udp_frame_with");
        io.send_udp_frame_with(
            sock_a.as_raw_fd(),
            IoBuf {
                filled: payload.len(),
                bytes: payload.clone(),
            },
            UdpSendMeta {
                peer: addr_b,
                local_ip: Some(IpAddr::V4(Ipv4Addr::LOCALHOST)),
                ecn: Some(EcnCodepoint::Ect0),
                gso_stride: None,
            },
            OpOptions::default(),
            OutcomeFrame::<UdpSendDone>::new(11),
        )
        .expect("submit send_udp_frame_with");

        let mut got_send = false;
        let mut got_recv = false;
        for frame in pull_until(&io, 2) {
            match frame.header().id_hash() {
                10 => {
                    let done = frame
                        .downcast::<OutcomeFrame<UdpRecvDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    let meta = done.result.expect("recv_udp ok");
                    assert_eq!(meta.peer, addr_a);
                    assert_eq!(meta.bytes_received, payload.len());
                    assert_eq!(meta.gro_stride, payload.len() as u16);
                    assert_eq!(&done.buf.bytes[..done.buf.filled], payload.as_slice());
                    if caps_b.pktinfo_supported {
                        assert_eq!(meta.local_ip, Some(IpAddr::V4(Ipv4Addr::LOCALHOST)));
                    }
                    if caps_b.ecn_supported {
                        assert_eq!(meta.ecn, Some(EcnCodepoint::Ect0));
                    }
                    got_recv = true;
                }
                11 => {
                    let done = frame
                        .downcast::<OutcomeFrame<UdpSendDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    assert_eq!(done.result.expect("send_udp ok"), payload.len());
                    got_send = true;
                }
                other => panic!("unexpected tag {other}"),
            }
        }
        assert!(got_send && got_recv);

        // GSO batch test (gracefully gated if kernel reports max_gso_segments <= 1 or loopback
        // rejects GSO with UdpGsoRejected).
        if caps_a.max_gso_segments > 1 {
            let batch_len = 2400usize;
            let batch: Vec<u8> = (0..batch_len).map(|i| (i & 0xFF) as u8).collect();
            io.send_udp_frame_with(
                sock_a.as_raw_fd(),
                IoBuf {
                    filled: batch_len,
                    bytes: batch.clone(),
                },
                UdpSendMeta {
                    peer: addr_b,
                    local_ip: None,
                    ecn: Some(EcnCodepoint::Ect1),
                    gso_stride: NonZeroU16::new(1200),
                },
                OpOptions::default(),
                OutcomeFrame::<UdpSendDone>::new(12),
            )
            .expect("submit GSO send_udp_frame_with");
            let send_frame = pull_until(&io, 1).pop().unwrap();
            let send_done = send_frame
                .downcast::<OutcomeFrame<UdpSendDone>>()
                .unwrap()
                .into_inner()
                .1
                .outcome
                .unwrap();
            match send_done.result {
                Ok(sent) => {
                    assert_eq!(sent, batch_len);
                    let mut received = Vec::with_capacity(batch_len);
                    while received.len() < batch_len {
                        io.recv_udp_frame_with(
                            sock_b.as_raw_fd(),
                            IoBuf {
                                bytes: vec![0; 4096],
                                filled: 0,
                            },
                            OpOptions::default(),
                            OutcomeFrame::<UdpRecvDone>::new(13),
                        )
                        .expect("submit GSO recv");
                        let rf = pull_until(&io, 1).pop().unwrap();
                        let rd = rf
                            .downcast::<OutcomeFrame<UdpRecvDone>>()
                            .unwrap()
                            .into_inner()
                            .1
                            .outcome
                            .unwrap();
                        let rmeta = rd.result.expect("GSO recv ok");
                        received.extend_from_slice(&rd.buf.bytes[..rmeta.bytes_received]);
                    }
                    assert_eq!(received, batch);
                }
                Err(err) => {
                    assert!(
                        UdpGsoRejected::is(&err),
                        "unexpected GSO error on {:?}: {err:?}",
                        io.backend()
                    );
                }
            }
        }

        // IPv6 loopback test when IPv6 loopback is available on the host.
        if let (Ok((v6_a, _)), Ok((v6_b, v6_caps_b))) = (
            io.udp_socket_bind("[::1]:0".parse().unwrap(), UdpSocketOptions::default()),
            io.udp_socket_bind("[::1]:0".parse().unwrap(), UdpSocketOptions::default()),
        ) {
            let v6_addr_a = local_sock_addr(v6_a.as_raw_fd());
            let v6_addr_b = local_sock_addr(v6_b.as_raw_fd());
            let msg = b"udp-v6-ecn".to_vec();
            io.recv_udp_frame_with(
                v6_b.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 128],
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<UdpRecvDone>::new(20),
            )
            .expect("submit v6 recv");
            io.send_udp_frame_with(
                v6_a.as_raw_fd(),
                IoBuf {
                    filled: msg.len(),
                    bytes: msg.clone(),
                },
                UdpSendMeta {
                    peer: v6_addr_b,
                    local_ip: Some(IpAddr::V6(Ipv6Addr::LOCALHOST)),
                    ecn: Some(EcnCodepoint::Ce),
                    gso_stride: None,
                },
                OpOptions::default(),
                OutcomeFrame::<UdpSendDone>::new(21),
            )
            .expect("submit v6 send");

            for frame in pull_until(&io, 2) {
                if frame.header().id_hash() == 20 {
                    let done = frame
                        .downcast::<OutcomeFrame<UdpRecvDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    let meta = done.result.expect("v6 recv ok");
                    assert_eq!(meta.peer, v6_addr_a);
                    assert_eq!(&done.buf.bytes[..meta.bytes_received], msg.as_slice());
                    if v6_caps_b.pktinfo_supported {
                        assert_eq!(meta.local_ip, Some(IpAddr::V6(Ipv6Addr::LOCALHOST)));
                    }
                    if v6_caps_b.ecn_supported {
                        assert_eq!(meta.ecn, Some(EcnCodepoint::Ce));
                    }
                }
            }
        }

        // Dual-stack IPv6 <-> IPv4 loopback test verifying IPv4-mapped IPv6 peer ECN + PKTINFO.
        if let (Ok((dual_sock, dual_caps)), Ok((v4_peer, v4_peer_caps))) = (
            io.udp_socket_bind(
                "[::]:0".parse().unwrap(),
                UdpSocketOptions {
                    dual_stack: true,
                    ..UdpSocketOptions::default()
                },
            ),
            io.udp_socket_bind("127.0.0.1:0".parse().unwrap(), UdpSocketOptions::default()),
        ) {
            let dual_port = local_sock_addr(dual_sock.as_raw_fd()).port();
            let dual_v4_target = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), dual_port);
            let req = b"v4-to-dual".to_vec();
            io.recv_udp_frame_with(
                dual_sock.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 128],
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<UdpRecvDone>::new(30),
            )
            .expect("submit dual recv");
            io.send_udp_frame_with(
                v4_peer.as_raw_fd(),
                IoBuf {
                    filled: req.len(),
                    bytes: req.clone(),
                },
                UdpSendMeta {
                    peer: dual_v4_target,
                    local_ip: Some(IpAddr::V4(Ipv4Addr::LOCALHOST)),
                    ecn: Some(EcnCodepoint::Ect1),
                    gso_stride: None,
                },
                OpOptions::default(),
                OutcomeFrame::<UdpSendDone>::new(31),
            )
            .expect("submit v4->dual send");

            let mut mapped_sender = None;
            let mut mapped_local = None;
            for frame in pull_until(&io, 2) {
                if frame.header().id_hash() == 30 {
                    let done = frame
                        .downcast::<OutcomeFrame<UdpRecvDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    let meta = done.result.expect("dual recv ok");
                    assert_eq!(&done.buf.bytes[..meta.bytes_received], req.as_slice());
                    if dual_caps.ecn_supported {
                        assert_eq!(meta.ecn, Some(EcnCodepoint::Ect1));
                    }
                    mapped_sender = Some(meta.peer);
                    mapped_local = meta.local_ip;
                }
            }
            let reply_peer = mapped_sender.expect("dual recv saw mapped peer");
            assert!(
                matches!(reply_peer.ip(), IpAddr::V6(v6) if v6.to_ipv4_mapped() == Some(Ipv4Addr::LOCALHOST)),
                "expected IPv4-mapped IPv6 peer, got {reply_peer}"
            );

            // Reply from dual-stack socket to the IPv4-mapped IPv6 peer with ECN + local_ip.
            let reply = b"dual-to-v4".to_vec();
            io.recv_udp_frame_with(
                v4_peer.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 128],
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<UdpRecvDone>::new(32),
            )
            .expect("submit v4 reply recv");
            io.send_udp_frame_with(
                dual_sock.as_raw_fd(),
                IoBuf {
                    filled: reply.len(),
                    bytes: reply.clone(),
                },
                UdpSendMeta {
                    peer: reply_peer,
                    local_ip: mapped_local,
                    ecn: Some(EcnCodepoint::Ect0),
                    gso_stride: None,
                },
                OpOptions::default(),
                OutcomeFrame::<UdpSendDone>::new(33),
            )
            .expect("submit dual->v4 reply");

            for frame in pull_until(&io, 2) {
                if frame.header().id_hash() == 32 {
                    let done = frame
                        .downcast::<OutcomeFrame<UdpRecvDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    let meta = done.result.expect("v4 reply recv ok");
                    assert_eq!(&done.buf.bytes[..meta.bytes_received], reply.as_slice());
                    if v4_peer_caps.ecn_supported {
                        assert_eq!(meta.ecn, Some(EcnCodepoint::Ect0));
                    }
                }
            }
        }

        assert_eq!(io.pending(), 0);
    }
}

#[test]
fn ktls_probe_attach_refusals_and_live_loopback_roundtrip_on_uring_and_positional() {
    let io_uring = AsyncIo::open_with_options(AsyncIoOptions::default()).expect("open default");
    let io_pos = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        ..AsyncIoOptions::default()
    })
    .expect("open positional");

    // 1. ktls_probe is cached and consistent across instances.
    let probe = io_uring.ktls_probe();
    assert_eq!(probe, io_pos.ktls_probe());

    // 2. attach_ktls_ulp on an unconnected TCP socket fails cleanly without panicking.
    let unconnected = io_uring
        .socket_for("127.0.0.1:80".parse().unwrap())
        .expect("create unconnected tcp socket");
    assert!(io_uring.attach_ktls_ulp(&unconnected).is_err());

    // 3. On both IoUring and Positional, exercise TCP connect -> attach_ktls_ulp -> configure_ktls.
    let engines = if io_uring.backend() == IoBackend::IoUring {
        vec![io_uring, io_pos]
    } else {
        vec![io_pos]
    };

    for io in engines {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().expect("listener addr");
        let client_sock = io.socket_for(addr).expect("create client tcp socket");

        io.accept_frame_with(
            listener.as_raw_fd(),
            OpOptions::default(),
            OutcomeFrame::<io::Result<OwnedSock>>::new(100),
        )
        .expect("submit accept");
        io.connect_frame_with(
            client_sock.as_raw_fd(),
            addr,
            OpOptions::default(),
            OutcomeFrame::<io::Result<()>>::new(101),
        )
        .expect("submit connect");

        let mut server_sock = None;
        for frame in pull_until(&io, 2) {
            match frame.header().id_hash() {
                100 => {
                    let done = frame
                        .downcast::<OutcomeFrame<io::Result<OwnedSock>>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    server_sock = Some(done.expect("accept ok"));
                }
                101 => {
                    let done = frame
                        .downcast::<OutcomeFrame<io::Result<()>>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    done.expect("connect ok");
                }
                other => panic!("unexpected frame {other}"),
            }
        }
        let server_sock = server_sock.expect("accepted server socket");

        let (use_tls13, live_supported) = match probe {
            KtlsProbe::Supported {
                tls13_gcm: true, ..
            } => (true, true),
            KtlsProbe::Supported {
                tls12_gcm: true, ..
            } => (false, true),
            _ => (false, false),
        };

        if !live_supported {
            let c2s = KtlsCipherInfo::tls13_aes128_gcm([0x11; 16], [0x22; 4], [0x33; 8], 0);
            let s2c = KtlsCipherInfo::tls13_aes128_gcm([0x44; 16], [0x55; 4], [0x66; 8], 0);
            let (_err, returned) = io
                .configure_ktls(client_sock, c2s, s2c)
                .expect_err("configure_ktls fails without ULP");
            assert!(returned.as_raw_fd() >= 0);
            assert_eq!(io.pending(), 0);
            continue;
        }

        io.attach_ktls_ulp(&client_sock)
            .expect("attach_ktls_ulp on client");
        io.attach_ktls_ulp(&server_sock)
            .expect("attach_ktls_ulp on server");

        let mk_cipher = |key: [u8; 16], salt: [u8; 4], iv: [u8; 8]| {
            if use_tls13 {
                KtlsCipherInfo::tls13_aes128_gcm(key, salt, iv, 0)
            } else {
                KtlsCipherInfo::tls12_aes128_gcm(key, salt, iv, 0)
            }
        };
        let c2s_key = [0x11; 16];
        let c2s_salt = [0x22; 4];
        let c2s_iv = [0x33; 8];
        let s2c_key = [0x44; 16];
        let s2c_salt = [0x55; 4];
        let s2c_iv = [0x66; 8];

        let client_ktls = io
            .configure_ktls(
                client_sock,
                mk_cipher(c2s_key, c2s_salt, c2s_iv),
                mk_cipher(s2c_key, s2c_salt, s2c_iv),
            )
            .expect("configure_ktls client");
        let server_ktls = io
            .configure_ktls(
                server_sock,
                mk_cipher(s2c_key, s2c_salt, s2c_iv),
                mk_cipher(c2s_key, c2s_salt, c2s_iv),
            )
            .expect("configure_ktls server");

        assert_eq!(
            client_ktls.local_addr().expect("client local_addr"),
            server_ktls.peer_addr().expect("server peer_addr")
        );
        assert_eq!(
            client_ktls.peer_addr().expect("client peer_addr"),
            server_ktls.local_addr().expect("server local_addr")
        );

        // Verify entry refusal contracts return (then, buf) untouched.
        let refused_recv = io
            .recv_tls_frame_with(
                &server_ktls,
                IoBuf {
                    bytes: Vec::new(),
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<TlsRecvDone>::new(900),
            )
            .unwrap_err();
        assert_eq!(refused_recv.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused_recv.then.header().id_hash(), 900);

        let refused_ctrl = io
            .send_tls_control_frame_with(
                &client_ktls,
                TlsRecordType::ALERT,
                IoBuf {
                    bytes: vec![1, 0],
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<IoDone>::new(901),
            )
            .unwrap_err();
        assert_eq!(refused_ctrl.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused_ctrl.then.header().id_hash(), 901);
        assert_eq!(refused_ctrl.buf.bytes, vec![1, 0]);

        // Vectored application-data TX directly into &KtlsSock (AsTxSock) -> recv_tls_frame_with.
        let mut vbuf = VectoredBuf::new();
        vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(
            b"HTTP/1.1 200 OK\r\n",
        )))
        .expect("push slice 1");
        vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(
            b"Content-Length: 5\r\n\r\nhello",
        )))
        .expect("push slice 2");
        let expected_app = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello";

        io.recv_tls_frame_with(
            &server_ktls,
            IoBuf {
                bytes: vec![0u8; 256],
                filled: 0,
            },
            OpOptions::default(),
            OutcomeFrame::<TlsRecvDone>::new(200),
        )
        .expect("submit recv_tls_frame_with");
        io.send_vectored_frame_with(
            &client_ktls,
            vbuf,
            OpOptions::default(),
            OutcomeFrame::<IoDoneVectored>::new(201),
        )
        .expect("submit send_vectored_frame_with on &KtlsSock");

        let mut app_received = Vec::new();
        for frame in pull_until(&io, 2) {
            match frame.header().id_hash() {
                200 => {
                    let done = frame
                        .downcast::<OutcomeFrame<TlsRecvDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    let (n, record_type) = done.result.expect("recv_tls ok");
                    assert_eq!(record_type, TlsRecordType::APPLICATION_DATA);
                    assert_eq!(done.buf.filled, n);
                    app_received.extend_from_slice(&done.buf.bytes[..n]);
                }
                201 => {
                    let done = frame
                        .downcast::<OutcomeFrame<IoDoneVectored>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    assert_eq!(done.result.expect("vectored send ok"), expected_app.len());
                }
                other => panic!("unexpected frame {other}"),
            }
        }
        while app_received.len() < expected_app.len() {
            io.recv_tls_frame_with(
                &server_ktls,
                IoBuf {
                    bytes: vec![0u8; 256],
                    filled: 0,
                },
                OpOptions::default(),
                OutcomeFrame::<TlsRecvDone>::new(202),
            )
            .expect("submit follow-up recv_tls");
            let frame = pull_until(&io, 1).pop().unwrap();
            let done = frame
                .downcast::<OutcomeFrame<TlsRecvDone>>()
                .unwrap()
                .into_inner()
                .1
                .outcome
                .unwrap();
            let (n, record_type) = done.result.expect("follow-up recv_tls ok");
            assert_eq!(record_type, TlsRecordType::APPLICATION_DATA);
            assert!(n > 0);
            app_received.extend_from_slice(&done.buf.bytes[..n]);
        }
        assert_eq!(app_received.as_slice(), expected_app);

        // Outbound TLS control record (ALERT close_notify [1, 0]) -> recv_tls_frame_with.
        io.recv_tls_frame_with(
            &server_ktls,
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            },
            OpOptions::default(),
            OutcomeFrame::<TlsRecvDone>::new(203),
        )
        .expect("submit alert recv_tls");
        io.send_tls_control_frame_with(
            &client_ktls,
            TlsRecordType::ALERT,
            IoBuf {
                bytes: vec![1, 0],
                filled: 2,
            },
            OpOptions::default(),
            OutcomeFrame::<IoDone>::new(204),
        )
        .expect("submit send_tls_control_frame_with");

        for frame in pull_until(&io, 2) {
            match frame.header().id_hash() {
                203 => {
                    let done = frame
                        .downcast::<OutcomeFrame<TlsRecvDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    let (n, record_type) = done.result.expect("recv alert ok");
                    assert_eq!(record_type, TlsRecordType::ALERT);
                    assert_eq!(n, 2);
                    assert_eq!(&done.buf.bytes[..2], &[1, 0]);
                }
                204 => {
                    let done = frame
                        .downcast::<OutcomeFrame<IoDone>>()
                        .unwrap()
                        .into_inner()
                        .1
                        .outcome
                        .unwrap();
                    assert_eq!(done.result.expect("send alert ok"), 2);
                }
                other => panic!("unexpected frame {other}"),
            }
        }

        // Clean TCP EOF after closing client_ktls completes with Ok((0, APPLICATION_DATA)).
        drop(client_ktls);
        io.recv_tls_with(
            &server_ktls,
            IoBuf {
                bytes: vec![0u8; 64],
                filled: 0,
            },
            OpOptions::default(),
            Box::new(|done| {
                let mut frame = OutcomeFrame::<TlsRecvDone>::new(205);
                frame.parts_mut().1.outcome = Some(done);
                frame.into_box()
            }),
        )
        .expect("submit eof recv_tls_with");
        let eof_frame = pull_until(&io, 1).pop().unwrap();
        let eof_done = eof_frame
            .downcast::<OutcomeFrame<TlsRecvDone>>()
            .unwrap()
            .into_inner()
            .1
            .outcome
            .unwrap();
        assert_eq!(
            eof_done.result.expect("eof ok"),
            (0, TlsRecordType::APPLICATION_DATA)
        );
        assert_eq!(eof_done.buf.filled, 0);

        assert_eq!(io.pending(), 0);
    }
}
