//! `AsyncIo::tcp_conn_info` reads the kernel's view of a connected TCP socket.

#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "the test builds a real loopback pair with std sockets and reads them through AsyncIo"
)]

use std::io::{ErrorKind, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;

use euhedral_io::{AsyncIo, AsyncIoOptions};

#[test]
fn queued_bytes_grow_when_the_peer_stops_reading() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
    let mut client = TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (_server, _) = listener.accept().expect("accept");

    let idle = io.tcp_conn_info(client.as_raw_fd()).expect("idle info");
    assert_eq!(idle.queued_bytes, 0, "nothing was written yet");
    assert_eq!(idle.unsent_bytes.unwrap_or(0), 0, "nothing was written yet");

    // The peer never reads, so its receive window closes and unacknowledged bytes stay queued.
    client.set_nonblocking(true).expect("nonblocking client");
    let chunk = [0u8; 64 * 1024];
    loop {
        match client.write(&chunk) {
            Ok(_) => {}
            Err(err) if err.kind() == ErrorKind::WouldBlock => break,
            Err(err) => panic!("write failed: {err}"),
        }
    }
    let full = io.tcp_conn_info(client.as_raw_fd()).expect("full info");
    assert!(
        full.queued_bytes > 0,
        "bytes the peer never read stay queued"
    );
    assert!(
        full.unsent_bytes
            .is_none_or(|unsent| unsent <= full.queued_bytes),
        "the unsent bytes are part of the queued ones"
    );

    let not_a_socket = std::fs::File::open("/dev/null").expect("open file");
    assert!(
        io.tcp_conn_info(not_a_socket.as_raw_fd()).is_err(),
        "a file is not a TCP socket"
    );
}
