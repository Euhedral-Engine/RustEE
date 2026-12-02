//! A simulated [`Sys`]: a scripted completion port, ring and file system, so that the engine's
//! state machines run on any platform.
//!
//! Every call does its work at once (copying into the caller's buffer, appending to a socket's
//! sent bytes), records its result under the `OVERLAPPED`'s address, and queues the packet (or
//! ring completion). `hold` keeps completions back until `release`, so a test chooses when they
//! arrive. Scripts: a cap on the bytes a transfer moves, errors for the next call of a kind (at
//! the call, or at its completion), the ring's capabilities and submission-queue size.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io;
use std::net::{IpAddr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, PoisonError};

use super::super::udp::{UDP_CMSG_BYTES, UDP_CMSG_WORDS};
use super::super::{
    Create, DirEntry, DirEntryKind, EcnCodepoint, OpenSpec, TlsRecordType, UdpCapabilities,
    UdpSocketOptions,
};
use super::sys::{
    BuildError, Cqe, Handle, HandleMode, Overlapped, Packet, RingProbe, STATUS_CANCELLED,
    STATUS_END_OF_FILE, STATUS_PENDING, SockAddr, Sys, WIN_IP_ECN, WIN_IP_PKTINFO, WIN_IPPROTO_IP,
    WIN_IPPROTO_IPV6, WIN_IPPROTO_UDP, WIN_IPV6_ECN, WIN_IPV6_PKTINFO, WIN_MSG_CTRUNC,
    WIN_TLS_FLAG_CTRUNC, WIN_TLS_FLAG_HAS_RECORD_TYPE, WIN_UDP_COALESCED_INFO,
    WIN_UDP_SEND_MSG_SIZE, WsaBuf, WsaCmsgHdr, WsaMsg, push_win_cmsg,
};

/// The calls a script can make fail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Op {
    Read,
    Write,
    Send,
    Recv,
    SendTo,
    Accept,
    Connect,
}

struct SimFile {
    data: Vec<u8>,
    synchronous: bool,
    skips_port: bool,
}

/// Scripted incoming UDP datagram (or GRO coalesced batch) for `Sim::feed_udp`.
pub(super) struct SimUdpDatagram {
    pub data: Vec<u8>,
    pub peer: SocketAddr,
    pub local_ip: Option<IpAddr>,
    pub ecn: Option<EcnCodepoint>,
    pub gro_stride: Option<u16>,
    pub ctrunc: bool,
}

/// Recorded outbound UDP send captured by `Sim::send_udp`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SimUdpSent {
    pub data: Vec<u8>,
    pub peer: SocketAddr,
    pub local_ip: Option<IpAddr>,
    pub ecn: Option<EcnCodepoint>,
    pub gso_stride: Option<u16>,
}

/// Scripted incoming kTLS record for `Sim::feed_tls`.
pub(super) struct SimTlsRecord {
    pub data: Vec<u8>,
    pub record_type: Option<TlsRecordType>,
    pub ctrunc: bool,
}

#[derive(Default)]
struct SimSock {
    sent: Vec<u8>,
    incoming: VecDeque<u8>,
    udp_incoming: VecDeque<SimUdpDatagram>,
    udp_sent: Vec<SimUdpSent>,
    tls_incoming: VecDeque<SimTlsRecord>,
    tls_control_sent: Vec<(TlsRecordType, Vec<u8>)>,
    synchronous: bool,
    nodelay: Option<bool>,
}

#[derive(Clone, Copy)]
struct Built {
    write: bool,
    file: Handle,
    buf: usize,
    len: u32,
    offset: u64,
    user_data: usize,
}

#[derive(Default)]
struct SimRing {
    sq: Vec<Built>,
    cq: VecDeque<Cqe>,
}

#[derive(Default)]
struct State {
    next: usize,
    files: HashMap<Handle, SimFile>,
    socks: HashMap<Handle, SimSock>,
    fs: HashMap<PathBuf, Vec<u8>>,
    dirs: HashSet<PathBuf>,
    symlinks: HashMap<PathBuf, PathBuf>,
    port: VecDeque<Packet>,
    hold: bool,
    held_packets: Vec<(Packet, i32)>,
    /// Bytes a warning completion of a receive delivered.
    partial: usize,
    held_cqes: Vec<(Handle, Cqe)>,
    cap: usize,
    /// Per-call byte caps for upcoming writes (including `0` to simulate a zero-byte write).
    write_caps: VecDeque<usize>,
    /// Per-call byte caps for upcoming vectored sends (including `0` to simulate `WriteZero`).
    send_caps: VecDeque<usize>,
    /// Segment lengths passed to each `send_vectored` call (for piece-clamping assertions).
    vectored_windows: Vec<Vec<u32>>,
    fail_issue: VecDeque<(Op, io::Error)>,
    fail_result: VecDeque<(Op, io::Error)>,
    log: Vec<String>,
    probe: Option<RingProbe>,
    sq_limit: usize,
    rings: HashMap<Handle, SimRing>,
    associated: HashSet<Handle>,
    pool_fail: bool,
    closed_sockets: Vec<Handle>,
    fail_update: bool,
    fail_submits: u32,
    /// OS error codes whose status is a warning (a packet still follows a failed call).
    warnings: HashSet<i32>,
    /// Calls that report failure and also queue a packet (what a warning status does).
    fail_with_packet: VecDeque<(Op, i32)>,
    elsewhere: HashSet<Handle>,
    /// Handles whose `associate` fails with a scripted OS error code.
    associate_errors: HashMap<Handle, i32>,
    fail_ring_create: bool,
    /// The value the next handle the system makes takes (a closed handle's, as the system reuses them).
    mint: Option<Handle>,
    pop_error: Option<i32>,
    /// How many entries each ring submit handed over.
    submit_sizes: Vec<usize>,
    panic_next_open: bool,
    fail_accept_socket: Option<i32>,
    fail_bind_any: Option<i32>,
    /// The clock of [`Sys::now_ns`].
    clock: u64,
    /// Number of `Sys::rename_durable` calls observed.
    durable_renames: usize,
    /// Capabilities returned by `Sim::udp_socket_bind` (defaults to full support).
    udp_caps: Option<UdpCapabilities>,
    /// Rejects the next UDP send carrying a GSO stride with `WSAEINVAL` (10022).
    reject_next_gso: bool,
}

type Hook = std::sync::Arc<dyn Fn() + Send + Sync>;

pub(super) struct Sim {
    state: Mutex<State>,
    /// Runs in the middle of an asynchronous call, after the kernel finished it and before the
    /// call returns (the moment a poll on another thread could see its packet).
    hook: Mutex<Option<Hook>>,
    /// Runs at the start of every ring submit (before the entries are taken).
    submit_hook: Mutex<Option<Hook>>,
    /// Runs at the end of every `associate`, after its result was decided (the moment another
    /// thread's `associate` of the same handle is refused, and has not yet seen this one's end).
    associate_hook: Mutex<Option<Hook>>,
    /// Runs at the start of every `ring_create`.
    ring_hook: Mutex<Option<Hook>>,
}

fn hresult_for(error: &io::Error) -> i32 {
    match error.raw_os_error() {
        Some(code) => (0x8007_0000u32 | (code as u32 & 0xffff)) as i32,
        None => 0x8000_4005u32 as i32,
    }
}

impl Sim {
    pub(super) fn new() -> Self {
        Self {
            state: Mutex::new(State {
                next: 0x100,
                sq_limit: usize::MAX,
                ..State::default()
            }),
            hook: Mutex::new(None),
            submit_hook: Mutex::new(None),
            associate_hook: Mutex::new(None),
            ring_hook: Mutex::new(None),
        }
    }

    fn s(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    // ---- scripting

    /// A file of `data`, opened for overlapped I/O.
    pub(super) fn file(&self, data: &[u8]) -> Handle {
        self.add_file(data, false)
    }

    /// A file of `data` opened without overlapped I/O.
    pub(super) fn synchronous_file(&self, data: &[u8]) -> Handle {
        self.add_file(data, true)
    }

    fn add_file(&self, data: &[u8], synchronous: bool) -> Handle {
        let mut s = self.s();
        s.next += 1;
        let handle = s.next;
        s.files.insert(
            handle,
            SimFile {
                data: data.to_vec(),
                synchronous,
                skips_port: false,
            },
        );
        handle
    }

    /// A file whose handle skips the port on success.
    pub(super) fn skipping_file(&self, data: &[u8]) -> Handle {
        let handle = self.add_file(data, false);
        self.s().files.get_mut(&handle).unwrap().skips_port = true;
        handle
    }

    /// A socket opened without overlapped I/O.
    pub(super) fn synchronous_sock(&self) -> Handle {
        let handle = self.sock();
        self.s().socks.get_mut(&handle).unwrap().synchronous = true;
        handle
    }

    /// `handle` already belongs to another completion port.
    pub(super) fn joined_elsewhere(&self, handle: Handle) {
        self.s().elsewhere.insert(handle);
    }

    /// `associate` on `handle` fails with OS error `code` (0 clears it).
    pub(super) fn fail_associate(&self, handle: Handle, code: i32) {
        let mut s = self.s();
        if code == 0 {
            s.associate_errors.remove(&handle);
        } else {
            s.associate_errors.insert(handle, code);
        }
    }

    /// The handle is closed and its value given to a new one, which belongs to no port, or (with `elsewhere`) to
    /// another completion port.
    pub(super) fn reuse(&self, handle: Handle, elsewhere: bool) {
        let mut s = self.s();
        s.associated.remove(&handle);
        if elsewhere {
            s.elsewhere.insert(handle);
        }
    }

    /// The next handle the system makes takes the value `handle`.
    pub(super) fn mint_next(&self, handle: Handle) {
        self.s().mint = Some(handle);
    }

    /// An OS error code whose status is a warning.
    pub(super) fn mark_warning(&self, code: i32) {
        self.s().warnings.insert(code);
    }

    /// The next call of `op` reports `code` as a failure and still queues a packet for it (as a
    /// call that fails with a warning status does).
    pub(super) fn fail_with_packet(&self, op: Op, code: i32) {
        self.s().fail_with_packet.push_back((op, code));
    }

    /// Ring completions cannot be popped: they fail with `code` (0 clears it).
    pub(super) fn fail_pops(&self, code: i32) {
        self.s().pop_error = (code != 0).then_some(code);
    }

    pub(super) fn submit_sizes(&self) -> Vec<usize> {
        self.s().submit_sizes.clone()
    }

    /// The next open panics (on the pool's thread).
    pub(super) fn panic_next_open(&self) {
        self.s().panic_next_open = true;
    }

    /// `hook` runs inside every read call, after its completion was queued.
    pub(super) fn on_read(&self, hook: Hook) {
        *self.hook.lock().unwrap() = Some(hook);
    }

    /// `hook` runs at the end of every `associate`, before it returns.
    pub(super) fn on_associate(&self, hook: Hook) {
        *self.associate_hook.lock().unwrap() = Some(hook);
    }

    /// `hook` runs in every `ring_create`, before it answers.
    pub(super) fn on_ring_create(&self, hook: Hook) {
        *self.ring_hook.lock().unwrap() = Some(hook);
    }

    /// While set, `ring_create` fails.
    pub(super) fn fail_ring_create(&self, fail: bool) {
        self.s().fail_ring_create = fail;
    }

    /// `hook` runs at the start of every ring submit.
    pub(super) fn on_submit(&self, hook: Hook) {
        *self.submit_hook.lock().unwrap() = Some(hook);
    }

    /// Packets queued and not yet dequeued, plus held ones.
    pub(super) fn packets_waiting(&self) -> usize {
        let s = self.s();
        s.port.len() + s.held_packets.len()
    }

    pub(super) fn file_data(&self, file: Handle) -> Vec<u8> {
        self.s().files[&file].data.clone()
    }

    pub(super) fn sock(&self) -> Handle {
        let mut s = self.s();
        s.next += 1;
        let handle = s.next;
        s.socks.insert(handle, SimSock::default());
        handle
    }

    /// Bytes the peer of `sock` has sent, for a receive to find.
    pub(super) fn feed(&self, sock: Handle, bytes: &[u8]) {
        self.s()
            .socks
            .get_mut(&sock)
            .unwrap()
            .incoming
            .extend(bytes);
    }

    pub(super) fn sent(&self, sock: Handle) -> Vec<u8> {
        self.s().socks[&sock].sent.clone()
    }

    pub(super) fn tcp_nodelay(&self, sock: Handle) -> Option<bool> {
        self.s().socks.get(&sock).and_then(|s| s.nodelay)
    }

    /// Caps the next `send_vectored` call to at most `bytes` (including `0` for `WriteZero`).
    pub(super) fn script_send_cap(&self, bytes: usize) {
        self.s().send_caps.push_back(bytes);
    }

    /// Segment lengths submitted to each `send_vectored` call, in call order.
    pub(super) fn vectored_windows(&self) -> Vec<Vec<u32>> {
        self.s().vectored_windows.clone()
    }

    pub(super) fn feed_udp(&self, sock: Handle, dgram: SimUdpDatagram) {
        self.s()
            .socks
            .get_mut(&sock)
            .expect("a simulated socket")
            .udp_incoming
            .push_back(dgram);
    }

    pub(super) fn udp_sent(&self, sock: Handle) -> Vec<SimUdpSent> {
        self.s().socks[&sock].udp_sent.clone()
    }

    pub(super) fn set_udp_caps(&self, caps: UdpCapabilities) {
        self.s().udp_caps = Some(caps);
    }

    pub(super) fn reject_next_gso(&self) {
        self.s().reject_next_gso = true;
    }

    pub(super) fn put_file(&self, path: &Path, data: &[u8]) {
        let mut s = self.s();
        let norm = normalize_sim_path(path);
        ensure_ancestors(&mut s.dirs, &norm);
        s.fs.insert(norm, data.to_vec());
    }

    pub(super) fn put_dir(&self, path: &Path) {
        let mut s = self.s();
        let norm = normalize_sim_path(path);
        ensure_ancestors(&mut s.dirs, &norm);
        s.dirs.insert(norm);
    }

    pub(super) fn put_symlink(&self, path: &Path, target: &Path) {
        let mut s = self.s();
        let norm = normalize_sim_path(path);
        ensure_ancestors(&mut s.dirs, &norm);
        s.symlinks.insert(norm, normalize_sim_path(target));
    }

    pub(super) fn path_exists(&self, path: &Path) -> bool {
        let norm = normalize_sim_path(path);
        self.s().fs.contains_key(&norm)
    }

    pub(super) fn dir_exists(&self, path: &Path) -> bool {
        let norm = normalize_sim_path(path);
        self.s().dirs.contains(&norm)
    }

    pub(super) fn path_data(&self, path: &Path) -> Option<Vec<u8>> {
        self.s().fs.get(path).cloned()
    }

    pub(super) fn durable_renames(&self) -> usize {
        self.s().durable_renames
    }

    /// At most `bytes` move per read, write, send or receive (0: no limit).
    pub(super) fn cap_transfers(&self, bytes: usize) {
        self.s().cap = bytes;
    }

    /// Caps the next write call to at most `bytes` (including `0` to simulate a zero-byte write).
    pub(super) fn script_write_cap(&self, bytes: usize) {
        self.s().write_caps.push_back(bytes);
    }

    pub(super) fn fail_next_call(&self, op: Op, error: io::Error) {
        self.s().fail_issue.push_back((op, error));
    }

    pub(super) fn fail_next_completion(&self, op: Op, error: io::Error) {
        self.s().fail_result.push_back((op, error));
    }

    /// Completions wait until [`release`](Self::release).
    pub(super) fn hold(&self, hold: bool) {
        self.s().hold = hold;
    }

    /// Moves the clock on.
    pub(super) fn advance(&self, by: std::time::Duration) {
        let mut s = self.s();
        s.clock += u64::try_from(by.as_nanos()).unwrap();
    }

    pub(super) fn release(&self) {
        let mut s = self.s();
        s.hold = false;
        let packets = std::mem::take(&mut s.held_packets);
        for (packet, status) in &packets {
            // SAFETY: the held operation's `OVERLAPPED` is valid until its packet is handled.
            unsafe { Self::complete_overlapped(packet, *status) };
        }
        s.port.extend(packets.into_iter().map(|(packet, _)| packet));
        for (ring, cqe) in std::mem::take(&mut s.held_cqes) {
            s.rings.get_mut(&ring).unwrap().cq.push_back(cqe);
        }
    }

    pub(super) fn set_probe(&self, probe: Option<RingProbe>) {
        self.s().probe = probe;
    }

    /// A ring's submission queue holds at most `entries` built entries.
    pub(super) fn set_sq_limit(&self, entries: usize) {
        self.s().sq_limit = entries;
    }

    /// The next `count` ring submits fail (entries stay built, not taken).
    pub(super) fn fail_submits(&self, count: u32) {
        self.s().fail_submits = count;
    }

    pub(super) fn fail_pool(&self) {
        self.s().pool_fail = true;
    }

    pub(super) fn fail_context_updates(&self) {
        self.s().fail_update = true;
    }

    pub(super) fn fail_accept_socket(&self, code: Option<i32>) {
        self.s().fail_accept_socket = code;
    }

    pub(super) fn fail_bind_any(&self, code: Option<i32>) {
        self.s().fail_bind_any = code;
    }

    pub(super) fn log(&self) -> Vec<String> {
        self.s().log.clone()
    }

    pub(super) fn closed_sockets(&self) -> Vec<Handle> {
        self.s().closed_sockets.clone()
    }

    pub(super) fn rings_made(&self) -> usize {
        self.s().rings.len()
    }

    /// Enqueues a scripted kTLS record for `recv_tls` on `sock`.
    pub(super) fn feed_tls(&self, sock: Handle, record: SimTlsRecord) {
        self.s()
            .socks
            .get_mut(&sock)
            .expect("a simulated socket")
            .tls_incoming
            .push_back(record);
    }

    /// Returns all outbound kTLS control records sent on `sock`.
    pub(super) fn tls_control_sent(&self, sock: Handle) -> Vec<(TlsRecordType, Vec<u8>)> {
        self.s()
            .socks
            .get(&sock)
            .expect("a simulated socket")
            .tls_control_sent
            .clone()
    }

    // ---- the work of a call

    /// Moves bytes for a read or write at `offset`: how many, or why not.
    fn file_op(
        s: &mut State,
        write: bool,
        file: Handle,
        buf: usize,
        len: u32,
        offset: u64,
    ) -> io::Result<usize> {
        let op = if write { Op::Write } else { Op::Read };
        let result = if let Some(at) = s.fail_result.iter().position(|(o, _)| *o == op) {
            Err(s.fail_result.remove(at).unwrap().1)
        } else {
            let cap = if write && let Some(next_cap) = s.write_caps.pop_front() {
                next_cap
            } else if s.cap == 0 {
                usize::MAX
            } else {
                s.cap
            };
            let len = (len as usize).min(cap);
            let offset = offset as usize;
            let Some(f) = s.files.get_mut(&file) else {
                return Err(io::Error::from_raw_os_error(6));
            };
            if write {
                if len > 0 {
                    if f.data.len() < offset + len {
                        f.data.resize(offset + len, 0);
                    }
                    // SAFETY: the engine's contract: `buf` is valid for `len` bytes of the record's
                    // buffer until the completion is handled.
                    let src = unsafe { std::slice::from_raw_parts(buf as *const u8, len) };
                    f.data[offset..offset + len].copy_from_slice(src);
                }
                Ok(len)
            } else if offset >= f.data.len() {
                // ERROR_HANDLE_EOF
                Err(io::Error::from_raw_os_error(38))
            } else {
                let n = len.min(f.data.len() - offset);
                // SAFETY: as above; `buf` is writable for `len >= n` bytes.
                unsafe {
                    std::ptr::copy_nonoverlapping(f.data[offset..].as_ptr(), buf as *mut u8, n)
                };
                Ok(n)
            }
        };
        s.log.push(format!(
            "{} {file:#x} at {offset} len {len}",
            if write { "write" } else { "read" }
        ));
        result
    }

    fn sock_op(s: &mut State, op: Op, sock: Handle, buf: usize, len: u32) -> io::Result<usize> {
        let cap = if s.cap == 0 { usize::MAX } else { s.cap };
        let len = (len as usize).min(cap);
        if let Some(at) = s.fail_result.iter().position(|(o, _)| *o == op) {
            let error = s.fail_result.remove(at).unwrap().1;
            // A warning completion of a receive delivers what fit before it fails.
            if op == Op::Recv
                && error
                    .raw_os_error()
                    .is_some_and(|c| s.warnings.contains(&c))
            {
                let sock_state = s.socks.get_mut(&sock).expect("a simulated socket");
                let n = len.min(sock_state.incoming.len());
                for i in 0..n {
                    // SAFETY: `buf` is writable for `len >= n` bytes.
                    unsafe { *(buf as *mut u8).add(i) = sock_state.incoming.pop_front().unwrap() };
                }
                s.partial = n;
            }
            return Err(error);
        }
        let sock_state = s.socks.get_mut(&sock).expect("a simulated socket");
        let n = match op {
            Op::Send | Op::SendTo => {
                // SAFETY: the engine's contract: valid for `len` bytes until the completion.
                let src = unsafe { std::slice::from_raw_parts(buf as *const u8, len) };
                sock_state.sent.extend_from_slice(src);
                len
            }
            _ => {
                let n = len.min(sock_state.incoming.len());
                for i in 0..n {
                    // SAFETY: `buf` is writable for `len >= n` bytes.
                    unsafe { *(buf as *mut u8).add(i) = sock_state.incoming.pop_front().unwrap() };
                }
                n
            }
        };
        s.log.push(format!("{op:?} {sock:#x} len {len} -> {n}"));
        Ok(n)
    }

    /// The kernel's final write into an `OVERLAPPED`.
    ///
    /// # Safety
    /// `packet.overlapped` is a valid `OVERLAPPED` whose call is being completed.
    unsafe fn complete_overlapped(packet: &Packet, status: i32) {
        let ov = packet.overlapped as *mut Overlapped;
        // SAFETY: by this function's contract.
        unsafe { Overlapped::store_result(ov, status as u32 as usize, packet.bytes as usize) };
    }

    /// The `NTSTATUS` and byte count a result becomes.
    fn status_of(s: &State, result: &io::Result<usize>) -> (i32, u32) {
        match result {
            Ok(n) => (0, *n as u32),
            Err(error) => match error.raw_os_error() {
                Some(38) => (STATUS_END_OF_FILE, 0),
                Some(code) if s.warnings.contains(&code) => {
                    (0x8100_0000_u32 as i32 | code, s.partial as u32)
                }
                Some(code) => (0xC100_0000_u32 as i32 | code, 0),
                None => (0xC000_0001_u32 as i32, 0),
            },
        }
    }

    /// Completes the call: the `OVERLAPPED` gets its final status and the packet is queued (or
    /// held, with the call still pending).
    fn finish(s: &mut State, ov: *mut Overlapped, result: io::Result<usize>) {
        let (status, bytes) = Self::status_of(s, &result);
        s.partial = 0;
        let packet = Packet {
            overlapped: ov as usize,
            bytes,
        };
        if s.hold {
            // SAFETY: `ov` is valid by the trait's contract.
            unsafe { Overlapped::store_result(ov, STATUS_PENDING as usize, 0) };
            s.held_packets.push((packet, status));
        } else {
            // SAFETY: as above.
            unsafe { Self::complete_overlapped(&packet, status) };
            s.port.push_back(packet);
        }
    }

    /// The failure a script asks of the next call of `op`.
    fn scripted(s: &mut State, op: Op, ov: *mut Overlapped) -> io::Result<()> {
        if let Some(at) = s.fail_with_packet.iter().position(|(o, _)| *o == op) {
            let code = s.fail_with_packet.remove(at).unwrap().1;
            s.warnings.insert(code);
            Self::finish(s, ov, Err(io::Error::from_raw_os_error(code)));
            return Err(io::Error::from_raw_os_error(code));
        }
        match s.fail_issue.iter().position(|(o, _)| *o == op) {
            Some(at) => Err(s.fail_issue.remove(at).unwrap().1),
            None => Ok(()),
        }
    }

    fn new_handle(s: &mut State) -> Handle {
        if let Some(value) = s.mint.take() {
            return value;
        }
        s.next += 1;
        s.next
    }
}

impl Sys for Sim {
    fn create_port(&self) -> io::Result<Handle> {
        let mut s = self.s();
        let port = Self::new_handle(&mut s);
        s.log.push(format!("create port {port:#x}"));
        Ok(port)
    }

    fn close_port(&self, port: Handle) {
        self.s().log.push(format!("close port {port:#x}"));
    }

    fn associate(&self, _port: Handle, handle: Handle) -> io::Result<()> {
        let result = {
            let mut s = self.s();
            if let Some(&code) = s.associate_errors.get(&handle) {
                Err(io::Error::from_raw_os_error(code))
            // As the OS: a handle that is already on a port (this one or another) is refused.
            } else if s.elsewhere.contains(&handle) || !s.associated.insert(handle) {
                Err(io::Error::from_raw_os_error(87))
            } else {
                s.log.push(format!("associate {handle:#x}"));
                Ok(())
            }
        };
        let hook = self.associate_hook.lock().unwrap().clone();
        if let Some(hook) = hook {
            hook();
        }
        result
    }

    fn dequeue(&self, _port: Handle, out: &mut Vec<Packet>, max: usize) -> io::Result<()> {
        let mut s = self.s();
        for _ in 0..max {
            let Some(packet) = s.port.pop_front() else {
                break;
            };
            out.push(packet);
        }
        Ok(())
    }

    unsafe fn cancel_io(&self, handle: Handle, ov: *mut Overlapped) {
        let mut s = self.s();
        s.log.push(format!("cancel {handle:#x}"));
        // A call that is held is still pending: it ends cancelled. One that ended already is not
        // found.
        if let Some(at) = s
            .held_packets
            .iter()
            .position(|(packet, _)| packet.overlapped == ov as usize)
        {
            let (mut packet, _) = s.held_packets.remove(at);
            packet.bytes = 0;
            // SAFETY: the held operation's `OVERLAPPED` is valid until its packet is handled.
            unsafe { Self::complete_overlapped(&packet, STATUS_CANCELLED) };
            s.port.push_back(packet);
        }
    }

    fn now_ns(&self) -> u64 {
        self.s().clock
    }

    fn post(&self, _port: Handle, overlapped: usize) -> io::Result<()> {
        self.s().port.push_back(Packet {
            overlapped,
            bytes: 0,
        });
        Ok(())
    }

    fn handle_mode(&self, handle: Handle, socket: bool) -> io::Result<HandleMode> {
        let s = self.s();
        if socket {
            return Ok(HandleMode {
                synchronous: s.socks.get(&handle).is_some_and(|sock| sock.synchronous),
                skips_port_on_success: false,
            });
        }
        match s.files.get(&handle) {
            Some(f) => Ok(HandleMode {
                synchronous: f.synchronous,
                skips_port_on_success: f.skips_port,
            }),
            None => Err(io::Error::from_raw_os_error(6)),
        }
    }

    fn status_error(&self, status: i32, _socket: bool) -> io::Error {
        io::Error::from_raw_os_error(status & 0xFFFF)
    }

    unsafe fn read_file(
        &self,
        file: Handle,
        buf: *mut u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Read, ov)?;
        // SAFETY: `ov` is valid by the trait's contract.
        let offset = unsafe { u64::from((*ov).offset) | (u64::from((*ov).offset_high) << 32) };
        let result = Self::file_op(&mut s, false, file, buf as usize, len, offset);
        Self::finish(&mut s, ov, result);
        drop(s);
        let hook = self.hook.lock().unwrap().clone();
        if let Some(hook) = hook {
            hook();
        }
        Ok(())
    }

    unsafe fn write_file(
        &self,
        file: Handle,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Write, ov)?;
        // SAFETY: `ov` is valid by the trait's contract.
        let offset = unsafe { u64::from((*ov).offset) | (u64::from((*ov).offset_high) << 32) };
        let result = Self::file_op(&mut s, true, file, buf as usize, len, offset);
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn send(
        &self,
        sock: Handle,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Send, ov)?;
        let result = Self::sock_op(&mut s, Op::Send, sock, buf as usize, len);
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn send_vectored(
        &self,
        sock: Handle,
        bufs: *const WsaBuf,
        count: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Send, ov)?;
        assert!(count > 0, "send_vectored called with zero WsaBuf entries");
        assert!(
            !bufs.is_null(),
            "send_vectored called with null bufs pointer"
        );
        // SAFETY: caller guarantees `bufs` points to `count` valid `WsaBuf` entries.
        let descriptors = unsafe { std::slice::from_raw_parts(bufs, count as usize) };
        let mut lengths = Vec::with_capacity(descriptors.len());
        let mut total_window = 0usize;
        for desc in descriptors {
            if desc.len > 0 {
                assert!(
                    !desc.buf.is_null(),
                    "send_vectored descriptor has null buf with len {}",
                    desc.len
                );
            }
            lengths.push(desc.len);
            total_window += desc.len as usize;
        }
        s.vectored_windows.push(lengths);

        let result = if let Some(at) = s.fail_result.iter().position(|(o, _)| *o == Op::Send) {
            Err(s.fail_result.remove(at).unwrap().1)
        } else {
            let cap = if let Some(next_cap) = s.send_caps.pop_front() {
                next_cap
            } else if s.cap == 0 {
                usize::MAX
            } else {
                s.cap
            };
            let to_move = total_window.min(cap);
            let sock_state = s.socks.get_mut(&sock).expect("a simulated socket");
            let mut moved = 0usize;
            for desc in descriptors {
                if moved >= to_move {
                    break;
                }
                let take = (desc.len as usize).min(to_move - moved);
                if take > 0 {
                    // SAFETY: caller guarantees `desc.buf` is valid for `desc.len` readable bytes
                    // until the overlapped completion arrives.
                    let src = unsafe { std::slice::from_raw_parts(desc.buf.cast_const(), take) };
                    sock_state.sent.extend_from_slice(src);
                    moved += take;
                }
            }
            s.log.push(format!(
                "SendVectored {sock:#x} bufs {count} window {total_window} -> {moved}"
            ));
            Ok(moved)
        };
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn recv(
        &self,
        sock: Handle,
        buf: *mut u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Recv, ov)?;
        let result = Self::sock_op(&mut s, Op::Recv, sock, buf as usize, len);
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn send_to(
        &self,
        sock: Handle,
        buf: *const u8,
        len: u32,
        to: *const SockAddr,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::SendTo, ov)?;
        // SAFETY: `to` is valid by the trait's contract.
        let family = unsafe { (*to).family() };
        s.log.push(format!("send_to family {family}"));
        let result = Self::sock_op(&mut s, Op::SendTo, sock, buf as usize, len);
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn send_udp(
        &self,
        sock: Handle,
        msg: *const WsaMsg,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::SendTo, ov)?;
        // SAFETY: `msg` is valid per trait contract.
        let m = unsafe { &*msg };
        assert!(m.buffer_count == 1 && !m.buffers.is_null());
        // SAFETY: `m.buffers` points to 1 valid `WsaBuf`.
        let wbuf = unsafe { *m.buffers };
        let data = if wbuf.len > 0 {
            assert!(!wbuf.buf.is_null());
            // SAFETY: `wbuf.buf` is valid for `wbuf.len` bytes.
            unsafe { std::slice::from_raw_parts(wbuf.buf.cast_const(), wbuf.len as usize) }.to_vec()
        } else {
            Vec::new()
        };
        assert!(!m.name.is_null() && m.namelen > 0);
        let mut sa = SockAddr::empty();
        // SAFETY: `m.name` holds `m.namelen` bytes of sockaddr.
        unsafe {
            std::ptr::copy_nonoverlapping(
                m.name.cast_const(),
                sa.as_mut_ptr(),
                (m.namelen as usize).min(128),
            );
        }
        let peer = sa.to_socket_addr(m.namelen)?;

        // Parse outbound cmsgs (PKTINFO, ECN, UDP_SEND_MSG_SIZE).
        let mut local_ip = None;
        let mut ecn = None;
        let mut gso_stride = None;
        let align = size_of::<usize>();
        let hdr_len = (size_of::<WsaCmsgHdr>() + align - 1) & !(align - 1);
        let total_ctrl = m.control.len as usize;
        if !m.control.buf.is_null() && total_ctrl >= hdr_len {
            let base = m.control.buf.cast_const();
            let mut off = 0usize;
            while off + hdr_len <= total_ctrl {
                // SAFETY: within `m.control.len`.
                let chdr = unsafe { std::ptr::read_unaligned(base.add(off).cast::<WsaCmsgHdr>()) };
                if chdr.cmsg_len < hdr_len || off + chdr.cmsg_len > total_ctrl {
                    break;
                }
                let data_len = chdr.cmsg_len - hdr_len;
                // SAFETY: within `m.control.len`.
                let cdata = unsafe { base.add(off + hdr_len) };
                match (chdr.cmsg_level, chdr.cmsg_type) {
                    (WIN_IPPROTO_IP, WIN_IP_PKTINFO) if data_len >= 4 => {
                        let mut o = [0u8; 4];
                        // SAFETY: `data_len >= 4`.
                        unsafe { std::ptr::copy_nonoverlapping(cdata, o.as_mut_ptr(), 4) };
                        local_ip = Some(IpAddr::V4(std::net::Ipv4Addr::from(o)));
                    }
                    (WIN_IPPROTO_IPV6, WIN_IPV6_PKTINFO) if data_len >= 16 => {
                        let mut o = [0u8; 16];
                        // SAFETY: `data_len >= 16`.
                        unsafe { std::ptr::copy_nonoverlapping(cdata, o.as_mut_ptr(), 16) };
                        local_ip = Some(IpAddr::V6(std::net::Ipv6Addr::from(o)));
                    }
                    (WIN_IPPROTO_IP, WIN_IP_ECN) | (WIN_IPPROTO_IPV6, WIN_IPV6_ECN)
                        if data_len >= 4 =>
                    {
                        let mut val = 0i32;
                        // SAFETY: `data_len >= 4`.
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                cdata,
                                std::ptr::from_mut(&mut val).cast::<u8>(),
                                4,
                            );
                        }
                        ecn = EcnCodepoint::from_tos_bits((val & 0xFF) as u8);
                    }
                    (WIN_IPPROTO_UDP, WIN_UDP_SEND_MSG_SIZE) if data_len >= 4 => {
                        let mut val = 0u32;
                        // SAFETY: `data_len >= 4`.
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                cdata,
                                std::ptr::from_mut(&mut val).cast::<u8>(),
                                4,
                            );
                        }
                        gso_stride = Some(val as u16);
                    }
                    _ => {}
                }
                off += (chdr.cmsg_len + align - 1) & !(align - 1);
            }
        }

        let result = if gso_stride.is_some() && std::mem::take(&mut s.reject_next_gso) {
            Err(io::Error::from_raw_os_error(10022))
        } else if let Some(at) = s.fail_result.iter().position(|(o, _)| *o == Op::SendTo) {
            Err(s.fail_result.remove(at).unwrap().1)
        } else {
            let len = data.len();
            let sock_state = s.socks.get_mut(&sock).expect("a simulated socket");
            sock_state.udp_sent.push(SimUdpSent {
                data,
                peer,
                local_ip,
                ecn,
                gso_stride,
            });
            s.log.push(format!("SendUdp {sock:#x} len {len}"));
            Ok(len)
        };
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn recv_udp(
        &self,
        sock: Handle,
        msg: *mut WsaMsg,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Recv, ov)?;
        let result = if let Some(at) = s.fail_result.iter().position(|(o, _)| *o == Op::Recv) {
            Err(s.fail_result.remove(at).unwrap().1)
        } else {
            let dgram = s
                .socks
                .get_mut(&sock)
                .expect("a simulated socket")
                .udp_incoming
                .pop_front()
                .expect("scripted UDP datagram for recv_udp");
            // SAFETY: `msg` is valid writable `WsaMsg` per trait contract.
            let m = unsafe { &mut *msg };
            assert!(m.buffer_count == 1 && !m.buffers.is_null());
            // SAFETY: `m.buffers` points to 1 valid `WsaBuf`.
            let wbuf = unsafe { *m.buffers };
            let copy_len = dgram.data.len().min(wbuf.len as usize);
            if copy_len > 0 {
                assert!(!wbuf.buf.is_null());
                // SAFETY: `wbuf.buf` is writable for `wbuf.len >= copy_len` bytes.
                unsafe {
                    std::ptr::copy_nonoverlapping(dgram.data.as_ptr(), wbuf.buf, copy_len);
                }
            }
            let sa = SockAddr::new(dgram.peer);
            // SAFETY: `m.name` has room for `SockAddr` (`m.namelen >= sa.len()`).
            unsafe {
                std::ptr::copy_nonoverlapping(sa.as_ptr(), m.name, sa.len() as usize);
            }
            m.namelen = sa.len();

            let mut cmsg_buf = [0u64; UDP_CMSG_WORDS];
            let mut written = 0usize;
            if let Some(ip) = dgram.local_ip {
                match ip {
                    IpAddr::V4(v4) => {
                        #[repr(C)]
                        #[derive(Clone, Copy)]
                        struct WinInPktinfo {
                            addr: [u8; 4],
                            ifindex: u32,
                        }
                        push_win_cmsg(
                            &mut cmsg_buf,
                            &mut written,
                            WIN_IPPROTO_IP,
                            WIN_IP_PKTINFO,
                            WinInPktinfo {
                                addr: v4.octets(),
                                ifindex: 0,
                            },
                        );
                    }
                    IpAddr::V6(v6) => {
                        #[repr(C)]
                        #[derive(Clone, Copy)]
                        struct WinIn6Pktinfo {
                            addr: [u8; 16],
                            ifindex: u32,
                        }
                        push_win_cmsg(
                            &mut cmsg_buf,
                            &mut written,
                            WIN_IPPROTO_IPV6,
                            WIN_IPV6_PKTINFO,
                            WinIn6Pktinfo {
                                addr: v6.octets(),
                                ifindex: 0,
                            },
                        );
                    }
                }
            }
            if let Some(ecn) = dgram.ecn {
                let val = i32::from(ecn.to_tos_bits());
                if dgram.peer.is_ipv4() {
                    push_win_cmsg(&mut cmsg_buf, &mut written, WIN_IPPROTO_IP, WIN_IP_ECN, val);
                } else {
                    push_win_cmsg(
                        &mut cmsg_buf,
                        &mut written,
                        WIN_IPPROTO_IPV6,
                        WIN_IPV6_ECN,
                        val,
                    );
                }
            }
            if let Some(stride) = dgram.gro_stride {
                push_win_cmsg(
                    &mut cmsg_buf,
                    &mut written,
                    WIN_IPPROTO_UDP,
                    WIN_UDP_COALESCED_INFO,
                    u32::from(stride),
                );
            }
            if dgram.ctrunc || written > m.control.len as usize {
                m.flags |= WIN_MSG_CTRUNC;
                m.control.len = 0;
            } else if written > 0 {
                assert!(written <= UDP_CMSG_BYTES && !m.control.buf.is_null());
                // SAFETY: `m.control.buf` is writable for `m.control.len >= written` bytes.
                unsafe {
                    std::ptr::copy_nonoverlapping(
                        cmsg_buf.as_ptr().cast::<u8>(),
                        m.control.buf,
                        written,
                    );
                }
                m.control.len = written as u32;
            } else {
                m.control.len = 0;
            }
            s.log.push(format!("RecvUdp {sock:#x} len {copy_len}"));
            Ok(copy_len)
        };
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn recv_tls(
        &self,
        sock: Handle,
        buf: *mut u8,
        len: u32,
        record_type_out: *mut u8,
        flags_out: *mut u32,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Recv, ov)?;
        let result = if let Some(at) = s.fail_result.iter().position(|(o, _)| *o == Op::Recv) {
            Err(s.fail_result.remove(at).unwrap().1)
        } else {
            let record = s
                .socks
                .get_mut(&sock)
                .expect("a simulated socket")
                .tls_incoming
                .pop_front()
                .unwrap_or(SimTlsRecord {
                    data: Vec::new(),
                    record_type: None,
                    ctrunc: false,
                });
            let copy_len = record.data.len().min(len as usize);
            if copy_len > 0 {
                assert!(!buf.is_null());
                // SAFETY: `buf` is writable for `len >= copy_len` bytes per trait contract.
                unsafe { std::ptr::copy_nonoverlapping(record.data.as_ptr(), buf, copy_len) };
            }
            let mut flags = 0u32;
            if record.ctrunc {
                flags |= WIN_TLS_FLAG_CTRUNC;
            }
            if let Some(rt) = record.record_type {
                flags |= WIN_TLS_FLAG_HAS_RECORD_TYPE;
                // SAFETY: `record_type_out` is valid writable memory per trait contract.
                unsafe { *record_type_out = rt.0 };
            }
            // SAFETY: `flags_out` is valid writable memory per trait contract.
            unsafe { *flags_out = flags };
            s.log.push(format!("RecvTls {sock:#x} len {copy_len}"));
            Ok(copy_len)
        };
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn send_tls_control(
        &self,
        sock: Handle,
        record_type: u8,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Send, ov)?;
        let result = if let Some(at) = s.fail_result.iter().position(|(o, _)| *o == Op::Send) {
            Err(s.fail_result.remove(at).unwrap().1)
        } else {
            let payload = if len > 0 {
                assert!(!buf.is_null());
                // SAFETY: `buf` is readable for `len` bytes per trait contract.
                unsafe { std::slice::from_raw_parts(buf, len as usize) }.to_vec()
            } else {
                Vec::new()
            };
            let sock_state = s.socks.get_mut(&sock).expect("a simulated socket");
            sock_state
                .tls_control_sent
                .push((TlsRecordType(record_type), payload));
            s.log.push(format!(
                "SendTlsControl {sock:#x} type {record_type} len {len}"
            ));
            Ok(len as usize)
        };
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn accept(
        &self,
        listener: Handle,
        accepted: Handle,
        _addr_buf: *mut u8,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Accept, ov)?;
        s.log
            .push(format!("accept on {listener:#x} into {accepted:#x}"));
        let result = match s.fail_result.iter().position(|(o, _)| *o == Op::Accept) {
            Some(at) => Err(s.fail_result.remove(at).unwrap().1),
            None => Ok(0),
        };
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    unsafe fn connect(
        &self,
        sock: Handle,
        _to: *const SockAddr,
        ov: *mut Overlapped,
    ) -> io::Result<()> {
        let mut s = self.s();
        Self::scripted(&mut s, Op::Connect, ov)?;
        s.log.push(format!("connect {sock:#x}"));
        let result = match s.fail_result.iter().position(|(o, _)| *o == Op::Connect) {
            Some(at) => Err(s.fail_result.remove(at).unwrap().1),
            None => Ok(0),
        };
        Self::finish(&mut s, ov, result);
        Ok(())
    }

    fn accept_socket(&self, listener: Handle) -> io::Result<Handle> {
        let mut s = self.s();
        if let Some(code) = s.fail_accept_socket {
            return Err(io::Error::from_raw_os_error(code));
        }
        let sock = Self::new_handle(&mut s);
        s.socks.insert(sock, SimSock::default());
        s.log
            .push(format!("accept socket {sock:#x} for {listener:#x}"));
        Ok(sock)
    }

    fn new_socket(&self, to: std::net::SocketAddr) -> io::Result<Handle> {
        let mut s = self.s();
        let sock = Self::new_handle(&mut s);
        s.socks.insert(sock, SimSock::default());
        s.log
            .push(format!("new socket {sock:#x} v4 {}", to.is_ipv4()));
        Ok(sock)
    }

    fn close_socket(&self, sock: Handle) {
        let mut s = self.s();
        s.closed_sockets.push(sock);
        s.log.push(format!("close socket {sock:#x}"));
    }

    fn bind_any(&self, sock: Handle, to: &SockAddr) -> io::Result<()> {
        let mut s = self.s();
        if let Some(code) = s.fail_bind_any {
            return Err(io::Error::from_raw_os_error(code));
        }
        s.log.push(format!("bind {sock:#x} family {}", to.family()));
        Ok(())
    }

    fn update_accept(&self, accepted: Handle, listener: Handle) -> io::Result<()> {
        let mut s = self.s();
        s.log
            .push(format!("update accept {accepted:#x} from {listener:#x}"));
        if s.fail_update {
            return Err(io::Error::from_raw_os_error(10038));
        }
        Ok(())
    }

    fn update_connect(&self, sock: Handle) -> io::Result<()> {
        let mut s = self.s();
        s.log.push(format!("update connect {sock:#x}"));
        if s.fail_update {
            return Err(io::Error::from_raw_os_error(10038));
        }
        Ok(())
    }

    fn set_tcp_nodelay(&self, sock: Handle, nodelay: bool) -> io::Result<()> {
        let mut s = self.s();
        let Some(sim_sock) = s.socks.get_mut(&sock) else {
            return Err(io::Error::from_raw_os_error(10038));
        };
        sim_sock.nodelay = Some(nodelay);
        s.log.push(format!("set_tcp_nodelay {sock:#x} {nodelay}"));
        Ok(())
    }

    fn udp_socket_bind(
        &self,
        bind: SocketAddr,
        opts: UdpSocketOptions,
    ) -> io::Result<(Handle, UdpCapabilities)> {
        let mut s = self.s();
        let sock = Self::new_handle(&mut s);
        s.socks.insert(sock, SimSock::default());
        let caps = s.udp_caps.unwrap_or(UdpCapabilities {
            max_gso_segments: 64,
            gro_supported: opts.enable_gro,
            pktinfo_supported: opts.enable_pktinfo,
            ecn_supported: opts.enable_ecn,
        });
        s.log.push(format!("udp_socket_bind {sock:#x} {bind}"));
        Ok((sock, caps))
    }

    fn open_file(&self, path: &Path, spec: OpenSpec) -> io::Result<Handle> {
        let mut s = self.s();
        if std::mem::take(&mut s.panic_next_open) {
            drop(s);
            panic!("the simulated open panicked");
        }
        s.log.push(format!("open {}", path.display()));
        let norm = normalize_sim_path(path);
        let exists = s.fs.contains_key(&norm);
        match (spec.create, exists) {
            (Create::Never, false) => return Err(io::Error::from_raw_os_error(2)),
            (Create::New, true) => return Err(io::Error::from_raw_os_error(80)),
            (Create::IfMissing | Create::New, false) | (Create::Truncate, _) => {
                ensure_ancestors(&mut s.dirs, &norm);
                s.fs.insert(norm.clone(), Vec::new());
            }
            _ => {}
        }
        let data = s.fs[&norm].clone();
        let handle = Self::new_handle(&mut s);
        s.files.insert(
            handle,
            SimFile {
                data,
                synchronous: false,
                skips_port: false,
            },
        );
        Ok(handle)
    }

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        let mut s = self.s();
        s.log
            .push(format!("rename {} {}", from.display(), to.display()));
        let from_norm = normalize_sim_path(from);
        let to_norm = normalize_sim_path(to);
        match s.fs.remove(&from_norm) {
            Some(data) => {
                ensure_ancestors(&mut s.dirs, &to_norm);
                s.fs.insert(to_norm, data);
                Ok(())
            }
            None => Err(io::Error::from_raw_os_error(2)),
        }
    }

    fn rename_durable(&self, from: &Path, to: &Path) -> io::Result<()> {
        let mut s = self.s();
        s.durable_renames = s.durable_renames.saturating_add(1);
        s.log.push(format!(
            "rename_durable {} {}",
            from.display(),
            to.display()
        ));
        match s.fs.remove(from) {
            Some(data) => {
                s.fs.insert(to.to_owned(), data);
                Ok(())
            }
            None => Err(io::Error::from_raw_os_error(2)),
        }
    }

    fn file_len(&self, file: Handle) -> io::Result<u64> {
        let mut s = self.s();
        s.log.push(format!("file_len {file}"));
        match s.files.get(&file) {
            Some(file) => Ok(file.data.len() as u64),
            None => Err(io::Error::from_raw_os_error(6)),
        }
    }

    fn sync_file(&self, file: Handle) -> io::Result<()> {
        let mut s = self.s();
        s.log.push(format!("sync_file {file}"));
        if s.files.contains_key(&file) {
            Ok(())
        } else {
            Err(io::Error::from_raw_os_error(6))
        }
    }

    fn truncate_file(&self, file: Handle, len: i64) -> io::Result<()> {
        let mut s = self.s();
        s.log.push(format!("truncate_file {file} {len}"));
        let Ok(new_len) = usize::try_from(len) else {
            return Err(io::Error::from_raw_os_error(87));
        };
        match s.files.get_mut(&file) {
            Some(file) => {
                file.data.resize(new_len, 0);
                Ok(())
            }
            None => Err(io::Error::from_raw_os_error(6)),
        }
    }

    fn unlink(&self, path: &Path) -> io::Result<()> {
        let mut s = self.s();
        s.log.push(format!("unlink {}", path.display()));
        match s.fs.remove(path) {
            Some(_) => Ok(()),
            None => Err(io::Error::from_raw_os_error(2)),
        }
    }

    fn list_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        let mut s = self.s();
        s.log.push(format!("list_dir {}", path.display()));
        if path.as_os_str().is_empty() {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        let norm = normalize_sim_path(path);
        let resolved = resolve_sim_symlink(&s.symlinks, &norm);
        if s.fs.contains_key(&resolved) {
            return Err(io::Error::from(io::ErrorKind::NotADirectory));
        }
        if !s.dirs.contains(&resolved) {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        let mut entries = Vec::new();
        for child in s.fs.keys() {
            if child.parent() == Some(resolved.as_path())
                && child != &resolved
                && let Some(name) = child.file_name()
            {
                entries.push(DirEntry {
                    name: name.to_os_string(),
                    kind: DirEntryKind::File,
                });
            }
        }
        for child in &s.dirs {
            if child.parent() == Some(resolved.as_path())
                && child != &resolved
                && let Some(name) = child.file_name()
            {
                entries.push(DirEntry {
                    name: name.to_os_string(),
                    kind: DirEntryKind::Dir,
                });
            }
        }
        for child in s.symlinks.keys() {
            if child.parent() == Some(resolved.as_path())
                && child != &resolved
                && let Some(name) = child.file_name()
            {
                entries.push(DirEntry {
                    name: name.to_os_string(),
                    kind: DirEntryKind::Symlink,
                });
            }
        }
        Ok(entries)
    }

    fn create_dir(&self, path: &Path) -> io::Result<()> {
        let mut s = self.s();
        s.log.push(format!("create_dir {}", path.display()));
        if path.as_os_str().is_empty() {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        let norm = normalize_sim_path(path);
        if s.fs.contains_key(&norm) || s.dirs.contains(&norm) || s.symlinks.contains_key(&norm) {
            return Err(io::Error::from(io::ErrorKind::AlreadyExists));
        }
        if let Some(parent) = norm.parent()
            && !parent.as_os_str().is_empty()
            && parent != norm.as_path()
        {
            let resolved_parent = resolve_sim_symlink(&s.symlinks, parent);
            if s.fs.contains_key(&resolved_parent) {
                return Err(io::Error::from(io::ErrorKind::NotADirectory));
            }
            if !s.dirs.contains(&resolved_parent) {
                return Err(io::Error::from(io::ErrorKind::NotFound));
            }
        }
        s.dirs.insert(norm);
        Ok(())
    }

    fn create_dir_all(&self, path: &Path) -> io::Result<()> {
        let mut s = self.s();
        s.log.push(format!("create_dir_all {}", path.display()));
        if path.as_os_str().is_empty() {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        let norm = normalize_sim_path(path);
        let mut chain: Vec<PathBuf> = norm
            .ancestors()
            .filter(|p| !p.as_os_str().is_empty())
            .map(Path::to_path_buf)
            .collect();
        chain.reverse();
        for (index, prefix) in chain.iter().enumerate() {
            let is_final = index + 1 == chain.len();
            if s.fs.contains_key(prefix) {
                return Err(io::Error::from(if is_final {
                    io::ErrorKind::AlreadyExists
                } else {
                    io::ErrorKind::NotADirectory
                }));
            }
            if s.symlinks.contains_key(prefix) {
                let target = resolve_sim_symlink(&s.symlinks, prefix);
                if s.dirs.contains(&target) {
                    continue;
                }
                return Err(io::Error::from(if is_final {
                    io::ErrorKind::AlreadyExists
                } else {
                    io::ErrorKind::NotADirectory
                }));
            }
            s.dirs.insert(prefix.clone());
        }
        Ok(())
    }

    fn run_on_pool(&self, job: Box<dyn FnOnce() + Send + 'static>) -> io::Result<()> {
        if self.s().pool_fail {
            return Err(io::Error::from_raw_os_error(8));
        }
        // The pool's thread, here and now (the lock is not held while the job calls back). A
        // panic is the pool's to swallow, as the real one does.
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(job));
        Ok(())
    }

    fn ring_probe(&self) -> Option<RingProbe> {
        self.s().probe
    }

    fn ring_create(&self, entries: u32) -> io::Result<Handle> {
        let hook = self.ring_hook.lock().unwrap().clone();
        if let Some(hook) = hook {
            hook();
        }
        let mut s = self.s();
        if s.fail_ring_create {
            return Err(io::Error::from_raw_os_error(5));
        }
        let ring = Self::new_handle(&mut s);
        s.rings.insert(ring, SimRing::default());
        s.log.push(format!("ring {ring:#x} entries {entries}"));
        Ok(ring)
    }

    fn ring_close(&self, ring: Handle) {
        self.s().log.push(format!("close ring {ring:#x}"));
    }

    unsafe fn ring_read(
        &self,
        ring: Handle,
        file: Handle,
        buf: *mut u8,
        len: u32,
        offset: u64,
        user_data: usize,
    ) -> Result<(), BuildError> {
        self.build(ring, false, file, buf as usize, len, offset, user_data)
    }

    unsafe fn ring_write(
        &self,
        ring: Handle,
        file: Handle,
        buf: *const u8,
        len: u32,
        offset: u64,
        user_data: usize,
    ) -> Result<(), BuildError> {
        self.build(ring, true, file, buf as usize, len, offset, user_data)
    }

    fn ring_submit(&self, ring: Handle) -> io::Result<()> {
        let hook = self.submit_hook.lock().unwrap().clone();
        if let Some(hook) = hook {
            hook();
        }
        let mut s = self.s();
        if s.fail_submits > 0 {
            s.fail_submits -= 1;
            return Err(io::Error::from_raw_os_error(5));
        }
        let built = std::mem::take(&mut s.rings.get_mut(&ring).unwrap().sq);
        s.submit_sizes.push(built.len());
        for entry in built {
            let result = Self::file_op(
                &mut s,
                entry.write,
                entry.file,
                entry.buf,
                entry.len,
                entry.offset,
            );
            let cqe = match result {
                Ok(n) => Cqe {
                    user_data: entry.user_data,
                    result: 0,
                    info: n,
                },
                Err(error) => Cqe {
                    user_data: entry.user_data,
                    result: hresult_for(&error),
                    info: 0,
                },
            };
            if s.hold {
                s.held_cqes.push((ring, cqe));
            } else {
                s.rings.get_mut(&ring).unwrap().cq.push_back(cqe);
            }
        }
        Ok(())
    }

    fn ring_pop(&self, ring: Handle) -> io::Result<Option<Cqe>> {
        let mut s = self.s();
        if let Some(code) = s.pop_error {
            return Err(io::Error::from_raw_os_error(code));
        }
        Ok(s.rings.get_mut(&ring).unwrap().cq.pop_front())
    }
}

impl Sim {
    #[allow(clippy::too_many_arguments)]
    fn build(
        &self,
        ring: Handle,
        write: bool,
        file: Handle,
        buf: usize,
        len: u32,
        offset: u64,
        user_data: usize,
    ) -> Result<(), BuildError> {
        let mut s = self.s();
        let limit = s.sq_limit;
        let ring = s.rings.get_mut(&ring).unwrap();
        if ring.sq.len() >= limit {
            return Err(BuildError::Full);
        }
        ring.sq.push(Built {
            write,
            file,
            buf,
            len,
            offset,
            user_data,
        });
        Ok(())
    }
}

fn normalize_sim_path(path: &Path) -> PathBuf {
    path.components().collect()
}

fn ensure_ancestors(dirs: &mut HashSet<PathBuf>, path: &Path) {
    let mut cur = path.parent();
    while let Some(parent) = cur {
        if parent.as_os_str().is_empty() {
            break;
        }
        dirs.insert(parent.to_path_buf());
        let next = parent.parent();
        if next == Some(parent) {
            break;
        }
        cur = next;
    }
}

fn resolve_sim_symlink(symlinks: &HashMap<PathBuf, PathBuf>, path: &Path) -> PathBuf {
    let mut cur = path.to_path_buf();
    for _ in 0..16 {
        let Some(target) = symlinks.get(&cur) else {
            break;
        };
        cur = target.clone();
    }
    cur
}
