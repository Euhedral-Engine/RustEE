//! The seam between the Windows engine and the Windows calls.
//!
//! The engine never calls Windows itself: every system call goes through [`Sys`]. [`RealSys`]
//! (Windows only) makes the calls with `windows-sys`; the tests on every platform use a simulated
//! `Sys` that scripts a completion port and a ring. Handles are plain `usize` values, so the
//! engine and its simulated tests build on any platform.

use std::io;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::super::udp::{UDP_CMSG_BYTES, UDP_CMSG_WORDS};
use super::super::{
    DirEntry, EcnCodepoint, OpenSpec, TlsRecordType, UdpCapabilities, UdpRecvMeta, UdpSendMeta,
    UdpSocketOptions,
};

/// A Windows `HANDLE` or `SOCKET`, as its value.
pub(crate) type Handle = usize;

/// Portable layout matching Win32 `WSABUF` (`len: u32`, `buf: *mut u8`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct WsaBuf {
    pub len: u32,
    pub buf: *mut u8,
}

impl Default for WsaBuf {
    fn default() -> Self {
        Self {
            len: 0,
            buf: std::ptr::null_mut(),
        }
    }
}

/// Portable layout matching Win32 `CMSGHDR` (`cmsg_len: usize`, `cmsg_level: i32`, `cmsg_type: i32`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct WsaCmsgHdr {
    pub cmsg_len: usize,
    pub cmsg_level: i32,
    pub cmsg_type: i32,
}

/// Portable layout matching Win32 `WSAMSG`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct WsaMsg {
    pub name: *mut u8,
    pub namelen: i32,
    pub buffers: *mut WsaBuf,
    pub buffer_count: u32,
    pub control: WsaBuf,
    pub flags: u32,
}

impl Default for WsaMsg {
    fn default() -> Self {
        Self {
            name: std::ptr::null_mut(),
            namelen: 0,
            buffers: std::ptr::null_mut(),
            buffer_count: 0,
            control: WsaBuf::default(),
            flags: 0,
        }
    }
}

pub(crate) const WIN_IPPROTO_IP: i32 = 0;
pub(crate) const WIN_IPPROTO_IPV6: i32 = 41;
pub(crate) const WIN_IPPROTO_UDP: i32 = 17;
pub(crate) const WIN_IP_PKTINFO: i32 = 19;
pub(crate) const WIN_IPV6_PKTINFO: i32 = 19;
pub(crate) const WIN_IP_TOS: i32 = 3;
pub(crate) const WIN_IP_ECN: i32 = 50;
pub(crate) const WIN_IPV6_TCLASS: i32 = 39;
pub(crate) const WIN_IPV6_ECN: i32 = 50;
pub(crate) const WIN_UDP_SEND_MSG_SIZE: i32 = 2;
pub(crate) const WIN_UDP_COALESCED_INFO: i32 = 3;
pub(crate) const WIN_MSG_CTRUNC: u32 = 512;

const WIN_CMSG_ALIGN: usize = size_of::<usize>();

const fn win_cmsg_align(n: usize) -> usize {
    (n + WIN_CMSG_ALIGN - 1) & !(WIN_CMSG_ALIGN - 1)
}

const WIN_CMSG_HDR_LEN: usize = win_cmsg_align(size_of::<WsaCmsgHdr>());

pub(crate) fn push_win_cmsg<T: Copy>(
    cmsg_buf: &mut [u64; UDP_CMSG_WORDS],
    written: &mut usize,
    level: i32,
    ty: i32,
    value: T,
) {
    let data_len = size_of::<T>();
    let cmsg_len = WIN_CMSG_HDR_LEN + data_len;
    let space = win_cmsg_align(cmsg_len);
    debug_assert!(
        *written + space <= UDP_CMSG_BYTES,
        "Windows UDP cmsg buffer overflow: {} + {space} > {UDP_CMSG_BYTES}",
        *written
    );
    let base = cmsg_buf.as_mut_ptr().cast::<u8>();
    // SAFETY: `*written + space <= UDP_CMSG_BYTES`, `cmsg_buf` is 8-byte aligned, and `space`
    // maintains `usize` alignment for `WsaCmsgHdr`.
    unsafe {
        let hdr_ptr = base.add(*written).cast::<WsaCmsgHdr>();
        hdr_ptr.write(WsaCmsgHdr {
            cmsg_len,
            cmsg_level: level,
            cmsg_type: ty,
        });
        let data_ptr = base.add(*written + WIN_CMSG_HDR_LEN);
        std::ptr::copy_nonoverlapping(std::ptr::from_ref(&value).cast::<u8>(), data_ptr, data_len);
    }
    *written += space;
}

/// Encodes `UdpSendMeta` into a Windows `WSACMSGHDR` control buffer, returning bytes written.
pub(crate) fn encode_win_udp_send_cmsg(
    cmsg_buf: &mut [u64; UDP_CMSG_WORDS],
    meta: &UdpSendMeta,
) -> u32 {
    cmsg_buf.fill(0);
    let mut written = 0usize;

    let unmap_ipv4 = |ip: IpAddr| -> IpAddr {
        match ip {
            IpAddr::V6(v6) => v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4),
            IpAddr::V4(v4) => IpAddr::V4(v4),
        }
    };

    if let Some(local_ip) = meta.local_ip.map(unmap_ipv4) {
        match local_ip {
            IpAddr::V4(v4) => {
                #[repr(C)]
                #[derive(Clone, Copy)]
                struct WinInPktinfo {
                    addr: [u8; 4],
                    ifindex: u32,
                }
                push_win_cmsg(
                    cmsg_buf,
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
                    cmsg_buf,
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

    if let Some(ecn) = meta.ecn {
        let val = i32::from(ecn.to_tos_bits());
        let effective_ip = meta
            .local_ip
            .map(unmap_ipv4)
            .unwrap_or_else(|| unmap_ipv4(meta.peer.ip()));
        if effective_ip.is_ipv4() {
            push_win_cmsg(cmsg_buf, &mut written, WIN_IPPROTO_IP, WIN_IP_ECN, val);
        } else {
            push_win_cmsg(cmsg_buf, &mut written, WIN_IPPROTO_IPV6, WIN_IPV6_ECN, val);
        }
    }

    if let Some(stride) = meta.gso_stride {
        push_win_cmsg(
            cmsg_buf,
            &mut written,
            WIN_IPPROTO_UDP,
            WIN_UDP_SEND_MSG_SIZE,
            u32::from(stride.get()),
        );
    }

    written as u32
}

/// Decodes a completed Windows `WSAMSG` UDP receive, failing closed on `MSG_CTRUNC`.
pub(crate) fn decode_win_udp_recv_msg(
    addr: &SockAddr,
    cmsg_buf: &[u64; UDP_CMSG_WORDS],
    msg: &WsaMsg,
    bytes_received: usize,
) -> io::Result<UdpRecvMeta> {
    if (msg.flags & WIN_MSG_CTRUNC) != 0 {
        return Err(io::Error::other(
            "UDP control message buffer truncated (MSG_CTRUNC)",
        ));
    }
    let peer = addr.to_socket_addr(msg.namelen)?;
    let mut local_ip: Option<IpAddr> = None;
    let mut ecn: Option<EcnCodepoint> = None;
    let mut gro_stride: Option<u16> = None;

    let total = (msg.control.len as usize).min(UDP_CMSG_BYTES);
    if total >= WIN_CMSG_HDR_LEN {
        let base = cmsg_buf.as_ptr().cast::<u8>();
        let mut offset = 0usize;
        while offset + WIN_CMSG_HDR_LEN <= total {
            // SAFETY: `offset + size_of::<WsaCmsgHdr>() <= total <= UDP_CMSG_BYTES` and `offset`
            // is `usize`-aligned within `cmsg_buf`.
            let chdr = unsafe { std::ptr::read_unaligned(base.add(offset).cast::<WsaCmsgHdr>()) };
            if chdr.cmsg_len < WIN_CMSG_HDR_LEN || offset + chdr.cmsg_len > total {
                break;
            }
            let data_len = chdr.cmsg_len - WIN_CMSG_HDR_LEN;
            // SAFETY: `offset + WIN_CMSG_HDR_LEN + data_len <= total <= UDP_CMSG_BYTES`.
            let data = unsafe { base.add(offset + WIN_CMSG_HDR_LEN) };
            match (chdr.cmsg_level, chdr.cmsg_type) {
                (WIN_IPPROTO_IP, WIN_IP_PKTINFO) if data_len >= 4 => {
                    let mut octets = [0u8; 4];
                    // SAFETY: `data_len >= 4`.
                    unsafe { std::ptr::copy_nonoverlapping(data, octets.as_mut_ptr(), 4) };
                    local_ip = Some(IpAddr::V4(Ipv4Addr::from(octets)));
                }
                (WIN_IPPROTO_IPV6, WIN_IPV6_PKTINFO) if data_len >= 16 => {
                    let mut octets = [0u8; 16];
                    // SAFETY: `data_len >= 16`.
                    unsafe { std::ptr::copy_nonoverlapping(data, octets.as_mut_ptr(), 16) };
                    local_ip = Some(IpAddr::V6(Ipv6Addr::from(octets)));
                }
                (WIN_IPPROTO_IP, WIN_IP_ECN | WIN_IP_TOS) if data_len >= 1 => {
                    let tos = if data_len >= 4 {
                        let mut val = 0i32;
                        // SAFETY: `data_len >= 4`.
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                data,
                                std::ptr::from_mut(&mut val).cast::<u8>(),
                                4,
                            );
                        }
                        (val & 0xFF) as u8
                    } else {
                        // SAFETY: `data_len >= 1`.
                        unsafe { *data }
                    };
                    ecn = EcnCodepoint::from_tos_bits(tos);
                }
                (WIN_IPPROTO_IPV6, WIN_IPV6_ECN | WIN_IPV6_TCLASS) if data_len >= 4 => {
                    let mut val = 0i32;
                    // SAFETY: `data_len >= 4`.
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            data,
                            std::ptr::from_mut(&mut val).cast::<u8>(),
                            4,
                        );
                    }
                    ecn = EcnCodepoint::from_tos_bits((val & 0xFF) as u8);
                }
                (WIN_IPPROTO_UDP, WIN_UDP_COALESCED_INFO) if data_len >= 4 => {
                    let mut val = 0u32;
                    // SAFETY: `data_len >= 4`.
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            data,
                            std::ptr::from_mut(&mut val).cast::<u8>(),
                            4,
                        );
                    }
                    gro_stride = Some(u16::try_from(val).unwrap_or(u16::MAX));
                }
                _ => {}
            }
            let step = win_cmsg_align(chdr.cmsg_len);
            if step == 0 {
                break;
            }
            offset += step;
        }
    }

    Ok(UdpRecvMeta {
        peer,
        local_ip,
        ecn,
        gro_stride: gro_stride.unwrap_or_else(|| u16::try_from(bytes_received).unwrap_or(u16::MAX)),
        bytes_received,
    })
}

/// Flag indicating TLS ancillary control-message truncation (`MSG_CTRUNC`).
pub(crate) const WIN_TLS_FLAG_CTRUNC: u32 = 1 << 0;
/// Flag indicating a valid `TLS_GET_RECORD_TYPE` control message was populated.
pub(crate) const WIN_TLS_FLAG_HAS_RECORD_TYPE: u32 = 1 << 1;

/// Decodes a completed kTLS receive, failing closed on `MSG_CTRUNC` or missing record type on a
/// non-EOF read.
pub(crate) fn decode_win_tls_recv(
    record_type: u8,
    flags: u32,
    bytes_received: usize,
) -> io::Result<(usize, TlsRecordType)> {
    if (flags & WIN_TLS_FLAG_CTRUNC) != 0 {
        return Err(io::Error::other(
            "TLS control message buffer truncated (MSG_CTRUNC)",
        ));
    }
    if bytes_received == 0 {
        return Ok((0, TlsRecordType::APPLICATION_DATA));
    }
    if (flags & WIN_TLS_FLAG_HAS_RECORD_TYPE) == 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "missing SOL_TLS TLS_GET_RECORD_TYPE control message on non-EOF kTLS receive",
        ));
    }
    Ok((bytes_received, TlsRecordType(record_type)))
}

/// `IORING_VERSION_3`: the version that adds file writes.
pub(crate) const IORING_VERSION_3: u32 = 300;

/// The layout of `OVERLAPPED`: the system writes the result into it, and a dequeued packet leads
/// back to it.
#[repr(C)]
#[derive(Debug, Default)]
pub(crate) struct Overlapped {
    pub internal: usize,
    pub internal_high: usize,
    pub offset: u32,
    pub offset_high: u32,
    pub event: usize,
}

impl Overlapped {
    /// `Internal` (the call's `NTSTATUS`, `STATUS_PENDING` until it completes), loaded as an
    /// atomic: the kernel writes it.
    ///
    /// # Safety
    /// `ov` points at a valid `OVERLAPPED`.
    pub(crate) unsafe fn load_internal(ov: *const Self) -> usize {
        // SAFETY: by this function's contract; `usize` and `AtomicUsize` have the same layout.
        unsafe {
            AtomicUsize::from_ptr((&raw const (*ov).internal).cast_mut()).load(Ordering::Acquire)
        }
    }

    /// `InternalHigh` (the bytes the call moved), loaded as an atomic.
    ///
    /// # Safety
    /// As [`load_internal`](Self::load_internal).
    pub(crate) unsafe fn load_internal_high(ov: *const Self) -> usize {
        // SAFETY: by this function's contract.
        unsafe {
            AtomicUsize::from_ptr((&raw const (*ov).internal_high).cast_mut())
                .load(Ordering::Acquire)
        }
    }

    /// The kernel's writes of a completed call (for the simulated `Sys`).
    ///
    /// # Safety
    /// As [`load_internal`](Self::load_internal), and no other thread reads it at once.
    #[cfg(test)]
    pub(crate) unsafe fn store_result(ov: *mut Self, status: usize, bytes: usize) {
        // SAFETY: by this function's contract.
        unsafe {
            AtomicUsize::from_ptr(&raw mut (*ov).internal_high).store(bytes, Ordering::Release);
            AtomicUsize::from_ptr(&raw mut (*ov).internal).store(status, Ordering::Release);
        }
    }

    /// Cleared for a new operation at `offset` (for handles that have a file position).
    pub(crate) fn reset(&mut self, offset: u64) {
        *self = Self {
            offset: offset as u32,
            offset_high: (offset >> 32) as u32,
            ..Self::default()
        };
    }
}

/// A socket address in the layout of `SOCKADDR_STORAGE` (128 bytes, 8-aligned).
#[repr(C, align(8))]
pub(crate) struct SockAddr {
    bytes: [u8; 128],
    len: i32,
}

impl SockAddr {
    pub(crate) fn empty() -> Self {
        Self {
            bytes: [0u8; 128],
            len: 128,
        }
    }

    pub(crate) fn new(to: SocketAddr) -> Self {
        let mut bytes = [0u8; 128];
        let len = match to {
            SocketAddr::V4(v4) => {
                // sockaddr_in: family, port (network order), address, 8 bytes of zeros.
                bytes[0..2].copy_from_slice(&2u16.to_ne_bytes());
                bytes[2..4].copy_from_slice(&v4.port().to_be_bytes());
                bytes[4..8].copy_from_slice(&v4.ip().octets());
                16
            }
            SocketAddr::V6(v6) => {
                // sockaddr_in6: family, port, flow info, address, scope id.
                bytes[0..2].copy_from_slice(&23u16.to_ne_bytes());
                bytes[2..4].copy_from_slice(&v6.port().to_be_bytes());
                bytes[4..8].copy_from_slice(&v6.flowinfo().to_ne_bytes());
                bytes[8..24].copy_from_slice(&v6.ip().octets());
                bytes[24..28].copy_from_slice(&v6.scope_id().to_ne_bytes());
                28
            }
        };
        Self { bytes, len }
    }

    /// The unspecified address (port 0) of `like`'s family, to bind a socket before `ConnectEx`.
    pub(crate) fn unspecified(like: SocketAddr) -> Self {
        let any = match like {
            SocketAddr::V4(_) => SocketAddr::from(([0u8; 4], 0)),
            SocketAddr::V6(_) => SocketAddr::from(([0u8; 16], 0)),
        };
        Self::new(any)
    }

    pub(crate) fn as_ptr(&self) -> *const u8 {
        self.bytes.as_ptr()
    }

    pub(crate) fn as_mut_ptr(&mut self) -> *mut u8 {
        self.bytes.as_mut_ptr()
    }

    pub(crate) fn len(&self) -> i32 {
        self.len
    }

    pub(crate) fn to_socket_addr(&self, actual_len: i32) -> io::Result<SocketAddr> {
        if actual_len < 2 || actual_len as usize > self.bytes.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("invalid Windows sockaddr length {actual_len}"),
            ));
        }
        let family = u16::from_ne_bytes([self.bytes[0], self.bytes[1]]);
        match family {
            2 => {
                if actual_len < 16 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("truncated IPv4 sockaddr length {actual_len}"),
                    ));
                }
                let port = u16::from_be_bytes([self.bytes[2], self.bytes[3]]);
                let ip = Ipv4Addr::new(self.bytes[4], self.bytes[5], self.bytes[6], self.bytes[7]);
                Ok(SocketAddr::V4(SocketAddrV4::new(ip, port)))
            }
            23 => {
                if actual_len < 28 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("truncated IPv6 sockaddr length {actual_len}"),
                    ));
                }
                let port = u16::from_be_bytes([self.bytes[2], self.bytes[3]]);
                let flowinfo = u32::from_ne_bytes([
                    self.bytes[4],
                    self.bytes[5],
                    self.bytes[6],
                    self.bytes[7],
                ]);
                let mut octets = [0u8; 16];
                octets.copy_from_slice(&self.bytes[8..24]);
                let scope_id = u32::from_ne_bytes([
                    self.bytes[24],
                    self.bytes[25],
                    self.bytes[26],
                    self.bytes[27],
                ]);
                Ok(SocketAddr::V6(SocketAddrV6::new(
                    Ipv6Addr::from(octets),
                    port,
                    flowinfo,
                    scope_id,
                )))
            }
            other => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unsupported Windows sockaddr family {other}"),
            )),
        }
    }

    #[cfg(test)]
    pub(crate) fn family(&self) -> u16 {
        u16::from_ne_bytes([self.bytes[0], self.bytes[1]])
    }
}

/// `STATUS_PENDING`: the value an `OVERLAPPED`'s `Internal` holds until its call completes.
pub(crate) const STATUS_PENDING: i32 = 0x103;
/// `STATUS_CANCELLED`: how a call that was cancelled ends.
pub(crate) const STATUS_CANCELLED: i32 = 0xC000_0120_u32 as i32;
/// `STATUS_END_OF_FILE`.
pub(crate) const STATUS_END_OF_FILE: i32 = 0xC000_0011_u32 as i32;

/// Whether an `NTSTATUS` is a warning (severity 2): the I/O manager still queues a completion
/// packet for a call that returns one, although the call reports failure.
pub(crate) fn is_nt_warning(status: i32) -> bool {
    (status as u32) >> 30 == 2
}

/// A packet dequeued from a completion port: the `OVERLAPPED` it carries and the byte count it
/// reports. The call's status and bytes are read from the `OVERLAPPED` (`Internal` and
/// `InternalHigh`, which are documented), and the packet's count is only checked against them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Packet {
    /// The address of the `OVERLAPPED` the packet carries.
    pub overlapped: usize,
    pub bytes: u32,
}

/// How a handle makes calls behave.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct HandleMode {
    /// Opened without overlapped I/O: its calls block the caller.
    pub synchronous: bool,
    /// "Skip the port on success" is set: a call that completes at once queues no packet.
    pub skips_port_on_success: bool,
}

/// What the OS says about its kernel ring (IoRing).
#[derive(Clone, Copy, Debug)]
pub(crate) struct RingProbe {
    /// The highest ring version it offers (`IORING_VERSION_3` is 300).
    pub version: u32,
    /// The "ring" is emulated in user mode: it has no kernel queue behind it.
    pub emulated: bool,
    /// File reads are supported.
    pub read: bool,
    /// File writes are supported.
    pub write: bool,
}

/// A popped ring completion.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cqe {
    pub user_data: usize,
    /// An `HRESULT`.
    pub result: i32,
    /// The bytes moved.
    pub info: usize,
}

/// Why a ring entry was not built.
#[derive(Debug)]
pub(crate) enum BuildError {
    /// The submission queue is full: try again after a submit.
    Full,
    Other(io::Error),
}

/// Every Windows call of the engine. A method that takes a pointer is `unsafe`: the caller
/// guarantees what its safety comment says.
///
/// An asynchronous call returns `Ok(())` when a completion packet (or ring completion) will
/// follow, and `Err` when the call failed at once and none will. A call that reports failure with
/// a warning status (`ERROR_MORE_DATA`, `WSAEMSGSIZE`) still queues a packet, so it returns `Ok`.
/// The engine does not complete an operation until its call has returned, so the implementation
/// may read the `OVERLAPPED` after the call to tell the two apart.
pub(crate) trait Sys: Send + Sync + 'static {
    // ---- the completion port
    fn create_port(&self) -> io::Result<Handle>;
    fn close_port(&self, port: Handle);
    /// Associates `handle` with `port`; a handle that is already associated is fine.
    fn associate(&self, port: Handle, handle: Handle) -> io::Result<()>;
    /// Appends up to `max` packets to `out`, taking none and never waiting if there are none.
    fn dequeue(&self, port: Handle, out: &mut Vec<Packet>, max: usize) -> io::Result<()>;
    /// Queues a packet that carries `overlapped` (tests).
    #[cfg_attr(not(test), allow(dead_code))]
    fn post(&self, port: Handle, overlapped: usize) -> io::Result<()>;
    /// How the handle (a file, or with `socket` a socket) makes calls behave. A failed query of a
    /// socket is not an error: it reads as the default mode.
    fn handle_mode(&self, handle: Handle, socket: bool) -> io::Result<HandleMode>;
    /// An `NTSTATUS` of a finished call as an error (Win32 codes; Winsock codes for `socket`).
    fn status_error(&self, status: i32, socket: bool) -> io::Error;

    // ---- overlapped calls
    /// # Safety
    /// `file` is open for overlapped I/O and associated with the port; `buf` is valid for `len`
    /// bytes and `ov` is valid, both until the packet is dequeued (or the call failed).
    unsafe fn read_file(
        &self,
        file: Handle,
        buf: *mut u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// # Safety
    /// As [`read_file`](Self::read_file).
    unsafe fn write_file(
        &self,
        file: Handle,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// # Safety
    /// As [`read_file`](Self::read_file), for a connected socket.
    unsafe fn send(
        &self,
        sock: Handle,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// Vectored send (`WSASend` with `count` [`WsaBuf`] descriptors).
    ///
    /// # Safety
    /// As [`read_file`](Self::read_file), for a connected socket; `bufs` points to `count` valid
    /// [`WsaBuf`] entries whose backing byte slices and `ov` stay valid until the packet is
    /// dequeued (or the call failed).
    unsafe fn send_vectored(
        &self,
        sock: Handle,
        bufs: *const WsaBuf,
        count: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// # Safety
    /// As [`read_file`](Self::read_file), for a connected socket.
    unsafe fn recv(
        &self,
        sock: Handle,
        buf: *mut u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// # Safety
    /// As [`read_file`](Self::read_file), and `to` is valid until the packet is dequeued.
    unsafe fn send_to(
        &self,
        sock: Handle,
        buf: *const u8,
        len: u32,
        to: *const SockAddr,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// `WSASendMsg` (or `WSASendTo` fallback when no control data is set and `WSASendMsg` is
    /// unavailable).
    ///
    /// # Safety
    /// As [`read_file`](Self::read_file); `msg` and the buffers/address/control buffer it points
    /// to remain valid until the packet is dequeued (or the call failed).
    unsafe fn send_udp(
        &self,
        sock: Handle,
        msg: *const WsaMsg,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// `WSARecvMsg` (or `WSARecvFrom` fallback when `WSARecvMsg` is unavailable).
    ///
    /// # Safety
    /// As [`read_file`](Self::read_file); `msg` and the writable buffers/address/control buffer it
    /// points to remain valid until the packet is dequeued (or the call failed).
    unsafe fn recv_udp(
        &self,
        sock: Handle,
        msg: *mut WsaMsg,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// Receives one kTLS record (`Unsupported` on real Windows; simulated in tests).
    ///
    /// # Safety
    /// As [`read_file`](Self::read_file); `record_type_out` and `flags_out` remain valid until the
    /// packet is dequeued (or the call failed).
    unsafe fn recv_tls(
        &self,
        sock: Handle,
        buf: *mut u8,
        len: u32,
        record_type_out: *mut u8,
        flags_out: *mut u32,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// Sends one outbound kTLS control record (`Unsupported` on real Windows; simulated in tests).
    ///
    /// # Safety
    /// As [`read_file`](Self::read_file).
    unsafe fn send_tls_control(
        &self,
        sock: Handle,
        record_type: u8,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// `AcceptEx` into `accepted`, with `addr_buf` ([`ACCEPT_BUF`] bytes) for the two addresses.
    ///
    /// # Safety
    /// As [`read_file`](Self::read_file), for a listening socket; `accepted` is a fresh socket
    /// and `addr_buf` is valid for [`ACCEPT_BUF`] bytes until the packet is dequeued.
    unsafe fn accept(
        &self,
        listener: Handle,
        accepted: Handle,
        addr_buf: *mut u8,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// `ConnectEx` on a bound socket.
    ///
    /// # Safety
    /// As [`read_file`](Self::read_file), and `to` is valid until the packet is dequeued.
    unsafe fn connect(
        &self,
        sock: Handle,
        to: *const SockAddr,
        ov: *mut Overlapped,
    ) -> io::Result<()>;
    /// Asks the kernel to cancel the call of `handle` that was given `ov` (`CancelIoEx`); never
    /// waits. A call that has already ended is not found and nothing happens. A call that is
    /// cancelled still queues its packet, with `STATUS_CANCELLED`.
    ///
    /// # Safety
    /// `ov` is valid.
    unsafe fn cancel_io(&self, handle: Handle, ov: *mut Overlapped);
    /// The engine's clock: nanoseconds from some fixed point, never going back.
    fn now_ns(&self) -> u64;
    // ---- sockets
    /// A new overlapped, non-inheritable stream socket of `listener`'s family.
    fn accept_socket(&self, listener: Handle) -> io::Result<Handle>;
    fn close_socket(&self, sock: Handle);
    /// A new unconnected, overlapped, non-inheritable stream socket of `to`'s family, for the caller to own.
    fn new_socket(&self, to: std::net::SocketAddr) -> io::Result<Handle>;
    /// Binds `sock` to the unspecified address of `to`'s family, if it is not bound.
    fn bind_any(&self, sock: Handle, to: &SockAddr) -> io::Result<()>;
    fn update_accept(&self, accepted: Handle, listener: Handle) -> io::Result<()>;
    fn update_connect(&self, sock: Handle) -> io::Result<()>;
    /// Sets `IPPROTO_TCP` / `TCP_NODELAY` on `sock`.
    fn set_tcp_nodelay(&self, sock: Handle, nodelay: bool) -> io::Result<()>;
    /// Creates, configures, probes, and binds an overlapped UDP socket on `bind`.
    fn udp_socket_bind(
        &self,
        bind: SocketAddr,
        opts: UdpSocketOptions,
    ) -> io::Result<(Handle, UdpCapabilities)>;

    // ---- files, on the OS thread pool
    /// `CreateFileW`, for overlapped I/O. Blocks: the engine calls it on the pool.
    fn open_file(&self, path: &Path, spec: OpenSpec) -> io::Result<Handle>;
    /// `MoveFileExW`, replacing. Blocks: the engine calls it on the pool.
    fn rename(&self, from: &Path, to: &Path) -> io::Result<()>;
    /// `MoveFileExW`, replacing and flushing to disk (`MOVEFILE_REPLACE_EXISTING |
    /// MOVEFILE_WRITE_THROUGH`). Blocks: the engine calls it on the pool.
    fn rename_durable(&self, from: &Path, to: &Path) -> io::Result<()>;
    /// `GetFileSizeEx`. Blocks: the engine calls it on the pool.
    fn file_len(&self, file: Handle) -> io::Result<u64>;
    /// `FlushFileBuffers` (flushes both data and metadata on Windows). Blocks: the engine calls it
    /// on the pool.
    fn sync_file(&self, file: Handle) -> io::Result<()>;
    /// `SetFileInformationByHandle` with `FileEndOfFileInfo` (does not alter the file pointer).
    /// Blocks: the engine calls it on the pool.
    fn truncate_file(&self, file: Handle, len: i64) -> io::Result<()>;
    /// `DeleteFileW` (removes a file, never a directory). Blocks: the engine calls it on the pool.
    fn unlink(&self, path: &Path) -> io::Result<()>;
    /// Lists the entries of the directory at `path` (excluding `.` and `..`). Blocks: the engine
    /// calls it on the pool.
    fn list_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>>;
    /// `CreateDirectoryW`. Blocks: the engine calls it on the pool.
    fn create_dir(&self, path: &Path) -> io::Result<()>;
    /// Creates `path` and any missing parent directories. Blocks: the engine calls it on the pool.
    fn create_dir_all(&self, path: &Path) -> io::Result<()>;
    /// Runs `job` once on the OS thread pool.
    fn run_on_pool(&self, job: Box<dyn FnOnce() + Send + 'static>) -> io::Result<()>;

    // ---- the kernel ring
    /// What the OS offers, or `None` where there is no usable IoRing.
    fn ring_probe(&self) -> Option<RingProbe>;
    /// A ring with `entries` submission entries (and twice as many completions).
    fn ring_create(&self, entries: u32) -> io::Result<Handle>;
    fn ring_close(&self, ring: Handle);
    /// Builds a read entry.
    ///
    /// # Safety
    /// `file` is open for overlapped I/O; `buf` is valid for `len` bytes until the completion is
    /// popped.
    unsafe fn ring_read(
        &self,
        ring: Handle,
        file: Handle,
        buf: *mut u8,
        len: u32,
        offset: u64,
        user_data: usize,
    ) -> Result<(), BuildError>;
    /// Builds a write entry.
    ///
    /// # Safety
    /// As [`ring_read`](Self::ring_read).
    unsafe fn ring_write(
        &self,
        ring: Handle,
        file: Handle,
        buf: *const u8,
        len: u32,
        offset: u64,
        user_data: usize,
    ) -> Result<(), BuildError>;
    /// Hands the built entries to the kernel; never waits.
    fn ring_submit(&self, ring: Handle) -> io::Result<()>;
    /// The next completion, if there is one.
    fn ring_pop(&self, ring: Handle) -> io::Result<Option<Cqe>>;
}

/// The bytes `AcceptEx` needs for the local and remote addresses: two of (the largest address
/// plus 16).
pub(crate) const ACCEPT_BUF: usize = 2 * (128 + 16);

/// The `HRESULT` of an IoRing completion as an error: a Win32 failure keeps its code.
pub(crate) fn hresult_error(hr: i32) -> io::Error {
    const FACILITY_WIN32: u32 = 7;
    let bits = hr as u32;
    if (bits >> 16) & 0x1fff == FACILITY_WIN32 {
        io::Error::from_raw_os_error((bits & 0xffff) as i32)
    } else {
        io::Error::other(format!("an IoRing operation failed (HRESULT {bits:#010x})"))
    }
}

/// A path as a verbatim path (`\\?\`), for a path too long for the ordinary Win32 limit. `path`
/// is absolute and normalized (no `.` or `..`, backslashes only); anything else is `None`.
pub(crate) fn verbatim_path(path: &str) -> Option<String> {
    if path.starts_with(r"\\?\") || path.starts_with(r"\\.\") {
        return None;
    }
    if let Some(unc) = path.strip_prefix(r"\\") {
        return Some(format!(r"\\?\UNC\{unc}"));
    }
    let bytes = path.as_bytes();
    if bytes.len() >= 3 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' && bytes[2] == b'\\' {
        return Some(format!(r"\\?\{path}"));
    }
    None
}

/// The Winsock error of a socket call's `NTSTATUS`, for the statuses whose Win32 translation
/// differs from it (the table `libuv` keeps for the same reason). `None`: use the Win32 error.
pub(crate) fn socket_status_error(status: i32) -> Option<i32> {
    Some(match status as u32 {
        0xC000_0236 => 10061, // STATUS_CONNECTION_REFUSED: WSAECONNREFUSED
        0xC000_020D | 0xC000_013C | 0xC000_023F => 10054, // reset, remote disconnect, port unreachable: WSAECONNRESET
        0xC000_0241 => 10053, // STATUS_CONNECTION_ABORTED: WSAECONNABORTED
        0xC000_023D => 10065, // STATUS_HOST_UNREACHABLE: WSAEHOSTUNREACH
        0xC000_023C => 10051, // STATUS_NETWORK_UNREACHABLE: WSAENETUNREACH
        0xC000_00B5 => 10060, // STATUS_IO_TIMEOUT: WSAETIMEDOUT
        0x8000_0005 => 10040, // STATUS_BUFFER_OVERFLOW: WSAEMSGSIZE
        _ => return None,
    })
}

/// `ERROR_HANDLE_EOF` and `ERROR_BROKEN_PIPE`: a read at the end of the data.
pub(crate) fn is_end_of_file(error: &io::Error) -> bool {
    matches!(error.raw_os_error(), Some(38 | 109))
}
