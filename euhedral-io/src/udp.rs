//! Non-blocking UDP sockets, `PKTINFO`/ECN ancillary metadata, and GSO/GRO offload types.

use std::fmt;
use std::io;
use std::net::{IpAddr, SocketAddr};
use std::num::NonZeroU16;

use crate::IoBuf;

/// Aligned ancillary control-message buffer size for UDP `sendmsg`/`recvmsg` and
/// `WSASendMsg`/`WSARecvMsg` (256 bytes = `[u64; 32]`, well above worst-case IPv6 `PKTINFO` +
/// `TCLASS` + `UDP_GRO`).
pub(crate) const UDP_CMSG_WORDS: usize = 32;
pub(crate) const UDP_CMSG_BYTES: usize = UDP_CMSG_WORDS * size_of::<u64>();

/// Explicit Congestion Notification (ECN) codepoint carried in IP TOS/TCLASS low 2 bits.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EcnCodepoint {
    /// ECN-Capable Transport(0), RFC 3168 (`0b10`).
    Ect0 = 0b10,
    /// ECN-Capable Transport(1), RFC 3168 / L4S (`0b01`).
    Ect1 = 0b01,
    /// Congestion Experienced (`0b11`).
    Ce = 0b11,
}

impl EcnCodepoint {
    /// Returns the explicit 2-bit discriminant (`0b01`, `0b10`, or `0b11`).
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes an [`EcnCodepoint`] from its exact 2-bit discriminant (`0b00` Not-ECT returns `None`).
    pub const fn from_u8(value: u8) -> Option<Self> {
        match value {
            0b10 => Some(Self::Ect0),
            0b01 => Some(Self::Ect1),
            0b11 => Some(Self::Ce),
            _ => None,
        }
    }

    /// Extracts the ECN codepoint from the low 2 bits of an IPv4 TOS or IPv6 Traffic Class byte.
    pub const fn from_tos_bits(tos: u8) -> Option<Self> {
        Self::from_u8(tos & 0b11)
    }

    /// Encodes this ECN codepoint into an IPv4 TOS / IPv6 Traffic Class byte (DSCP bits zero).
    pub const fn to_tos_bits(self) -> u8 {
        self as u8
    }
}

/// Configuration for [`AsyncIo::udp_socket_bind`](crate::AsyncIo::udp_socket_bind).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpSocketOptions {
    /// Allow IPv4-mapped traffic on an IPv6 socket (`IPV6_V6ONLY = 0`). Ignored for IPv4 binds.
    pub dual_stack: bool,
    /// Requested `SO_RCVBUF` size in bytes, or `None` to leave the OS default.
    pub recv_buf_bytes: Option<usize>,
    /// Requested `SO_SNDBUF` size in bytes, or `None` to leave the OS default.
    pub send_buf_bytes: Option<usize>,
    /// Set Don't-Fragment / Path MTU discovery (`IP_PMTUDISC_DO` / `IP_DONTFRAGMENT`).
    pub dont_fragment: bool,
    /// Request local destination IP ancillary data (`IP_PKTINFO` / `IPV6_RECVPKTINFO`).
    pub enable_pktinfo: bool,
    /// Request ECN ancillary data (`IP_RECVTOS` / `IPV6_RECVTCLASS`).
    pub enable_ecn: bool,
    /// Request kernel UDP receive coalescing (`UDP_GRO` / `UDP_RECV_MAX_COALESCED_SIZE`).
    pub enable_gro: bool,
}

impl Default for UdpSocketOptions {
    fn default() -> Self {
        Self {
            dual_stack: false,
            recv_buf_bytes: None,
            send_buf_bytes: None,
            dont_fragment: true,
            enable_pktinfo: true,
            enable_ecn: true,
            enable_gro: true,
        }
    }
}

/// Kernel offload and ancillary metadata capabilities probed at
/// [`AsyncIo::udp_socket_bind`](crate::AsyncIo::udp_socket_bind).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpCapabilities {
    /// Maximum GSO segments accepted in one send (`1` when UDP GSO is unsupported).
    pub max_gso_segments: u16,
    /// Whether kernel UDP GRO / URO was enabled on the socket.
    pub gro_supported: bool,
    /// Whether `PKTINFO` local-IP ancillary data was enabled on the socket.
    pub pktinfo_supported: bool,
    /// Whether ECN (`TOS`/`TCLASS`) ancillary data was enabled on the socket.
    pub ecn_supported: bool,
}

/// Per-datagram (or GSO batch) metadata passed to
/// [`AsyncIo::send_udp_with`](crate::AsyncIo::send_udp_with) and
/// [`AsyncIo::send_udp_frame_with`](crate::AsyncIo::send_udp_frame_with).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpSendMeta {
    pub peer: SocketAddr,
    pub local_ip: Option<IpAddr>,
    pub ecn: Option<EcnCodepoint>,
    /// Segment size for UDP GSO (`UDP_SEGMENT` / Windows `UDP_SEND_MSG_SIZE`). `None` sends a
    /// single datagram.
    pub gso_stride: Option<NonZeroU16>,
}

/// Metadata reported by [`AsyncIo::recv_udp_with`](crate::AsyncIo::recv_udp_with) and
/// [`AsyncIo::recv_udp_frame_with`](crate::AsyncIo::recv_udp_frame_with).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpRecvMeta {
    pub peer: SocketAddr,
    pub local_ip: Option<IpAddr>,
    pub ecn: Option<EcnCodepoint>,
    /// Coalesced segment stride reported by kernel `UDP_GRO` / Windows `UDP_COALESCED_INFO`, or
    /// `bytes_received` (clamped to `u16::MAX`) for a single datagram.
    pub gro_stride: u16,
    pub bytes_received: usize,
}

/// A finished UDP send: its buffer back, and the bytes sent or the error.
#[derive(Debug)]
pub struct UdpSendDone {
    pub buf: IoBuf,
    pub result: io::Result<usize>,
}

/// A finished UDP receive: its buffer back, and the received metadata or the error.
#[derive(Debug)]
pub struct UdpRecvDone {
    pub buf: IoBuf,
    pub result: io::Result<UdpRecvMeta>,
}

/// Error payload attached to an [`io::Error`] (`io::Error::other(UdpGsoRejected)`) when the kernel
/// rejects a GSO batch send (`EIO` / `EINVAL` on Linux, `WSAEINVAL` on Windows) so callers can
/// latch GSO off on that socket and retransmit as single datagrams.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpGsoRejected;

impl UdpGsoRejected {
    /// Returns `true` if `error` carries a [`UdpGsoRejected`] payload.
    pub fn is(error: &io::Error) -> bool {
        error
            .get_ref()
            .and_then(|inner| inner.downcast_ref::<Self>())
            .is_some()
    }

    pub(crate) fn error() -> io::Error {
        io::Error::other(Self)
    }
}

impl fmt::Display for UdpGsoRejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the kernel rejected UDP GSO segmentation offload for this send")
    }
}

impl std::error::Error for UdpGsoRejected {}

#[cfg(any(target_os = "linux", target_os = "android"))]
pub(crate) mod unix {
    use std::io;
    use std::mem::zeroed;
    use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
    use std::ptr::{copy_nonoverlapping, null_mut};

    use super::{
        EcnCodepoint, UDP_CMSG_BYTES, UDP_CMSG_WORDS, UdpCapabilities, UdpGsoRejected, UdpRecvMeta,
        UdpSendMeta, UdpSocketOptions,
    };

    /// Linux kernel `UDP_MAX_SEGMENTS` (`include/linux/udp.h`).
    const LINUX_UDP_MAX_SEGMENTS: u16 = 64;

    /// Converts a [`SocketAddr`] into an inline `libc::sockaddr_storage` and its length.
    pub(crate) fn sockaddr_from_addr(to: SocketAddr) -> (libc::sockaddr_storage, libc::socklen_t) {
        // SAFETY: `sockaddr_storage` is plain old data; all zeros is valid.
        let mut storage: libc::sockaddr_storage = unsafe { zeroed() };
        let len = match to {
            SocketAddr::V4(v4) => {
                let addr = libc::sockaddr_in {
                    sin_family: libc::AF_INET as libc::sa_family_t,
                    sin_port: v4.port().to_be(),
                    sin_addr: libc::in_addr {
                        s_addr: u32::from_ne_bytes(v4.ip().octets()),
                    },
                    sin_zero: [0; 8],
                };
                // SAFETY: `sockaddr_storage` is large enough and properly aligned for `sockaddr_in`.
                unsafe {
                    std::ptr::from_mut(&mut storage)
                        .cast::<libc::sockaddr_in>()
                        .write(addr);
                }
                size_of::<libc::sockaddr_in>()
            }
            SocketAddr::V6(v6) => {
                let addr = libc::sockaddr_in6 {
                    sin6_family: libc::AF_INET6 as libc::sa_family_t,
                    sin6_port: v6.port().to_be(),
                    sin6_flowinfo: v6.flowinfo(),
                    sin6_addr: libc::in6_addr {
                        s6_addr: v6.ip().octets(),
                    },
                    sin6_scope_id: v6.scope_id(),
                };
                // SAFETY: `sockaddr_storage` is large enough and properly aligned for `sockaddr_in6`.
                unsafe {
                    std::ptr::from_mut(&mut storage)
                        .cast::<libc::sockaddr_in6>()
                        .write(addr);
                }
                size_of::<libc::sockaddr_in6>()
            }
        };
        (
            storage,
            libc::socklen_t::try_from(len).expect("sockaddr length fits socklen_t"),
        )
    }

    /// Converts a populated `libc::sockaddr_storage` and byte length back to a [`SocketAddr`].
    pub(crate) fn addr_from_sockaddr(
        storage: &libc::sockaddr_storage,
        len: libc::socklen_t,
    ) -> io::Result<SocketAddr> {
        let len = len as usize;
        match i32::from(storage.ss_family) {
            libc::AF_INET => {
                if len < size_of::<libc::sockaddr_in>() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("truncated IPv4 sockaddr length {len}"),
                    ));
                }
                // SAFETY: `storage` holds a valid `sockaddr_in` of at least `size_of::<sockaddr_in>()` bytes.
                let sin = unsafe { *std::ptr::from_ref(storage).cast::<libc::sockaddr_in>() };
                let ip = Ipv4Addr::from(sin.sin_addr.s_addr.to_ne_bytes());
                let port = u16::from_be(sin.sin_port);
                Ok(SocketAddr::V4(SocketAddrV4::new(ip, port)))
            }
            libc::AF_INET6 => {
                if len < size_of::<libc::sockaddr_in6>() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("truncated IPv6 sockaddr length {len}"),
                    ));
                }
                // SAFETY: `storage` holds a valid `sockaddr_in6` of at least `size_of::<sockaddr_in6>()` bytes.
                let sin6 = unsafe { *std::ptr::from_ref(storage).cast::<libc::sockaddr_in6>() };
                let ip = Ipv6Addr::from(sin6.sin6_addr.s6_addr);
                let port = u16::from_be(sin6.sin6_port);
                Ok(SocketAddr::V6(SocketAddrV6::new(
                    ip,
                    port,
                    sin6.sin6_flowinfo,
                    sin6.sin6_scope_id,
                )))
            }
            other => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unsupported UDP peer address family {other}"),
            )),
        }
    }

    /// Writes one control message into `cmsg_buf` at `offset`, returning the next aligned offset.
    fn push_cmsg<T: Copy>(
        hdr: &mut libc::msghdr,
        cmsg_buf: &mut [u64; UDP_CMSG_WORDS],
        written: &mut usize,
        level: libc::c_int,
        ty: libc::c_int,
        value: T,
    ) {
        let data_len = size_of::<T>() as libc::c_uint;
        // SAFETY: `CMSG_SPACE` and `CMSG_LEN` are pure arithmetic macros on `c_uint`.
        let space = unsafe { libc::CMSG_SPACE(data_len) } as usize;
        // SAFETY: as above.
        let cmsg_len = unsafe { libc::CMSG_LEN(data_len) };
        debug_assert!(
            *written + space <= UDP_CMSG_BYTES,
            "UDP cmsg buffer overflow: {} + {space} > {UDP_CMSG_BYTES}",
            *written
        );
        let base = cmsg_buf.as_mut_ptr().cast::<u8>();
        // SAFETY: `*written + space <= UDP_CMSG_BYTES` and `cmsg_buf` is 8-byte aligned while
        // `CMSG_SPACE` maintains `cmsghdr` alignment.
        unsafe {
            let ptr = base.add(*written).cast::<libc::cmsghdr>();
            let mut chdr: libc::cmsghdr = zeroed();
            chdr.cmsg_level = level;
            chdr.cmsg_type = ty;
            chdr.cmsg_len = cmsg_len as _;
            ptr.write(chdr);
            let data = libc::CMSG_DATA(ptr);
            copy_nonoverlapping(
                std::ptr::from_ref(&value).cast::<u8>(),
                data,
                size_of::<T>(),
            );
        }
        *written += space;
        hdr.msg_control = base.cast();
        hdr.msg_controllen = *written as _;
    }

    /// Populates `hdr`'s `msg_control` and `msg_controllen` from `meta` into `cmsg_buf`.
    pub(crate) fn encode_send_cmsgs(
        hdr: &mut libc::msghdr,
        cmsg_buf: &mut [u64; UDP_CMSG_WORDS],
        meta: &UdpSendMeta,
    ) {
        cmsg_buf.fill(0);
        hdr.msg_control = null_mut();
        hdr.msg_controllen = 0;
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
                    let pkt = libc::in_pktinfo {
                        ipi_ifindex: 0,
                        ipi_spec_dst: libc::in_addr {
                            s_addr: u32::from_ne_bytes(v4.octets()),
                        },
                        ipi_addr: libc::in_addr { s_addr: 0 },
                    };
                    push_cmsg(
                        hdr,
                        cmsg_buf,
                        &mut written,
                        libc::IPPROTO_IP,
                        libc::IP_PKTINFO,
                        pkt,
                    );
                }
                IpAddr::V6(v6) => {
                    let pkt = libc::in6_pktinfo {
                        ipi6_addr: libc::in6_addr {
                            s6_addr: v6.octets(),
                        },
                        ipi6_ifindex: 0,
                    };
                    push_cmsg(
                        hdr,
                        cmsg_buf,
                        &mut written,
                        libc::IPPROTO_IPV6,
                        libc::IPV6_PKTINFO,
                        pkt,
                    );
                }
            }
        }

        if let Some(ecn) = meta.ecn {
            let tos: libc::c_int = i32::from(ecn.to_tos_bits());
            let effective_ip = meta
                .local_ip
                .map(unmap_ipv4)
                .unwrap_or_else(|| unmap_ipv4(meta.peer.ip()));
            if effective_ip.is_ipv4() {
                push_cmsg(
                    hdr,
                    cmsg_buf,
                    &mut written,
                    libc::IPPROTO_IP,
                    libc::IP_TOS,
                    tos,
                );
            } else {
                push_cmsg(
                    hdr,
                    cmsg_buf,
                    &mut written,
                    libc::IPPROTO_IPV6,
                    libc::IPV6_TCLASS,
                    tos,
                );
            }
        }

        if let Some(stride) = meta.gso_stride {
            push_cmsg(
                hdr,
                cmsg_buf,
                &mut written,
                libc::SOL_UDP,
                libc::UDP_SEGMENT,
                stride.get(),
            );
        }
    }

    /// Parses a completed UDP `recvmsg` header, failing closed on `MSG_CTRUNC`.
    pub(crate) fn decode_recv_msg(
        storage: &libc::sockaddr_storage,
        hdr: &libc::msghdr,
        bytes_received: usize,
    ) -> io::Result<UdpRecvMeta> {
        if (hdr.msg_flags & libc::MSG_CTRUNC) != 0 {
            return Err(io::Error::other(
                "UDP control message buffer truncated (MSG_CTRUNC)",
            ));
        }
        let peer = addr_from_sockaddr(storage, hdr.msg_namelen)?;
        let mut local_ip: Option<IpAddr> = None;
        let mut ecn: Option<EcnCodepoint> = None;
        let mut gro_stride: Option<u16> = None;

        // SAFETY: `hdr` was populated by a completed `recvmsg` with a live aligned `msg_control`
        // buffer of `msg_controllen` bytes.
        let mut cmsg = unsafe { libc::CMSG_FIRSTHDR(hdr) };
        while !cmsg.is_null() {
            // SAFETY: `cmsg` is non-null and points within `hdr.msg_control`.
            let chdr = unsafe { *cmsg };
            // SAFETY: `CMSG_DATA` returns the payload pointer inside `cmsg`.
            let data = unsafe { libc::CMSG_DATA(cmsg) };
            // SAFETY: `CMSG_LEN(0)` is the aligned header size.
            let hdr_len = unsafe { libc::CMSG_LEN(0) } as usize;
            let data_len = (chdr.cmsg_len as usize).saturating_sub(hdr_len);

            match (chdr.cmsg_level, chdr.cmsg_type) {
                (libc::IPPROTO_IP, libc::IP_PKTINFO)
                    if data_len >= size_of::<libc::in_pktinfo>() =>
                {
                    // SAFETY: `libc::in_pktinfo` is a C POD struct; all zeros is valid.
                    let mut pkt: libc::in_pktinfo = unsafe { zeroed() };
                    // SAFETY: `data_len >= size_of::<in_pktinfo>()`.
                    unsafe {
                        copy_nonoverlapping(
                            data,
                            std::ptr::from_mut(&mut pkt).cast::<u8>(),
                            size_of::<libc::in_pktinfo>(),
                        );
                    }
                    local_ip = Some(IpAddr::V4(Ipv4Addr::from(
                        pkt.ipi_addr.s_addr.to_ne_bytes(),
                    )));
                }
                (libc::IPPROTO_IPV6, libc::IPV6_PKTINFO)
                    if data_len >= size_of::<libc::in6_pktinfo>() =>
                {
                    // SAFETY: `libc::in6_pktinfo` is a C POD struct; all zeros is valid.
                    let mut pkt: libc::in6_pktinfo = unsafe { zeroed() };
                    // SAFETY: `data_len >= size_of::<in6_pktinfo>()`.
                    unsafe {
                        copy_nonoverlapping(
                            data,
                            std::ptr::from_mut(&mut pkt).cast::<u8>(),
                            size_of::<libc::in6_pktinfo>(),
                        );
                    }
                    local_ip = Some(IpAddr::V6(Ipv6Addr::from(pkt.ipi6_addr.s6_addr)));
                }
                (libc::IPPROTO_IP, libc::IP_TOS | libc::IP_RECVTOS) if data_len >= 1 => {
                    let tos = if data_len >= size_of::<libc::c_int>() {
                        let mut val: libc::c_int = 0;
                        // SAFETY: `data_len >= size_of::<c_int>()`.
                        unsafe {
                            copy_nonoverlapping(
                                data,
                                std::ptr::from_mut(&mut val).cast::<u8>(),
                                size_of::<libc::c_int>(),
                            );
                        }
                        (val & 0xFF) as u8
                    } else {
                        // SAFETY: `data_len >= 1`.
                        unsafe { *data }
                    };
                    ecn = EcnCodepoint::from_tos_bits(tos);
                }
                (libc::IPPROTO_IPV6, libc::IPV6_TCLASS) if data_len >= size_of::<libc::c_int>() => {
                    let mut val: libc::c_int = 0;
                    // SAFETY: `data_len >= size_of::<c_int>()`.
                    unsafe {
                        copy_nonoverlapping(
                            data,
                            std::ptr::from_mut(&mut val).cast::<u8>(),
                            size_of::<libc::c_int>(),
                        );
                    }
                    ecn = EcnCodepoint::from_tos_bits((val & 0xFF) as u8);
                }
                (libc::SOL_UDP, libc::UDP_GRO) if data_len >= size_of::<u16>() => {
                    let mut val = 0u16;
                    // SAFETY: `data_len >= size_of::<u16>()`.
                    unsafe {
                        copy_nonoverlapping(
                            data,
                            std::ptr::from_mut(&mut val).cast::<u8>(),
                            size_of::<u16>(),
                        );
                    }
                    gro_stride = Some(val);
                }
                _ => {}
            }

            // SAFETY: advancing to the next cmsg within `hdr`.
            cmsg = unsafe { libc::CMSG_NXTHDR(hdr, cmsg) };
        }

        Ok(UdpRecvMeta {
            peer,
            local_ip,
            ecn,
            gro_stride: gro_stride
                .unwrap_or_else(|| u16::try_from(bytes_received).unwrap_or(u16::MAX)),
            bytes_received,
        })
    }

    /// Maps Linux `sendmsg` GSO errors (`EIO` / `EINVAL`) when `gso_stride.is_some()` to
    /// [`UdpGsoRejected`].
    pub(crate) fn map_send_error(error: io::Error, has_gso: bool) -> io::Error {
        if has_gso && matches!(error.raw_os_error(), Some(libc::EIO | libc::EINVAL)) {
            UdpGsoRejected::error()
        } else {
            error
        }
    }

    fn set_sockopt_int(
        fd: RawFd,
        level: libc::c_int,
        name: libc::c_int,
        value: libc::c_int,
    ) -> io::Result<()> {
        // SAFETY: `value` is a live `c_int` of size `size_of::<c_int>()`.
        let rc = unsafe {
            libc::setsockopt(
                fd,
                level,
                name,
                std::ptr::from_ref(&value).cast(),
                size_of::<libc::c_int>() as libc::socklen_t,
            )
        };
        if rc < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(())
        }
    }

    /// Creates, configures, probes, and binds a non-blocking-ready UDP socket on Linux/Android.
    pub(crate) fn bind_udp_socket(
        bind: SocketAddr,
        opts: UdpSocketOptions,
    ) -> io::Result<(OwnedFd, UdpCapabilities)> {
        let family = if bind.is_ipv4() {
            libc::AF_INET
        } else {
            libc::AF_INET6
        };
        // SAFETY: plain `socket(2)` call reading no user memory.
        let raw = unsafe { libc::socket(family, libc::SOCK_DGRAM | libc::SOCK_CLOEXEC, 0) };
        if raw < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `raw` is a newly created descriptor exclusively owned here.
        let owned = unsafe { OwnedFd::from_raw_fd(raw) };
        let fd = owned.as_raw_fd();

        if bind.is_ipv6() {
            let v6only = libc::c_int::from(!opts.dual_stack);
            set_sockopt_int(fd, libc::IPPROTO_IPV6, libc::IPV6_V6ONLY, v6only)?;
        }

        if let Some(size) = opts.recv_buf_bytes {
            let clamped = libc::c_int::try_from(size).unwrap_or(libc::c_int::MAX);
            set_sockopt_int(fd, libc::SOL_SOCKET, libc::SO_RCVBUF, clamped)?;
        }
        if let Some(size) = opts.send_buf_bytes {
            let clamped = libc::c_int::try_from(size).unwrap_or(libc::c_int::MAX);
            set_sockopt_int(fd, libc::SOL_SOCKET, libc::SO_SNDBUF, clamped)?;
        }

        if opts.dont_fragment {
            if bind.is_ipv4() {
                let _ = set_sockopt_int(
                    fd,
                    libc::IPPROTO_IP,
                    libc::IP_MTU_DISCOVER,
                    libc::IP_PMTUDISC_DO,
                );
            } else {
                let _ = set_sockopt_int(
                    fd,
                    libc::IPPROTO_IPV6,
                    libc::IPV6_MTU_DISCOVER,
                    libc::IPV6_PMTUDISC_DO,
                );
                if opts.dual_stack {
                    let _ = set_sockopt_int(
                        fd,
                        libc::IPPROTO_IP,
                        libc::IP_MTU_DISCOVER,
                        libc::IP_PMTUDISC_DO,
                    );
                }
            }
        }

        let pktinfo_supported = if opts.enable_pktinfo {
            if bind.is_ipv4() {
                set_sockopt_int(fd, libc::IPPROTO_IP, libc::IP_PKTINFO, 1).is_ok()
            } else {
                let v6 = set_sockopt_int(fd, libc::IPPROTO_IPV6, libc::IPV6_RECVPKTINFO, 1).is_ok();
                if opts.dual_stack {
                    let v4 = set_sockopt_int(fd, libc::IPPROTO_IP, libc::IP_PKTINFO, 1).is_ok();
                    v6 && v4
                } else {
                    v6
                }
            }
        } else {
            false
        };

        let ecn_supported = if opts.enable_ecn {
            if bind.is_ipv4() {
                set_sockopt_int(fd, libc::IPPROTO_IP, libc::IP_RECVTOS, 1).is_ok()
            } else {
                let v6 = set_sockopt_int(fd, libc::IPPROTO_IPV6, libc::IPV6_RECVTCLASS, 1).is_ok();
                if opts.dual_stack {
                    let v4 = set_sockopt_int(fd, libc::IPPROTO_IP, libc::IP_RECVTOS, 1).is_ok();
                    v6 && v4
                } else {
                    v6
                }
            }
        } else {
            false
        };

        let gro_supported = if opts.enable_gro {
            set_sockopt_int(fd, libc::SOL_UDP, libc::UDP_GRO, 1).is_ok()
        } else {
            false
        };

        // Setting `UDP_SEGMENT` to 0 leaves default per-socket GSO disabled while probing whether
        // the kernel supports `SOL_UDP` / `UDP_SEGMENT` (Linux 4.18+).
        let max_gso_segments = if set_sockopt_int(fd, libc::SOL_UDP, libc::UDP_SEGMENT, 0).is_ok() {
            LINUX_UDP_MAX_SEGMENTS
        } else {
            1
        };

        let (storage, addr_len) = sockaddr_from_addr(bind);
        // SAFETY: `storage` holds a valid sockaddr of `addr_len` bytes for `bind(2)`.
        let rc = unsafe { libc::bind(fd, std::ptr::from_ref(&storage).cast(), addr_len) };
        if rc < 0 {
            return Err(io::Error::last_os_error());
        }

        Ok((
            owned,
            UdpCapabilities {
                max_gso_segments,
                gro_supported,
                pktinfo_supported,
                ecn_supported,
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{EcnCodepoint, UdpGsoRejected, UdpSocketOptions};

    #[test]
    fn ecn_codepoint_discriminants_and_tos_bits_round_trip() {
        for (bits, expected) in [
            (0b10u8, EcnCodepoint::Ect0),
            (0b01u8, EcnCodepoint::Ect1),
            (0b11u8, EcnCodepoint::Ce),
        ] {
            assert_eq!(expected.as_u8(), bits);
            assert_eq!(expected.to_tos_bits(), bits);
            assert_eq!(EcnCodepoint::from_u8(bits), Some(expected));
            // DSCP upper bits are masked out by `from_tos_bits`.
            assert_eq!(
                EcnCodepoint::from_tos_bits(0b1011_0000 | bits),
                Some(expected)
            );
        }
        assert_eq!(EcnCodepoint::from_u8(0b00), None);
        assert_eq!(EcnCodepoint::from_u8(0b100), None);
        assert_eq!(EcnCodepoint::from_tos_bits(0b1111_1100), None);
    }

    #[test]
    fn udp_gso_rejected_payload_and_default_options() {
        let err = UdpGsoRejected::error();
        assert!(UdpGsoRejected::is(&err));
        assert!(!UdpGsoRejected::is(&std::io::Error::other("unrelated")));
        assert!(!err.to_string().is_empty());

        let opts = UdpSocketOptions::default();
        assert!(!opts.dual_stack);
        assert!(opts.dont_fragment);
        assert!(opts.enable_pktinfo);
        assert!(opts.enable_ecn);
        assert!(opts.enable_gro);
        assert_eq!(opts.recv_buf_bytes, None);
        assert_eq!(opts.send_buf_bytes, None);
    }

    #[cfg(all(any(target_os = "linux", target_os = "android"), not(miri)))]
    #[test]
    fn ipv4_mapped_ipv6_udp_encodes_ip_pktinfo_and_ip_tos_not_ipv6_cmsgs() {
        use std::mem::zeroed;
        use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

        use super::{UDP_CMSG_WORDS, UdpSendMeta, unix::encode_send_cmsgs};

        let collect_cmsgs = |meta: &UdpSendMeta| -> Vec<(libc::c_int, libc::c_int)> {
            let mut cmsg_buf = [0u64; UDP_CMSG_WORDS];
            // SAFETY: `libc::msghdr` is a C POD struct.
            let mut hdr: libc::msghdr = unsafe { zeroed() };
            encode_send_cmsgs(&mut hdr, &mut cmsg_buf, meta);
            let mut found = Vec::new();
            // SAFETY: `hdr` points into live `cmsg_buf`.
            let mut ptr = unsafe { libc::CMSG_FIRSTHDR(&hdr) };
            while !ptr.is_null() {
                // SAFETY: `ptr` is valid within `cmsg_buf`.
                let chdr = unsafe { *ptr };
                found.push((chdr.cmsg_level, chdr.cmsg_type));
                if chdr.cmsg_level == libc::IPPROTO_IP && chdr.cmsg_type == libc::IP_PKTINFO {
                    // SAFETY: `libc::in_pktinfo` is a C POD struct.
                    let mut pkt: libc::in_pktinfo = unsafe { zeroed() };
                    // SAFETY: `IP_PKTINFO` carries `libc::in_pktinfo`.
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            libc::CMSG_DATA(ptr),
                            std::ptr::from_mut(&mut pkt).cast::<u8>(),
                            size_of::<libc::in_pktinfo>(),
                        );
                    }
                    assert_eq!(
                        pkt.ipi_spec_dst.s_addr.to_ne_bytes(),
                        Ipv4Addr::LOCALHOST.octets()
                    );
                }
                // SAFETY: advancing to next cmsg in `hdr`.
                ptr = unsafe { libc::CMSG_NXTHDR(&hdr, ptr) };
            }
            found
        };

        let mapped_ip = IpAddr::V6(Ipv4Addr::LOCALHOST.to_ipv6_mapped());
        let mapped_peer = SocketAddr::new(mapped_ip, 5555);

        // IPv4-mapped IPv6 peer + mapped local_ip -> IP_PKTINFO + IP_TOS (never IPV6_*).
        let mapped_both = collect_cmsgs(&UdpSendMeta {
            peer: mapped_peer,
            local_ip: Some(mapped_ip),
            ecn: Some(EcnCodepoint::Ect0),
            gso_stride: None,
        });
        assert_eq!(
            mapped_both,
            vec![
                (libc::IPPROTO_IP, libc::IP_PKTINFO),
                (libc::IPPROTO_IP, libc::IP_TOS),
            ]
        );

        // IPv4-mapped IPv6 peer with local_ip = None -> IP_TOS (never IPV6_TCLASS).
        let mapped_peer_only = collect_cmsgs(&UdpSendMeta {
            peer: mapped_peer,
            local_ip: None,
            ecn: Some(EcnCodepoint::Ce),
            gso_stride: None,
        });
        assert_eq!(mapped_peer_only, vec![(libc::IPPROTO_IP, libc::IP_TOS)]);

        // Native IPv6 peer + local_ip -> IPV6_PKTINFO + IPV6_TCLASS.
        let v6_peer = SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 5555);
        let native_v6 = collect_cmsgs(&UdpSendMeta {
            peer: v6_peer,
            local_ip: Some(IpAddr::V6(Ipv6Addr::LOCALHOST)),
            ecn: Some(EcnCodepoint::Ect1),
            gso_stride: None,
        });
        assert_eq!(
            native_v6,
            vec![
                (libc::IPPROTO_IPV6, libc::IPV6_PKTINFO),
                (libc::IPPROTO_IPV6, libc::IPV6_TCLASS),
            ]
        );
    }
}
