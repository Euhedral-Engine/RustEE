//! Linux hardware/kernel TLS (`SOL_TLS`), move-only [`KtlsSock`] typestate, and TLS
//! control-record framing.

use std::fmt;
use std::io;
use std::net::SocketAddr;
use std::ptr::write_volatile;
use std::sync::atomic::{Ordering, compiler_fence};

use crate::{IoBuf, OwnedSock, RawSock};

/// Aligned ancillary control-message buffer size for TLS `sendmsg`/`recvmsg` (64 bytes =
/// `[u64; 8]`, ample headroom for one `SOL_TLS` `TLS_GET_RECORD_TYPE` / `TLS_SET_RECORD_TYPE`
/// control message carrying a single `u8`).
#[cfg(any(target_os = "linux", target_os = "android"))]
pub(crate) const TLS_CMSG_WORDS: usize = 8;
#[cfg(any(target_os = "linux", target_os = "android"))]
pub(crate) const TLS_CMSG_BYTES: usize = TLS_CMSG_WORDS * size_of::<u64>();

/// Zeroizes every byte in `bytes` using volatile writes followed by a compiler fence so the
/// optimizer cannot elide scrubbing secret key material.
pub(crate) fn zeroize_bytes(bytes: &mut [u8]) {
    for byte in bytes {
        // SAFETY: `byte` is a valid aligned mutable reference to a single `u8`.
        unsafe { write_volatile(byte, 0) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a plain-old-data value in place using volatile byte writes and a compiler fence.
#[cfg(any(target_os = "linux", target_os = "android"))]
pub(crate) fn zeroize_value<T>(val: &mut T) {
    let ptr = std::ptr::from_mut(val).cast::<u8>();
    let len = size_of::<T>();
    for i in 0..len {
        // SAFETY: `ptr.add(i)` is within the `len`-byte allocation of `*val`.
        unsafe { write_volatile(ptr.add(i), 0) };
    }
    compiler_fence(Ordering::SeqCst);
}

enum KtlsCipherInner {
    // `/usr/include/linux/tls.h`: `TLS_CIPHER_AES_GCM_{128,256}_IV_SIZE = 8`, `SALT_SIZE = 4`
    // for BOTH TLS 1.2 and TLS 1.3 (the 12-byte TLS 1.3 implicit IV splits into 4B salt + 8B iv).
    Tls12Aes128Gcm {
        key: [u8; 16],
        salt: [u8; 4],
        iv: [u8; 8],
        seq: u64,
    },
    Tls12Aes256Gcm {
        key: [u8; 32],
        salt: [u8; 4],
        iv: [u8; 8],
        seq: u64,
    },
    Tls12ChaCha20Poly1305 {
        key: [u8; 32],
        iv: [u8; 12],
        seq: u64,
    },
    Tls13Aes128Gcm {
        key: [u8; 16],
        salt: [u8; 4],
        iv: [u8; 8],
        seq: u64,
    },
    Tls13Aes256Gcm {
        key: [u8; 32],
        salt: [u8; 4],
        iv: [u8; 8],
        seq: u64,
    },
    Tls13ChaCha20Poly1305 {
        key: [u8; 32],
        iv: [u8; 12],
        seq: u64,
    },
}

/// Opaque, move-only kernel TLS key material.
///
/// Intentionally not `Clone` or `Copy`; fields are private, `Debug` prints
/// `KtlsCipherInfo([REDACTED])`, and `Drop` scrubs all key, salt, IV, and sequence bytes via
/// volatile writes.
pub struct KtlsCipherInfo {
    inner: KtlsCipherInner,
}

impl KtlsCipherInfo {
    /// Constructs TLS 1.2 AES-128-GCM key material (`iv: 8B`, `salt: 4B`).
    pub fn tls12_aes128_gcm(key: [u8; 16], salt: [u8; 4], iv: [u8; 8], seq: u64) -> Self {
        Self {
            inner: KtlsCipherInner::Tls12Aes128Gcm { key, salt, iv, seq },
        }
    }

    /// Constructs TLS 1.2 AES-256-GCM key material (`iv: 8B`, `salt: 4B`).
    pub fn tls12_aes256_gcm(key: [u8; 32], salt: [u8; 4], iv: [u8; 8], seq: u64) -> Self {
        Self {
            inner: KtlsCipherInner::Tls12Aes256Gcm { key, salt, iv, seq },
        }
    }

    /// Constructs TLS 1.2 ChaCha20-Poly1305 key material (`iv: 12B`).
    pub fn tls12_chacha20_poly1305(key: [u8; 32], iv: [u8; 12], seq: u64) -> Self {
        Self {
            inner: KtlsCipherInner::Tls12ChaCha20Poly1305 { key, iv, seq },
        }
    }

    /// Constructs TLS 1.3 AES-128-GCM key material (`salt: 4B` + `iv: 8B` from the 12-byte
    /// implicit IV per `/usr/include/linux/tls.h`).
    pub fn tls13_aes128_gcm(key: [u8; 16], salt: [u8; 4], iv: [u8; 8], seq: u64) -> Self {
        Self {
            inner: KtlsCipherInner::Tls13Aes128Gcm { key, salt, iv, seq },
        }
    }

    /// Constructs TLS 1.3 AES-256-GCM key material (`salt: 4B` + `iv: 8B` from the 12-byte
    /// implicit IV per `/usr/include/linux/tls.h`).
    pub fn tls13_aes256_gcm(key: [u8; 32], salt: [u8; 4], iv: [u8; 8], seq: u64) -> Self {
        Self {
            inner: KtlsCipherInner::Tls13Aes256Gcm { key, salt, iv, seq },
        }
    }

    /// Constructs TLS 1.3 ChaCha20-Poly1305 key material (`iv: 12B`).
    pub fn tls13_chacha20_poly1305(key: [u8; 32], iv: [u8; 12], seq: u64) -> Self {
        Self {
            inner: KtlsCipherInner::Tls13ChaCha20Poly1305 { key, iv, seq },
        }
    }

    fn zeroize_in_place(&mut self) {
        match &mut self.inner {
            KtlsCipherInner::Tls12Aes128Gcm { key, salt, iv, seq }
            | KtlsCipherInner::Tls13Aes128Gcm { key, salt, iv, seq } => {
                zeroize_bytes(key);
                zeroize_bytes(salt);
                zeroize_bytes(iv);
                // SAFETY: `seq` is a valid mutable `u64`.
                unsafe { write_volatile(seq, 0) };
                compiler_fence(Ordering::SeqCst);
            }
            KtlsCipherInner::Tls12Aes256Gcm { key, salt, iv, seq }
            | KtlsCipherInner::Tls13Aes256Gcm { key, salt, iv, seq } => {
                zeroize_bytes(key);
                zeroize_bytes(salt);
                zeroize_bytes(iv);
                // SAFETY: `seq` is a valid mutable `u64`.
                unsafe { write_volatile(seq, 0) };
                compiler_fence(Ordering::SeqCst);
            }
            KtlsCipherInner::Tls12ChaCha20Poly1305 { key, iv, seq }
            | KtlsCipherInner::Tls13ChaCha20Poly1305 { key, iv, seq } => {
                zeroize_bytes(key);
                zeroize_bytes(iv);
                // SAFETY: `seq` is a valid mutable `u64`.
                unsafe { write_volatile(seq, 0) };
                compiler_fence(Ordering::SeqCst);
            }
        }
    }
}

impl fmt::Debug for KtlsCipherInfo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("KtlsCipherInfo([REDACTED])")
    }
}

impl Drop for KtlsCipherInfo {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

/// Owned socket typestate proving bidirectional `SOL_TLS` (`TLS_TX` + `TLS_RX`) is installed.
///
/// `KtlsSock` deliberately does not expose a [`RawSock`] to plain
/// [`AsyncIo::recv_with`](crate::AsyncIo::recv_with) or
/// [`AsyncIo::recv_frame_with`](crate::AsyncIo::recv_frame_with), structurally enforcing
/// [`AsyncIo::recv_tls_with`](crate::AsyncIo::recv_tls_with) /
/// [`AsyncIo::recv_tls_frame_with`](crate::AsyncIo::recv_tls_frame_with) so post-handshake TLS
/// control records are always demuxed.
///
/// ```compile_fail
/// use euhedral_io::{AsyncIo, IoBuf, KtlsSock, OpOptions};
/// fn cannot_call_plain_recv(io: &AsyncIo, sock: &KtlsSock, buf: IoBuf) {
///     let _ = io.recv_with(sock, buf, OpOptions::default(), Box::new(|_| unreachable!()));
/// }
/// ```
///
/// External callers also cannot extract a raw socket handle through [`AsTxSock`]:
///
/// ```compile_fail
/// use euhedral_io::{AsTxSock, KtlsSock};
/// fn cannot_extract_raw_tx_sock(sock: &KtlsSock) -> usize {
///     (&sock).as_raw_tx_sock()
/// }
/// ```
#[derive(Debug)]
pub struct KtlsSock(OwnedSock);

impl KtlsSock {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    pub(crate) fn new(sock: OwnedSock) -> Self {
        Self(sock)
    }

    pub(crate) fn raw_tx(&self) -> usize {
        #[cfg(unix)]
        {
            use std::os::fd::AsRawFd;
            self.0.as_raw_fd() as usize
        }
        #[cfg(windows)]
        {
            use std::os::windows::io::AsRawSocket;
            self.0.as_raw_socket() as usize
        }
    }

    /// Returns the local socket address of this kTLS socket.
    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            use std::os::fd::AsRawFd;
            unix::sock_name(self.0.as_raw_fd(), false)
        }
        #[cfg(windows)]
        {
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "kernel TLS is not supported on Windows",
            ))
        }
    }

    /// Returns the remote peer address of this kTLS socket.
    pub fn peer_addr(&self) -> io::Result<SocketAddr> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            use std::os::fd::AsRawFd;
            unix::sock_name(self.0.as_raw_fd(), true)
        }
        #[cfg(windows)]
        {
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "kernel TLS is not supported on Windows",
            ))
        }
    }
}

mod sealed {
    pub trait Sealed {
        fn as_raw_tx_sock(&self) -> usize;
    }
}

/// Sockets that accept application-layer vectored TX (`RawSock` and `&KtlsSock`).
///
/// This trait is sealed and exposes no public methods so callers cannot extract a raw descriptor
/// from [`KtlsSock`] and bypass [`AsyncIo::recv_tls_with`](crate::AsyncIo::recv_tls_with).
pub trait AsTxSock: sealed::Sealed {}

impl sealed::Sealed for RawSock {
    fn as_raw_tx_sock(&self) -> usize {
        *self as usize
    }
}

impl AsTxSock for RawSock {}

impl sealed::Sealed for &KtlsSock {
    fn as_raw_tx_sock(&self) -> usize {
        self.raw_tx()
    }
}

impl AsTxSock for &KtlsSock {}

pub(crate) fn raw_tx_sock(sock: &impl AsTxSock) -> usize {
    sock.as_raw_tx_sock()
}

/// Result of probing kernel TLS (`SOL_TLS`) cipher support on this machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KtlsProbe {
    /// Kernel TLS is available for the indicated cipher families.
    Supported {
        tls12_gcm: bool,
        tls13_gcm: bool,
        chacha20: bool,
    },
    /// Kernel TLS is unavailable on this OS or kernel configuration.
    Unsupported,
}

/// TLS record content type carried by `SOL_TLS` `TLS_GET_RECORD_TYPE` / `TLS_SET_RECORD_TYPE`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TlsRecordType(pub u8);

impl TlsRecordType {
    pub const CHANGE_CIPHER_SPEC: Self = Self(20);
    pub const ALERT: Self = Self(21);
    pub const HANDSHAKE: Self = Self(22);
    pub const APPLICATION_DATA: Self = Self(23);
}

/// A finished kTLS receive: its buffer back, and `(bytes_read, TlsRecordType)` or the error.
#[derive(Debug)]
pub struct TlsRecvDone {
    pub buf: IoBuf,
    pub result: io::Result<(usize, TlsRecordType)>,
}

#[cfg(any(target_os = "linux", target_os = "android"))]
pub(crate) mod unix {
    use std::io;
    use std::mem::zeroed;
    use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
    use std::ptr::{copy_nonoverlapping, null_mut};
    use std::sync::OnceLock;

    use super::{
        KtlsCipherInfo, KtlsCipherInner, KtlsProbe, KtlsSock, TLS_CMSG_BYTES, TLS_CMSG_WORDS,
        TlsRecordType, zeroize_value,
    };
    use crate::udp::unix::{addr_from_sockaddr, sockaddr_from_addr};

    // Constants from `/usr/include/linux/tls.h`.
    const TLS_TX: libc::c_int = 1;
    const TLS_RX: libc::c_int = 2;
    pub(crate) const TLS_SET_RECORD_TYPE: libc::c_int = 1;
    pub(crate) const TLS_GET_RECORD_TYPE: libc::c_int = 2;

    const TLS_1_2_VERSION: u16 = 0x0303;
    const TLS_1_3_VERSION: u16 = 0x0304;

    const TLS_CIPHER_AES_GCM_128: u16 = 51;
    const TLS_CIPHER_AES_GCM_256: u16 = 52;
    const TLS_CIPHER_CHACHA20_POLY1305: u16 = 54;

    #[repr(C)]
    struct TlsCryptoInfo {
        version: u16,
        cipher_type: u16,
    }

    #[repr(C)]
    struct Tls12CryptoInfoAesGcm128 {
        info: TlsCryptoInfo,
        iv: [u8; 8],
        key: [u8; 16],
        salt: [u8; 4],
        rec_seq: [u8; 8],
    }

    #[repr(C)]
    struct Tls12CryptoInfoAesGcm256 {
        info: TlsCryptoInfo,
        iv: [u8; 8],
        key: [u8; 32],
        salt: [u8; 4],
        rec_seq: [u8; 8],
    }

    #[repr(C)]
    struct Tls12CryptoInfoChaCha20Poly1305 {
        info: TlsCryptoInfo,
        iv: [u8; 12],
        key: [u8; 32],
        rec_seq: [u8; 8],
    }

    const _: () = assert!(size_of::<Tls12CryptoInfoAesGcm128>() == 40);
    const _: () = assert!(size_of::<Tls12CryptoInfoAesGcm256>() == 56);
    const _: () = assert!(size_of::<Tls12CryptoInfoChaCha20Poly1305>() == 56);

    static PROBE_CACHE: OnceLock<KtlsProbe> = OnceLock::new();

    pub(crate) fn sock_name(fd: RawFd, peer: bool) -> io::Result<SocketAddr> {
        // SAFETY: `sockaddr_storage` is plain old data; all zeros is valid.
        let mut storage: libc::sockaddr_storage = unsafe { zeroed() };
        let mut len = size_of::<libc::sockaddr_storage>() as libc::socklen_t;
        // SAFETY: `storage` is writable for `len` bytes.
        let rc = unsafe {
            if peer {
                libc::getpeername(fd, std::ptr::from_mut(&mut storage).cast(), &raw mut len)
            } else {
                libc::getsockname(fd, std::ptr::from_mut(&mut storage).cast(), &raw mut len)
            }
        };
        if rc < 0 {
            return Err(io::Error::last_os_error());
        }
        addr_from_sockaddr(&storage, len)
    }

    /// Attaches the Linux `"tls"` TCP Upper Layer Protocol (`IPPROTO_TCP` / `TCP_ULP`) to `fd`.
    pub(crate) fn attach_ulp(fd: RawFd) -> io::Result<()> {
        const ULP_NAME: &[u8; 4] = b"tls\0";
        // SAFETY: `ULP_NAME` is a valid 4-byte NUL-terminated `"tls"` string.
        let rc = unsafe {
            libc::setsockopt(
                fd,
                libc::IPPROTO_TCP,
                libc::TCP_ULP,
                ULP_NAME.as_ptr().cast(),
                ULP_NAME.len() as libc::socklen_t,
            )
        };
        if rc < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(())
        }
    }

    fn set_tls_direction(
        fd: RawFd,
        optname: libc::c_int,
        cipher: &KtlsCipherInfo,
    ) -> io::Result<()> {
        match &cipher.inner {
            KtlsCipherInner::Tls12Aes128Gcm { key, salt, iv, seq }
            | KtlsCipherInner::Tls13Aes128Gcm { key, salt, iv, seq } => {
                let version = if matches!(cipher.inner, KtlsCipherInner::Tls12Aes128Gcm { .. }) {
                    TLS_1_2_VERSION
                } else {
                    TLS_1_3_VERSION
                };
                let mut info = Tls12CryptoInfoAesGcm128 {
                    info: TlsCryptoInfo {
                        version,
                        cipher_type: TLS_CIPHER_AES_GCM_128,
                    },
                    iv: *iv,
                    key: *key,
                    salt: *salt,
                    rec_seq: seq.to_be_bytes(),
                };
                // SAFETY: `info` matches `struct tls12_crypto_info_aes_gcm_128` in
                // `/usr/include/linux/tls.h` and is valid for its full byte length.
                let rc = unsafe {
                    libc::setsockopt(
                        fd,
                        libc::SOL_TLS,
                        optname,
                        std::ptr::from_ref(&info).cast(),
                        size_of::<Tls12CryptoInfoAesGcm128>() as libc::socklen_t,
                    )
                };
                let result = if rc < 0 {
                    Err(io::Error::last_os_error())
                } else {
                    Ok(())
                };
                zeroize_value(&mut info);
                result
            }
            KtlsCipherInner::Tls12Aes256Gcm { key, salt, iv, seq }
            | KtlsCipherInner::Tls13Aes256Gcm { key, salt, iv, seq } => {
                let version = if matches!(cipher.inner, KtlsCipherInner::Tls12Aes256Gcm { .. }) {
                    TLS_1_2_VERSION
                } else {
                    TLS_1_3_VERSION
                };
                let mut info = Tls12CryptoInfoAesGcm256 {
                    info: TlsCryptoInfo {
                        version,
                        cipher_type: TLS_CIPHER_AES_GCM_256,
                    },
                    iv: *iv,
                    key: *key,
                    salt: *salt,
                    rec_seq: seq.to_be_bytes(),
                };
                // SAFETY: `info` matches `struct tls12_crypto_info_aes_gcm_256` in
                // `/usr/include/linux/tls.h`.
                let rc = unsafe {
                    libc::setsockopt(
                        fd,
                        libc::SOL_TLS,
                        optname,
                        std::ptr::from_ref(&info).cast(),
                        size_of::<Tls12CryptoInfoAesGcm256>() as libc::socklen_t,
                    )
                };
                let result = if rc < 0 {
                    Err(io::Error::last_os_error())
                } else {
                    Ok(())
                };
                zeroize_value(&mut info);
                result
            }
            KtlsCipherInner::Tls12ChaCha20Poly1305 { key, iv, seq }
            | KtlsCipherInner::Tls13ChaCha20Poly1305 { key, iv, seq } => {
                let version =
                    if matches!(cipher.inner, KtlsCipherInner::Tls12ChaCha20Poly1305 { .. }) {
                        TLS_1_2_VERSION
                    } else {
                        TLS_1_3_VERSION
                    };
                let mut info = Tls12CryptoInfoChaCha20Poly1305 {
                    info: TlsCryptoInfo {
                        version,
                        cipher_type: TLS_CIPHER_CHACHA20_POLY1305,
                    },
                    iv: *iv,
                    key: *key,
                    rec_seq: seq.to_be_bytes(),
                };
                // SAFETY: `info` matches `struct tls12_crypto_info_chacha20_poly1305` in
                // `/usr/include/linux/tls.h`.
                let rc = unsafe {
                    libc::setsockopt(
                        fd,
                        libc::SOL_TLS,
                        optname,
                        std::ptr::from_ref(&info).cast(),
                        size_of::<Tls12CryptoInfoChaCha20Poly1305>() as libc::socklen_t,
                    )
                };
                let result = if rc < 0 {
                    Err(io::Error::last_os_error())
                } else {
                    Ok(())
                };
                zeroize_value(&mut info);
                result
            }
        }
    }

    /// Installs bidirectional `SOL_TLS` (`TLS_TX` and `TLS_RX`) on `sock` and wraps it in
    /// [`KtlsSock`]. If `TLS_TX` succeeds and `TLS_RX` fails, `TLS_TX` remains installed on the
    /// returned `OwnedFd`, so callers should close it on error rather than reusing it as plain TCP.
    pub(crate) fn configure(
        sock: OwnedFd,
        tx: KtlsCipherInfo,
        rx: KtlsCipherInfo,
    ) -> Result<KtlsSock, (io::Error, OwnedFd)> {
        let fd = sock.as_raw_fd();
        if let Err(err) = set_tls_direction(fd, TLS_TX, &tx) {
            return Err((err, sock));
        }
        if let Err(err) = set_tls_direction(fd, TLS_RX, &rx) {
            return Err((err, sock));
        }
        Ok(KtlsSock::new(sock))
    }

    /// Creates an ephemeral connected `127.0.0.1:0` TCP socket pair for kTLS probing (`TCP_ULP =
    /// "tls"` requires a connected TCP socket, never `AF_UNIX`).
    fn loopback_tcp_pair(listener: RawFd, addr: SocketAddr) -> io::Result<(OwnedFd, OwnedFd)> {
        // SAFETY: plain `socket(2)` call reading no user memory.
        let client_raw =
            unsafe { libc::socket(libc::AF_INET, libc::SOCK_STREAM | libc::SOCK_CLOEXEC, 0) };
        if client_raw < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: newly created descriptor owned exclusively here.
        let client = unsafe { OwnedFd::from_raw_fd(client_raw) };

        let (storage, addr_len) = sockaddr_from_addr(addr);
        // SAFETY: `storage` holds a valid `sockaddr_in` of `addr_len` bytes.
        let rc = unsafe {
            libc::connect(
                client.as_raw_fd(),
                std::ptr::from_ref(&storage).cast(),
                addr_len,
            )
        };
        if rc < 0 {
            return Err(io::Error::last_os_error());
        }

        // SAFETY: `listener` is a listening TCP socket; null peer out-buffers are valid.
        let server_raw =
            unsafe { libc::accept4(listener, null_mut(), null_mut(), libc::SOCK_CLOEXEC) };
        if server_raw < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: newly accepted descriptor owned exclusively here.
        let server = unsafe { OwnedFd::from_raw_fd(server_raw) };
        Ok((client, server))
    }

    fn probe_cipher(listener: RawFd, addr: SocketAddr, cipher: KtlsCipherInfo) -> (bool, bool) {
        let Ok((client, _server)) = loopback_tcp_pair(listener, addr) else {
            return (false, false);
        };
        let fd = client.as_raw_fd();
        if attach_ulp(fd).is_err() {
            return (false, false);
        }
        let ok = set_tls_direction(fd, TLS_TX, &cipher).is_ok()
            && set_tls_direction(fd, TLS_RX, &cipher).is_ok();
        (true, ok)
    }

    fn run_probe() -> KtlsProbe {
        // SAFETY: plain `socket(2)` call reading no user memory.
        let lraw =
            unsafe { libc::socket(libc::AF_INET, libc::SOCK_STREAM | libc::SOCK_CLOEXEC, 0) };
        if lraw < 0 {
            return KtlsProbe::Unsupported;
        }
        // SAFETY: newly created descriptor owned exclusively here.
        let listener = unsafe { OwnedFd::from_raw_fd(lraw) };
        let lfd = listener.as_raw_fd();

        let (bind_storage, bind_len) =
            sockaddr_from_addr(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 0)));
        // SAFETY: `bind_storage` holds a valid `sockaddr_in` of `bind_len` bytes.
        if unsafe { libc::bind(lfd, std::ptr::from_ref(&bind_storage).cast(), bind_len) } < 0 {
            return KtlsProbe::Unsupported;
        }
        // SAFETY: `lfd` is a bound TCP socket.
        if unsafe { libc::listen(lfd, 8) } < 0 {
            return KtlsProbe::Unsupported;
        }
        let Ok(addr) = sock_name(lfd, false) else {
            return KtlsProbe::Unsupported;
        };

        // Fresh TCP socket per cipher family because Linux `net/tls` allows `TLS_TX` once per socket.
        let (ulp_ok, tls12_gcm) = probe_cipher(
            lfd,
            addr,
            KtlsCipherInfo::tls12_aes128_gcm([0u8; 16], [0u8; 4], [0u8; 8], 0),
        );
        if !ulp_ok {
            return KtlsProbe::Unsupported;
        }
        let (_, tls13_gcm) = probe_cipher(
            lfd,
            addr,
            KtlsCipherInfo::tls13_aes128_gcm([0u8; 16], [0u8; 4], [0u8; 8], 0),
        );
        let (_, chacha20) = probe_cipher(
            lfd,
            addr,
            KtlsCipherInfo::tls13_chacha20_poly1305([0u8; 32], [0u8; 12], 0),
        );

        if tls12_gcm || tls13_gcm || chacha20 {
            KtlsProbe::Supported {
                tls12_gcm,
                tls13_gcm,
                chacha20,
            }
        } else {
            KtlsProbe::Unsupported
        }
    }

    /// Probes kernel TLS cipher family support once and caches the result for the process.
    pub(crate) fn probe() -> KtlsProbe {
        *PROBE_CACHE.get_or_init(run_probe)
    }

    /// Encodes a `SOL_TLS` / `TLS_SET_RECORD_TYPE` control message into `cmsg_buf` and attaches it
    /// to `hdr`.
    pub(crate) fn encode_tls_set_record_type(
        hdr: &mut libc::msghdr,
        cmsg_buf: &mut [u64; TLS_CMSG_WORDS],
        record_type: TlsRecordType,
    ) {
        cmsg_buf.fill(0);
        // SAFETY: `CMSG_SPACE` and `CMSG_LEN` are pure arithmetic macros on `c_uint`.
        let space = unsafe { libc::CMSG_SPACE(size_of::<u8>() as libc::c_uint) } as usize;
        // SAFETY: as above.
        let cmsg_len = unsafe { libc::CMSG_LEN(size_of::<u8>() as libc::c_uint) };
        debug_assert!(space <= TLS_CMSG_BYTES);
        let base = cmsg_buf.as_mut_ptr().cast::<u8>();
        // SAFETY: `cmsg_buf` is 8-byte aligned and has `TLS_CMSG_BYTES >= space` bytes.
        unsafe {
            let ptr = base.cast::<libc::cmsghdr>();
            let mut chdr: libc::cmsghdr = zeroed();
            chdr.cmsg_level = libc::SOL_TLS;
            chdr.cmsg_type = TLS_SET_RECORD_TYPE;
            chdr.cmsg_len = cmsg_len as _;
            ptr.write(chdr);
            let data = libc::CMSG_DATA(ptr);
            *data = record_type.0;
        }
        hdr.msg_control = base.cast();
        hdr.msg_controllen = space as _;
    }

    /// Decodes a completed kTLS `recvmsg` header, failing closed on `MSG_CTRUNC` or missing
    /// `SOL_TLS` / `TLS_GET_RECORD_TYPE` control message on a non-EOF read.
    pub(crate) fn decode_tls_recv_msg(
        hdr: &libc::msghdr,
        bytes_received: usize,
    ) -> io::Result<(usize, TlsRecordType)> {
        if (hdr.msg_flags & libc::MSG_CTRUNC) != 0 {
            return Err(io::Error::other(
                "TLS control message buffer truncated (MSG_CTRUNC)",
            ));
        }
        if bytes_received == 0 {
            return Ok((0, TlsRecordType::APPLICATION_DATA));
        }
        // SAFETY: `hdr` holds a completed `recvmsg` header with a live aligned `msg_control`.
        let mut cmsg = unsafe { libc::CMSG_FIRSTHDR(hdr) };
        while !cmsg.is_null() {
            // SAFETY: `cmsg` points within `hdr.msg_control`.
            let chdr = unsafe { *cmsg };
            // SAFETY: `CMSG_LEN(0)` is pure header-length arithmetic.
            let hdr_len = unsafe { libc::CMSG_LEN(0) } as usize;
            let data_len = (chdr.cmsg_len as usize).saturating_sub(hdr_len);
            if chdr.cmsg_level == libc::SOL_TLS
                && chdr.cmsg_type == TLS_GET_RECORD_TYPE
                && data_len >= 1
            {
                // SAFETY: `data_len >= 1` within `cmsg`.
                let data = unsafe { libc::CMSG_DATA(cmsg) };
                let mut record_type = 0u8;
                // SAFETY: `data` points to at least 1 readable byte.
                unsafe { copy_nonoverlapping(data, &raw mut record_type, 1) };
                return Ok((bytes_received, TlsRecordType(record_type)));
            }
            // SAFETY: advancing to next cmsg in `hdr`.
            cmsg = unsafe { libc::CMSG_NXTHDR(hdr, cmsg) };
        }
        Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "missing SOL_TLS TLS_GET_RECORD_TYPE control message on non-EOF kTLS receive",
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{KtlsCipherInfo, TlsRecordType, zeroize_bytes};

    #[test]
    fn ktls_cipher_info_debug_is_redacted_and_never_leaks_secret_bytes() {
        let key16 = [
            0xDE, 0xAD, 0xBE, 0xEF, 0x11, 0x22, 0x33, 0x44, 1, 2, 3, 4, 5, 6, 7, 8,
        ];
        let key32 = [0xCA; 32];
        let salt = [0xFE, 0xED, 0xFA, 0xCE];
        let iv8 = [0x55; 8];
        let iv12 = [0x66; 12];
        let seq = 0x0123_4567_89AB_CDEFu64;

        let cases = [
            KtlsCipherInfo::tls12_aes128_gcm(key16, salt, iv8, seq),
            KtlsCipherInfo::tls12_aes256_gcm(key32, salt, iv8, seq),
            KtlsCipherInfo::tls12_chacha20_poly1305(key32, iv12, seq),
            KtlsCipherInfo::tls13_aes128_gcm(key16, salt, iv8, seq),
            KtlsCipherInfo::tls13_aes256_gcm(key32, salt, iv8, seq),
            KtlsCipherInfo::tls13_chacha20_poly1305(key32, iv12, seq),
        ];
        for info in cases {
            let formatted = format!("{info:?}");
            assert_eq!(formatted, "KtlsCipherInfo([REDACTED])");
            assert!(!formatted.contains("222"));
            assert!(!formatted.contains("202"));
            assert!(!formatted.contains("85"));
            assert!(!formatted.contains("0123"));
        }
    }

    #[test]
    fn zeroize_bytes_scrubs_every_byte_and_drop_zeroizes_cipher_info() {
        let mut secret = [0xA5u8; 32];
        zeroize_bytes(&mut secret);
        assert_eq!(secret, [0u8; 32]);

        let mut cipher = KtlsCipherInfo::tls13_aes256_gcm([0xFF; 32], [0xAA; 4], [0x55; 8], 99);
        cipher.zeroize_in_place();
        match &cipher.inner {
            super::KtlsCipherInner::Tls13Aes256Gcm { key, salt, iv, seq } => {
                assert_eq!(*key, [0u8; 32]);
                assert_eq!(*salt, [0u8; 4]);
                assert_eq!(*iv, [0u8; 8]);
                assert_eq!(*seq, 0);
            }
            _ => unreachable!(),
        }
    }

    #[test]
    fn tls_record_type_constants_match_rfc() {
        assert_eq!(TlsRecordType::CHANGE_CIPHER_SPEC.0, 20);
        assert_eq!(TlsRecordType::ALERT.0, 21);
        assert_eq!(TlsRecordType::HANDSHAKE.0, 22);
        assert_eq!(TlsRecordType::APPLICATION_DATA.0, 23);
    }

    #[cfg(all(any(target_os = "linux", target_os = "android"), not(miri)))]
    #[test]
    fn tls_cmsg_encode_and_decode_handle_record_types_eof_ctrunc_and_missing_cmsg() {
        use std::mem::zeroed;

        use super::TLS_CMSG_WORDS;
        use super::unix::{TLS_GET_RECORD_TYPE, decode_tls_recv_msg, encode_tls_set_record_type};

        // Encode TLS_SET_RECORD_TYPE and verify header fields.
        let mut cmsg_buf = [0u64; TLS_CMSG_WORDS];
        // SAFETY: `libc::msghdr` is a C POD struct.
        let mut send_hdr: libc::msghdr = unsafe { zeroed() };
        encode_tls_set_record_type(&mut send_hdr, &mut cmsg_buf, TlsRecordType::ALERT);
        assert!(!send_hdr.msg_control.is_null());
        assert!(send_hdr.msg_controllen > 0);
        // SAFETY: `send_hdr` points to `cmsg_buf`.
        let first = unsafe { libc::CMSG_FIRSTHDR(&send_hdr) };
        assert!(!first.is_null());
        // SAFETY: `first` is valid.
        let chdr = unsafe { *first };
        assert_eq!(chdr.cmsg_level, libc::SOL_TLS);
        assert_eq!(chdr.cmsg_type, super::unix::TLS_SET_RECORD_TYPE);
        // SAFETY: `CMSG_DATA` holds 1 byte.
        assert_eq!(unsafe { *libc::CMSG_DATA(first) }, TlsRecordType::ALERT.0);

        // Rewrite type to TLS_GET_RECORD_TYPE and decode each record type.
        for ty in [
            TlsRecordType::APPLICATION_DATA,
            TlsRecordType::HANDSHAKE,
            TlsRecordType::ALERT,
            TlsRecordType::CHANGE_CIPHER_SPEC,
        ] {
            let mut buf = [0u64; TLS_CMSG_WORDS];
            // SAFETY: `libc::msghdr` is a C POD struct.
            let mut recv_hdr: libc::msghdr = unsafe { zeroed() };
            encode_tls_set_record_type(&mut recv_hdr, &mut buf, ty);
            // SAFETY: `first` is within `buf`.
            unsafe {
                let ptr = libc::CMSG_FIRSTHDR(&recv_hdr);
                (*ptr).cmsg_type = TLS_GET_RECORD_TYPE;
            }
            let (n, got) = decode_tls_recv_msg(&recv_hdr, 17).unwrap();
            assert_eq!(n, 17);
            assert_eq!(got, ty);
        }

        // Clean EOF (0 bytes) returns Ok((0, APPLICATION_DATA)) even with empty control buffer.
        // SAFETY: `libc::msghdr` is a C POD struct.
        let eof_hdr: libc::msghdr = unsafe { zeroed() };
        assert_eq!(
            decode_tls_recv_msg(&eof_hdr, 0).unwrap(),
            (0, TlsRecordType::APPLICATION_DATA)
        );

        // Missing cmsg on non-EOF read fails closed.
        let missing = decode_tls_recv_msg(&eof_hdr, 5).unwrap_err();
        assert_eq!(missing.kind(), std::io::ErrorKind::InvalidData);

        // MSG_CTRUNC fails closed even on 0 bytes or when cmsg is present.
        // SAFETY: `libc::msghdr` is a C POD struct.
        let mut trunc_hdr: libc::msghdr = unsafe { zeroed() };
        trunc_hdr.msg_flags = libc::MSG_CTRUNC;
        let trunc_err = decode_tls_recv_msg(&trunc_hdr, 10).unwrap_err();
        assert!(trunc_err.to_string().contains("MSG_CTRUNC"));
    }
}
