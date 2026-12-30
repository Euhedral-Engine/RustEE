//! Non-blocking notifications to the native decoder owner.

use std::ffi::{c_int, c_short, c_void};
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

const EFD_CLOEXEC: c_int = 0o2000000;
const EFD_NONBLOCK: c_int = 0o4000;
const POLLIN: c_short = 1;
#[cfg(target_os = "android")]
type PollCount = u32;
#[cfg(target_os = "linux")]
type PollCount = usize;

#[repr(C)]
struct PollFd {
    fd: c_int,
    events: c_short,
    revents: c_short,
}

unsafe extern "C" {
    fn eventfd(initial: u32, flags: c_int) -> c_int;
    fn read(fd: c_int, data: *mut c_void, bytes: usize) -> isize;
    fn write(fd: c_int, data: *const c_void, bytes: usize) -> isize;
    fn poll(fds: *mut PollFd, count: PollCount, timeout_ms: c_int) -> c_int;
}

#[derive(Debug)]
pub(super) struct Signal(OwnedFd);

impl Signal {
    pub(super) fn new() -> io::Result<Self> {
        let fd = unsafe { eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: eventfd returns a new owned descriptor.
        Ok(Self(unsafe { OwnedFd::from_raw_fd(fd) }))
    }

    pub(super) fn notify(&self) {
        let one = 1_u64;
        // SAFETY: eventfd reads exactly one u64 and never waits for capacity in non-blocking mode.
        unsafe {
            write(
                self.0.as_raw_fd(),
                (&raw const one).cast(),
                size_of::<u64>(),
            )
        };
    }

    pub(super) fn wait(&self) -> io::Result<()> {
        let mut polled = PollFd {
            fd: self.0.as_raw_fd(),
            events: POLLIN,
            revents: 0,
        };
        // SAFETY: polled is one live pollfd and the descriptor is owned by self.
        if unsafe { poll(&mut polled, 1, -1) } < 0 {
            let error = io::Error::last_os_error();
            return if error.kind() == io::ErrorKind::Interrupted {
                Ok(())
            } else {
                Err(error)
            };
        }
        let mut count = 0_u64;
        // SAFETY: eventfd writes at most one u64 into count.
        let result = unsafe {
            read(
                self.0.as_raw_fd(),
                (&raw mut count).cast(),
                size_of::<u64>(),
            )
        };
        if result < 0 {
            let error = io::Error::last_os_error();
            if error.kind() != io::ErrorKind::Interrupted {
                return Err(error);
            }
        }
        Ok(())
    }
}
