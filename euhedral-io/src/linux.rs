//! Linux and Android: which engine an [`AsyncIo`] runs on, io_uring or the positional fallback.

use std::collections::VecDeque;
use std::ffi::{CString, OsString};
use std::io;
use std::os::fd::RawFd;
use std::os::unix::ffi::OsStringExt;

#[cfg(test)]
use super::IoBackend;
use super::positional::EpollTransport;
use super::transport::StepOutcome;
use super::uring::UringTransport;
use super::{AsyncIoOptions, DirEntry, DirEntryKind};

/// Scratch buffer size (32 KiB) for each `getdents64(2)` chunk.
pub(super) const GETDENTS_BUF_LEN: usize = 32 * 1024;

/// Fixed header layout of Linux's `struct linux_dirent64`:
/// `d_ino: u64` (0..8), `d_off: i64` (8..16), `d_reclen: u16` (16..18), `d_type: u8` (18), `d_name[]` (19..).
const DIRENT64_RECLEN_OFFSET: usize = 16;
const DIRENT64_TYPE_OFFSET: usize = 18;
const DIRENT64_NAME_OFFSET: usize = 19;
const DIRENT64_HEADER_LEN: usize = DIRENT64_NAME_OFFSET;

const _: () = assert!(std::mem::offset_of!(libc::dirent64, d_reclen) == DIRENT64_RECLEN_OFFSET);
const _: () = assert!(std::mem::offset_of!(libc::dirent64, d_type) == DIRENT64_TYPE_OFFSET);
const _: () = assert!(std::mem::offset_of!(libc::dirent64, d_name) == DIRENT64_NAME_OFFSET);

/// Maps a `dirent64` `d_type` byte to [`DirEntryKind`], returning `None` for `DT_UNKNOWN`.
pub(super) fn dir_entry_kind_from_d_type(d_type: u8) -> Option<DirEntryKind> {
    match d_type {
        libc::DT_REG => Some(DirEntryKind::File),
        libc::DT_DIR => Some(DirEntryKind::Dir),
        libc::DT_LNK => Some(DirEntryKind::Symlink),
        libc::DT_UNKNOWN => None,
        _ => Some(DirEntryKind::Other),
    }
}

/// Maps `st_mode` / `stx_mode` file-type bits to [`DirEntryKind`].
pub(super) fn dir_entry_kind_from_mode(mode: libc::mode_t) -> DirEntryKind {
    match mode & libc::S_IFMT {
        libc::S_IFREG => DirEntryKind::File,
        libc::S_IFDIR => DirEntryKind::Dir,
        libc::S_IFLNK => DirEntryKind::Symlink,
        _ => DirEntryKind::Other,
    }
}

/// Reads one chunk of `linux_dirent64` records from an open directory descriptor `fd` into `buf`.
///
/// Returns `Ok(0)` at end of directory, `Ok(n)` with `n <= buf.len()` bytes filled, or the OS
/// error (including `EINTR` for caller-driven retry).
pub(super) fn getdents64_chunk(fd: RawFd, buf: &mut [u8]) -> io::Result<usize> {
    // SAFETY: `buf` is a live writable slice of `buf.len()` bytes; `SYS_getdents64` writes at most
    // `buf.len()` bytes into it and returns the byte count or -1 with errno set.
    let n = unsafe { libc::syscall(libc::SYS_getdents64, fd, buf.as_mut_ptr(), buf.len()) };
    if n < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(n as usize)
    }
}

/// Parses `linux_dirent64` records from `data` without unaligned references, skipping `.` and `..`.
///
/// Entries with `DT_UNKNOWN` are pushed into `entries` with placeholder kind [`DirEntryKind::Other`]
/// and recorded in `unknown` as `(index, c_name)` for follow-up `statx`/`fstatat` resolution.
pub(super) fn parse_getdents64(
    data: &[u8],
    entries: &mut Vec<DirEntry>,
    unknown: &mut VecDeque<(usize, CString)>,
) -> io::Result<()> {
    let mut offset = 0usize;
    while offset < data.len() {
        if data.len() - offset < DIRENT64_HEADER_LEN {
            return Err(io::Error::other("truncated getdents64 record"));
        }
        let reclen = u16::from_ne_bytes([
            data[offset + DIRENT64_RECLEN_OFFSET],
            data[offset + DIRENT64_RECLEN_OFFSET + 1],
        ]) as usize;
        if reclen < DIRENT64_HEADER_LEN || reclen > data.len() - offset {
            return Err(io::Error::other("invalid getdents64 record length"));
        }
        let d_type = data[offset + DIRENT64_TYPE_OFFSET];
        let name_region = &data[offset + DIRENT64_NAME_OFFSET..offset + reclen];
        let Some(nul) = name_region.iter().position(|&b| b == 0) else {
            return Err(io::Error::other("unterminated getdents64 entry name"));
        };
        let name_bytes = &name_region[..nul];
        offset += reclen;

        if name_bytes.is_empty() || name_bytes == b"." || name_bytes == b".." {
            continue;
        }
        let name = OsString::from_vec(name_bytes.to_vec());
        match dir_entry_kind_from_d_type(d_type) {
            Some(kind) => entries.push(DirEntry { name, kind }),
            None => {
                let index = entries.len();
                entries.push(DirEntry {
                    name,
                    kind: DirEntryKind::Other,
                });
                let c_name = CString::new(name_bytes)
                    .expect("getdents64 name slice stops at first NUL byte");
                unknown.push_back((index, c_name));
            }
        }
    }
    Ok(())
}

/// Reads one `getdents64` chunk from `fd` and resolves any `DT_UNKNOWN` entries via `fstatat`.
#[allow(unsafe_code)]
pub(super) fn read_dir_chunk_linux(fd: RawFd) -> io::Result<StepOutcome> {
    let mut scratch = vec![0u8; GETDENTS_BUF_LEN];
    let n = loop {
        match getdents64_chunk(fd, &mut scratch) {
            Err(error) if error.raw_os_error() == Some(libc::EINTR) => continue,
            other => break other?,
        }
    };
    if n == 0 {
        return Ok(StepOutcome::DirChunk {
            entries: Vec::new(),
            done: true,
        });
    }
    let mut entries = Vec::new();
    let mut unknown = VecDeque::new();
    parse_getdents64(&scratch[..n], &mut entries, &mut unknown)?;
    for (index, c_name) in unknown {
        // SAFETY: `libc::stat` is a C POD struct; all zeros is valid before `fstatat` fills it.
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        let rc = loop {
            // SAFETY: `c_name` is a NUL-terminated path and `st` is valid writable storage.
            let rc = unsafe {
                libc::fstatat(fd, c_name.as_ptr(), &raw mut st, libc::AT_SYMLINK_NOFOLLOW)
            };
            if rc < 0 && io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
                continue;
            }
            break rc;
        };
        if rc == 0 {
            entries[index].kind = dir_entry_kind_from_mode(st.st_mode);
        } else {
            let err = io::Error::last_os_error();
            if err.raw_os_error() == Some(libc::ENOENT) {
                entries[index].kind = DirEntryKind::Other;
            } else {
                return Err(err);
            }
        }
    }
    Ok(StepOutcome::DirChunk {
        entries,
        done: false,
    })
}

/// The engine selected for an [`AsyncIo`] on Linux and Android.
pub(crate) enum Platform {
    Uring(UringTransport),
    Positional(EpollTransport),
}

/// Whether `error` is how a system says it refuses io_uring: a seccomp filter or a sysctl (`EPERM`,
/// `EACCES`) or a kernel without it (`ENOSYS`). Any other error is a real failure.
fn refused(error: &io::Error) -> bool {
    matches!(
        error.raw_os_error(),
        Some(libc::EPERM | libc::EACCES | libc::ENOSYS)
    )
}

impl Platform {
    /// Chooses the engine: the positional one if `options` force it, else `io_uring` from `uring`
    /// (the setup of the first ring), and the positional one if that setup was refused.
    pub(crate) fn choose(
        options: &AsyncIoOptions,
        uring: impl FnOnce() -> io::Result<UringTransport>,
    ) -> io::Result<Self> {
        if options.positional_io {
            return Ok(Self::Positional(EpollTransport::new(options)?));
        }
        match uring() {
            Ok(uring) => Ok(Self::Uring(uring)),
            Err(error) if refused(&error) => Ok(Self::Positional(EpollTransport::new(options)?)),
            Err(error) => Err(error),
        }
    }

    #[cfg(test)]
    pub(crate) fn backend(&self) -> IoBackend {
        match self {
            Self::Uring(_) => IoBackend::IoUring,
            Self::Positional(_) => IoBackend::Positional,
        }
    }
}

#[cfg(test)]
#[path = "../tests/unit/linux.rs"]
mod tests;
