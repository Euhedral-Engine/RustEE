//! Linux and Android: which engine an [`AsyncIo`] runs on, io_uring or the positional fallback.

use std::cell::Cell;
use std::collections::VecDeque;
use std::ffi::{CString, OsString};
use std::io;
use std::os::fd::RawFd;
use std::os::unix::ffi::OsStringExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use euhedral_core::frames::FrameBox;

use super::positional::Positional;
use super::uring::{Uring, c_path};
use super::{
    AsyncIo, AsyncIoOptions, Buf, DirEntry, DirEntryKind, Engine, IoBackend, OpId, Request,
    SubmitRefused, Then,
};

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

/// Iterative bottom-up directory stack for `create_dir_all` on Linux and Android.
///
/// Starts at the normalized target path; on `ENOENT`, pushes the missing parent so creation
/// proceeds from the shallowest missing ancestor back down to the target.
pub(super) struct CreateDirAllStack {
    pending: Vec<(PathBuf, CString)>,
    parent_pushes_left: usize,
}

impl CreateDirAllStack {
    /// Builds the initial stack for `path`. Rejects interior NUL bytes; accepts empty paths (which
    /// fail with `ENOENT` on the first `mkdir` attempt).
    pub(super) fn new(path: &Path) -> io::Result<Self> {
        let raw = c_path(path)?;
        if path.as_os_str().is_empty() {
            return Ok(Self {
                pending: vec![(PathBuf::new(), raw)],
                parent_pushes_left: 0,
            });
        }
        let normalized: PathBuf = path.components().collect();
        let depth = normalized.components().count();
        let cstr = c_path(&normalized)?;
        Ok(Self {
            pending: vec![(normalized, cstr)],
            parent_pushes_left: depth.saturating_add(16),
        })
    }

    /// The NUL-terminated path at the top of the stack.
    pub(super) fn current_cstr(&self) -> &CString {
        &self
            .pending
            .last()
            .expect("create_dir_all stack is non-empty")
            .1
    }

    /// Whether the current top is the final requested target path.
    pub(super) fn is_final(&self) -> bool {
        self.pending.len() == 1
    }

    /// Pops the completed top entry. Returns `true` when all directories are complete.
    pub(super) fn pop(&mut self) -> bool {
        self.pending.pop();
        self.pending.is_empty()
    }

    /// Pushes the parent of the current top path if one exists and the push budget allows it.
    pub(super) fn push_parent(&mut self) -> bool {
        if self.parent_pushes_left == 0 {
            return false;
        }
        let (current, _) = self
            .pending
            .last()
            .expect("create_dir_all stack is non-empty");
        let Some(parent) = current.parent() else {
            return false;
        };
        if parent.as_os_str().is_empty() || parent == current.as_path() {
            return false;
        }
        let parent_buf = parent.to_path_buf();
        let Ok(parent_cstr) = c_path(&parent_buf) else {
            return false;
        };
        self.parent_pushes_left -= 1;
        self.pending.push((parent_buf, parent_cstr));
        true
    }
}

/// The engine of an [`AsyncIo`].
pub(crate) enum Platform {
    Uring(Uring),
    Positional(Positional),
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
    /// Chooses the engine: the positional one if `options` force it, else io_uring from `uring` (the setup
    /// of the first ring), and the positional one if that setup was refused.
    pub(crate) fn choose(
        options: AsyncIoOptions,
        uring: impl FnOnce() -> io::Result<Uring>,
    ) -> io::Result<Self> {
        if options.positional_io {
            return Ok(Self::Positional(Positional::new(&options)?));
        }
        match uring() {
            Ok(uring) => Ok(Self::Uring(uring)),
            Err(error) if refused(&error) => Ok(Self::Positional(Positional::new(&options)?)),
            Err(error) => Err(error),
        }
    }
}

impl Engine for Platform {
    fn submit(
        &self,
        request: Request,
        buf: Buf,
        then: Then,
        limit: Option<Duration>,
        taken: &Cell<bool>,
    ) -> Result<OpId, SubmitRefused> {
        match self {
            Self::Uring(engine) => engine.submit(request, buf, then, limit, taken),
            Self::Positional(engine) => engine.submit(request, buf, then, limit, taken),
        }
    }

    fn cancel(&self, id: OpId) {
        match self {
            Self::Uring(engine) => engine.cancel(id),
            Self::Positional(engine) => engine.cancel(id),
        }
    }

    fn poll(&self, room: &mut dyn FnMut() -> bool, offer: &mut dyn FnMut(FrameBox) -> bool) {
        match self {
            Self::Uring(engine) => engine.poll(room, offer),
            Self::Positional(engine) => engine.poll(room, offer),
        }
    }

    fn backend(&self) -> IoBackend {
        match self {
            Self::Uring(engine) => engine.backend(),
            Self::Positional(engine) => engine.backend(),
        }
    }
}

impl AsyncIo {
    /// Asynchronous I/O on this machine: io_uring, or where the system refuses it the positional fallback
    /// (see [`backend`](Self::backend)). It fails only for another reason (no memory, no descriptors).
    pub fn open() -> io::Result<Arc<Self>> {
        Self::open_with_options(AsyncIoOptions::default())
    }

    /// As [`open`](Self::open), with options: [`AsyncIoOptions::positional_io`] forces the fallback.
    pub fn open_with_options(options: AsyncIoOptions) -> io::Result<Arc<Self>> {
        options.check()?;
        let engine = Platform::choose(options.clone(), Uring::native)?;
        Ok(Self::from_engine_with(engine, &options))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn with_setup_error(code: i32) -> io::Result<Arc<AsyncIo>> {
        Ok(AsyncIo::from_engine(Platform::choose(
            AsyncIoOptions::default(),
            || Err(io::Error::from_raw_os_error(code)),
        )?))
    }

    #[test]
    fn a_setup_the_system_refuses_selects_the_positional_engine() {
        for code in [libc::EPERM, libc::EACCES, libc::ENOSYS] {
            let io = with_setup_error(code).unwrap();
            assert_eq!(io.backend(), IoBackend::Positional, "errno {code}");
        }
    }

    /// A ring that sets up but whose `io_uring_enter` is refused (as some seccomp profiles do) is not used.
    #[test]
    fn an_enter_the_system_refuses_selects_the_positional_engine() {
        use io_uring::Submitter;
        for code in [libc::EPERM, libc::EACCES, libc::ENOSYS] {
            let engine = Platform::choose(AsyncIoOptions::default(), || {
                Uring::probed(
                    Box::new(move |_: &Submitter<'_>| Err(io::Error::from_raw_os_error(code))),
                    super::super::MAX_PIECE,
                )
            })
            .unwrap();
            assert_eq!(engine.backend(), IoBackend::Positional, "errno {code}");
        }
        let refused = Platform::choose(AsyncIoOptions::default(), || {
            Uring::probed(
                Box::new(|_: &Submitter<'_>| Err(io::Error::from_raw_os_error(libc::ENOMEM))),
                super::super::MAX_PIECE,
            )
        });
        assert!(matches!(refused, Err(ref e) if e.raw_os_error() == Some(libc::ENOMEM)));
    }

    #[test]
    fn any_other_setup_error_fails_the_open() {
        for code in [libc::ENOMEM, libc::EMFILE, libc::EINVAL, libc::ENFILE] {
            let Err(error) = with_setup_error(code) else {
                panic!("errno {code} did not fail the open");
            };
            assert_eq!(error.raw_os_error(), Some(code));
        }
    }

    #[test]
    fn the_option_forces_the_positional_engine_without_trying_io_uring() {
        let options = AsyncIoOptions {
            positional_io: true,
            ..AsyncIoOptions::default()
        };
        let engine = Platform::choose(options.clone(), || panic!("io_uring was tried")).unwrap();
        assert_eq!(engine.backend(), IoBackend::Positional);
        let io = AsyncIo::open_with_options(options).unwrap();
        assert_eq!(io.backend(), IoBackend::Positional);
    }

    #[test]
    fn by_default_io_uring_is_used_where_it_works() {
        // These tests run where io_uring works: the default is io_uring.
        let io = AsyncIo::open().unwrap();
        assert_eq!(io.backend(), IoBackend::IoUring);
    }

    fn make_dirent64(d_type: u8, name: &[u8]) -> Vec<u8> {
        let raw_len = DIRENT64_NAME_OFFSET + name.len() + 1;
        let reclen = (raw_len + 7) & !7;
        let mut record = vec![0u8; reclen];
        record[DIRENT64_RECLEN_OFFSET..DIRENT64_RECLEN_OFFSET + 2]
            .copy_from_slice(&(reclen as u16).to_ne_bytes());
        record[DIRENT64_TYPE_OFFSET] = d_type;
        record[DIRENT64_NAME_OFFSET..DIRENT64_NAME_OFFSET + name.len()].copy_from_slice(name);
        record
    }

    #[test]
    fn parse_getdents64_skips_dots_maps_kinds_and_queues_unknown() {
        let mut buf = Vec::new();
        buf.extend_from_slice(&make_dirent64(libc::DT_DIR, b"."));
        buf.extend_from_slice(&make_dirent64(libc::DT_DIR, b".."));
        buf.extend_from_slice(&make_dirent64(libc::DT_REG, b"file.txt"));
        buf.extend_from_slice(&make_dirent64(libc::DT_DIR, b"subdir"));
        buf.extend_from_slice(&make_dirent64(libc::DT_LNK, b"link"));
        buf.extend_from_slice(&make_dirent64(libc::DT_FIFO, b"pipe"));
        buf.extend_from_slice(&make_dirent64(libc::DT_UNKNOWN, b"mystery"));

        let mut entries = Vec::new();
        let mut unknown = VecDeque::new();
        parse_getdents64(&buf, &mut entries, &mut unknown).unwrap();

        assert_eq!(entries.len(), 5);
        assert_eq!(entries[0].name, "file.txt");
        assert_eq!(entries[0].kind, DirEntryKind::File);
        assert_eq!(entries[1].name, "subdir");
        assert_eq!(entries[1].kind, DirEntryKind::Dir);
        assert_eq!(entries[2].name, "link");
        assert_eq!(entries[2].kind, DirEntryKind::Symlink);
        assert_eq!(entries[3].name, "pipe");
        assert_eq!(entries[3].kind, DirEntryKind::Other);
        assert_eq!(entries[4].name, "mystery");
        assert_eq!(entries[4].kind, DirEntryKind::Other);
        assert_eq!(unknown.len(), 1);
        assert_eq!(unknown[0].0, 4);
        assert_eq!(unknown[0].1.as_bytes(), b"mystery");
    }

    #[test]
    fn parse_getdents64_rejects_truncated_and_malformed_records() {
        let mut entries = Vec::new();
        let mut unknown = VecDeque::new();
        // Truncated header (< 19 bytes).
        assert!(parse_getdents64(&[0u8; 10], &mut entries, &mut unknown).is_err());

        // `d_reclen` smaller than header.
        let mut bad_small = vec![0u8; 24];
        bad_small[DIRENT64_RECLEN_OFFSET..DIRENT64_RECLEN_OFFSET + 2]
            .copy_from_slice(&8u16.to_ne_bytes());
        assert!(parse_getdents64(&bad_small, &mut entries, &mut unknown).is_err());

        // `d_reclen` exceeding remaining buffer.
        let mut bad_large = vec![0u8; 24];
        bad_large[DIRENT64_RECLEN_OFFSET..DIRENT64_RECLEN_OFFSET + 2]
            .copy_from_slice(&64u16.to_ne_bytes());
        assert!(parse_getdents64(&bad_large, &mut entries, &mut unknown).is_err());

        // Unterminated entry name (no NUL in name region).
        let mut bad_nul = vec![b'a'; 24];
        bad_nul[DIRENT64_RECLEN_OFFSET..DIRENT64_RECLEN_OFFSET + 2]
            .copy_from_slice(&24u16.to_ne_bytes());
        assert!(parse_getdents64(&bad_nul, &mut entries, &mut unknown).is_err());
    }

    #[test]
    fn create_dir_all_stack_normalizes_and_walks_parents() {
        let mut empty = CreateDirAllStack::new(Path::new("")).unwrap();
        assert_eq!(empty.current_cstr().as_bytes(), b"");
        assert!(!empty.push_parent());

        let mut stack = CreateDirAllStack::new(Path::new("/a/./b/c/")).unwrap();
        assert_eq!(stack.current_cstr().as_bytes(), b"/a/b/c");
        assert!(stack.is_final());
        assert!(stack.push_parent());
        assert_eq!(stack.current_cstr().as_bytes(), b"/a/b");
        assert!(!stack.is_final());
        assert!(stack.push_parent());
        assert_eq!(stack.current_cstr().as_bytes(), b"/a");
        assert!(stack.push_parent());
        assert_eq!(stack.current_cstr().as_bytes(), b"/");
        assert!(!stack.push_parent());
        assert!(!stack.pop());
        assert!(!stack.pop());
        assert!(!stack.pop());
        assert!(stack.pop());
    }
}
