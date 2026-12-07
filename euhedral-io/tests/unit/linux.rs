use std::sync::Arc;

use super::*;
use crate::AsyncIo;

fn with_setup_error(code: i32) -> io::Result<Arc<AsyncIo>> {
    Ok(AsyncIo::from_engine(Platform::choose(
        &AsyncIoOptions::default(),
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
        let engine = Platform::choose(&AsyncIoOptions::default(), || {
            UringTransport::probed(
                Box::new(move |_: &Submitter<'_>| Err(io::Error::from_raw_os_error(code))),
                super::super::MAX_PIECE,
            )
        })
        .unwrap();
        assert_eq!(engine.backend(), IoBackend::Positional, "errno {code}");
    }
    let refused = Platform::choose(&AsyncIoOptions::default(), || {
        UringTransport::probed(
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
    let engine = Platform::choose(&options, || panic!("io_uring was tried")).unwrap();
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
