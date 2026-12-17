use super::*;
use std::ffi::OsString;
use std::path::Path;

/// A library every process of the platform can load, a function it exports, and the file names (lower case,
/// substrings) the function's code may be in. On Windows `GetCurrentProcessId` may be a forwarder to
/// `kernelbase.dll`, and `GetProcAddress` returns the forwarded address: either file is right.
#[cfg(windows)]
const SYSTEM: (&str, &CStr, &[&str]) = (
    "kernel32.dll",
    c"GetCurrentProcessId",
    &["kernel32", "kernelbase"],
);
#[cfg(all(unix, target_os = "macos"))]
const SYSTEM: (&str, &CStr, &[&str]) = ("libSystem.B.dylib", c"getpid", &["libsystem"]);
#[cfg(all(unix, not(target_os = "macos")))]
const SYSTEM: (&str, &CStr, &[&str]) = ("libc.so.6", c"getpid", &["libc"]);

fn open(name: &str) -> Result<Library, String> {
    // SAFETY: the tests load system libraries, or names that do not exist.
    unsafe { Library::open(name) }
}

#[test]
fn a_missing_library_is_an_error_naming_it() {
    let err = open("euhedral-no-such-library-4f2a").unwrap_err();
    assert!(err.starts_with("euhedral-no-such-library-4f2a: "), "{err}");
    assert!(
        err.len() > "euhedral-no-such-library-4f2a: ".len(),
        "carries a reason: {err}"
    );
}

#[test]
fn a_name_with_a_nul_is_an_error() {
    let err = open("a\0b").unwrap_err();
    assert!(err.contains("NUL"), "{err}");
}

#[test]
fn a_missing_symbol_is_named() {
    let lib = open(SYSTEM.0).unwrap();
    assert!(lib.symbol(c"euhedral_no_such_symbol").is_null());
    let err = lib.require(c"euhedral_no_such_symbol").unwrap_err();
    assert_eq!(err, "no euhedral_no_such_symbol");
}

#[test]
fn a_symbol_is_found_and_its_file_is_the_library() {
    let lib = open(SYSTEM.0).unwrap();
    let p = lib.require(SYSTEM.1).unwrap();
    let file = Library::file_of(p).expect("the loader names the file");
    let name = file.file_name().unwrap().to_string_lossy().to_lowercase();
    assert!(SYSTEM.2.iter().any(|n| name.contains(n)), "{file:?}");
    assert!(file.parent().is_some());
}

#[test]
fn an_address_outside_any_library_has_no_file() {
    assert_eq!(Library::file_of(std::ptr::null_mut()), None);
}

#[test]
fn an_explicit_path_is_the_only_candidate() {
    let got = search_candidates(
        Some(Path::new("/opt/x/libfoo.so")),
        Some("/env/libfoo.so".into()),
        "libfoo.so.1",
    );
    assert_eq!(got.unwrap(), vec!["/opt/x/libfoo.so".to_owned()]);
}

#[test]
fn the_environment_path_comes_before_the_default_name() {
    let got = search_candidates(None, Some("/env/libfoo.so".into()), "libfoo.so.1").unwrap();
    assert_eq!(
        got,
        vec!["/env/libfoo.so".to_owned(), "libfoo.so.1".to_owned()]
    );
}

#[test]
fn an_unset_or_empty_environment_leaves_the_default_name() {
    assert_eq!(
        search_candidates(None, None, "libfoo.so.1").unwrap(),
        vec!["libfoo.so.1".to_owned()]
    );
    assert_eq!(
        search_candidates(None, Some(OsString::new()), "libfoo.so.1").unwrap(),
        vec!["libfoo.so.1".to_owned()]
    );
}

#[cfg(unix)]
#[test]
fn a_path_that_is_not_utf8_is_refused() {
    use std::os::unix::ffi::OsStringExt;
    let path = std::path::PathBuf::from(OsString::from_vec(vec![b'/', 0xFF, 0xFE]));
    assert!(search_candidates(Some(&path), None, "x").is_err());
}

#[test]
fn the_first_candidate_that_loads_wins_and_every_failure_is_reported() {
    let names = ["/nonexistent/euhedral-a.so".to_owned(), SYSTEM.0.to_owned()];
    // SAFETY: a system library.
    assert!(unsafe { open_first(&names) }.is_ok());
    let names = [
        "/nonexistent/euhedral-a.so".to_owned(),
        "/nonexistent/euhedral-b.so".to_owned(),
    ];
    // SAFETY: neither exists.
    let err = unsafe { open_first(&names) }.unwrap_err();
    assert!(
        err.contains("euhedral-a") && err.contains("euhedral-b"),
        "{err}"
    );
}
