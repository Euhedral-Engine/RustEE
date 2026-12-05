use super::*;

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
fn the_driver_library_is_found_or_reported_by_name() {
    // With no driver installed this is the skip path of every device test: an error, never a panic.
    match open(DRIVER_LIBRARY) {
        Ok(lib) => assert!(!lib.symbol(c"cuInit").is_null()),
        Err(e) => assert!(e.starts_with(DRIVER_LIBRARY), "{e}"),
    }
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
