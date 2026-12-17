use super::*;

#[test]
fn the_driver_library_is_found_or_reported_by_name() {
    // With no driver installed this is the skip path of every device test: an error, never a panic.
    // SAFETY: the driver is a system library.
    match unsafe { Library::open(DRIVER_LIBRARY) } {
        Ok(lib) => assert!(!lib.symbol(c"cuInit").is_null()),
        Err(e) => assert!(e.starts_with(DRIVER_LIBRARY), "{e}"),
    }
}
