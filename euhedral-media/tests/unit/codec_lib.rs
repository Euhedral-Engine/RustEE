use super::*;
use std::path::PathBuf;

#[test]
fn an_explicit_path_is_the_only_candidate() {
    let got = candidates(
        Some(Path::new("/opt/x/libfoo.so")),
        Some("/env/libfoo.so".into()),
        "libfoo.so.1",
    );
    assert_eq!(got.unwrap(), vec!["/opt/x/libfoo.so".to_owned()]);
}

#[test]
fn the_environment_path_comes_before_the_default_name() {
    let got = candidates(None, Some("/env/libfoo.so".into()), "libfoo.so.1").unwrap();
    assert_eq!(
        got,
        vec!["/env/libfoo.so".to_owned(), "libfoo.so.1".to_owned()]
    );
}

#[test]
fn an_unset_or_empty_environment_leaves_the_default_name() {
    assert_eq!(
        candidates(None, None, "libfoo.so.1").unwrap(),
        vec!["libfoo.so.1".to_owned()]
    );
    assert_eq!(
        candidates(None, Some(OsString::new()), "libfoo.so.1").unwrap(),
        vec!["libfoo.so.1".to_owned()]
    );
}

#[cfg(unix)]
#[test]
fn a_path_that_is_not_utf8_is_refused() {
    use std::os::unix::ffi::OsStringExt;
    let path = PathBuf::from(OsString::from_vec(vec![b'/', 0xFF, 0xFE]));
    assert!(matches!(
        candidates(Some(&path), None, "x"),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn a_library_that_does_not_load_is_unsupported_and_named() {
    let err = open(
        Some(Path::new("/nonexistent/euhedral-no-such-codec.so")),
        "EUHEDRAL_TEST_NO_SUCH_VARIABLE",
        "libeuhedral-codec.so.9",
        "Test",
    )
    .unwrap_err();
    match err {
        MediaError::Unsupported(text) => {
            assert!(text.contains("libeuhedral-codec.so.9"), "{text}");
            assert!(text.contains("euhedral-no-such-codec"), "{text}");
        }
        other => panic!("expected Unsupported, got {other:?}"),
    }
}
