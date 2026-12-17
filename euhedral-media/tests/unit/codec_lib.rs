use super::*;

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
