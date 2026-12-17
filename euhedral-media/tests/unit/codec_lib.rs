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

#[test]
fn a_required_library_path_from_the_environment_has_no_fallback() {
    let env = || Some(std::ffi::OsString::from("/ci/libfoo.so"));
    let got = |env, required| candidate_names(None, env, "libfoo.so.1", required).unwrap();
    assert_eq!(got(env(), true), vec!["/ci/libfoo.so".to_owned()]);
    assert_eq!(got(env(), false).len(), 2);
    // Nothing named in the environment: the default name is all there is.
    assert_eq!(got(None, true), vec!["libfoo.so.1".to_owned()]);
}
