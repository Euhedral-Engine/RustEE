use super::*;

#[test]
fn a_failed_end_of_capture_names_the_first_refused_call() {
    let first =
        GpuError::Capture("cuEventRecord: operation not permitted when stream is capturing".into());
    let end = GpuError::Capture("cuStreamEndCapture: the capture was invalidated (901)".into());
    let GpuError::Capture(text) = capture_failure(Some(first), end) else {
        panic!("a capture error");
    };
    let at = |needle: &str| {
        text.find(needle)
            .unwrap_or_else(|| panic!("{needle} in {text}"))
    };
    assert!(at("cuEventRecord") < at("cuStreamEndCapture"), "{text}");
}

#[test]
fn a_failed_end_of_capture_alone_is_reported_as_it_is() {
    let end = GpuError::Capture("cuStreamEndCapture: failed".into());
    assert_eq!(
        capture_failure(None, end),
        GpuError::Capture("cuStreamEndCapture: failed".into())
    );
}

#[test]
fn an_earlier_error_of_another_kind_is_returned_as_it_is() {
    let join = GpuError::Invalid("a join failed".into());
    let end = GpuError::Capture("cuStreamEndCapture: failed".into());
    assert_eq!(capture_failure(Some(join.clone()), end), join);
}
