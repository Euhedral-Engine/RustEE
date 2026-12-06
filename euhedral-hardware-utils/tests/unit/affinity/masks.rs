use super::*;

#[test]
fn trims_and_validates() {
    let supported: CpuSet = [0, 1, 2, 3, 65].into_iter().collect();
    assert_eq!(
        canonical(&[0b101, 0, 0, 0], 66, &supported),
        Some(vec![0b101])
    );
    assert_eq!(canonical(&[0, 0b10], 66, &supported), Some(vec![0, 0b10]));
    assert_eq!(canonical(&[], 66, &supported), None);
    assert_eq!(canonical(&[0, 0], 66, &supported), None);
    // CPU 64 is a hole; CPU 66 is outside the span.
    assert_eq!(canonical(&[0, 0b1], 66, &supported), None);
    assert_eq!(canonical(&[0, 0b100], 66, &supported), None);
}

#[test]
fn counts_nonzero_words() {
    assert_eq!(nonzero_words(&[1, 0, 4]), 2);
    assert_eq!(nonzero_words(&[]), 0);
}
