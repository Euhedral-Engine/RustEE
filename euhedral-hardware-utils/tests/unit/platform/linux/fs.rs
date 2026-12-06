use super::*;
use crate::monitor::sampling::SignalValidity;
use crate::platform::testing::TempDir;

#[test]
fn reads_are_bounded() {
    let dir = TempDir::new("bounded");
    let big = dir.path().join("big");
    std::fs::write(&big, vec![b'1'; MAX_FILE_BYTES as usize + 1]).unwrap();
    assert!(read_bounded(&big).is_err());
    std::fs::write(&big, vec![b'1'; MAX_FILE_BYTES as usize]).unwrap();
    assert_eq!(read_bounded(&big).unwrap().len(), MAX_FILE_BYTES as usize);
}

#[test]
fn a_vanished_source_fails_and_a_never_seen_one_is_absent() {
    let dir = TempDir::new("sources");
    let file = dir.path().join("value");
    let mut sources = Sources::default();
    let parse = |text: &str| text.trim().parse::<u64>().ok();
    assert_eq!(
        sources.signal(Some(&file), 1, parse).validity(),
        SignalValidity::Unsupported
    );
    std::fs::write(&file, "42\n").unwrap();
    assert_eq!(sources.signal(Some(&file), 2, parse).get(), Some(42));
    std::fs::write(&file, "x").unwrap();
    assert_eq!(
        sources.signal(Some(&file), 3, parse).validity(),
        SignalValidity::TransientFailure
    );
    std::fs::remove_file(&file).unwrap();
    assert_eq!(
        sources.signal(Some(&file), 4, parse).validity(),
        SignalValidity::TransientFailure
    );
    assert_eq!(
        sources.signal(None, 5, parse).validity(),
        SignalValidity::Unsupported
    );
}
