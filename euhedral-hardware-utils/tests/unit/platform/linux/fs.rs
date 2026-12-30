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

#[test]
fn permission_denied_and_unsupported_on_unseen_sources_are_absent() {
    let parse = |text: &str| text.trim().parse::<u64>().ok();
    let path = Path::new("/proc/stat");

    let mut denied =
        Sources::with_reader(|_| Err(io::Error::new(io::ErrorKind::PermissionDenied, "sandbox")));
    assert_eq!(
        denied.signal(Some(path), 1, parse).validity(),
        SignalValidity::Unsupported
    );

    let mut unsupported =
        Sources::with_reader(|_| Err(io::Error::new(io::ErrorKind::Unsupported, "disabled")));
    assert_eq!(
        unsupported.signal(Some(path), 2, parse).validity(),
        SignalValidity::Unsupported
    );

    let mut corrupt =
        Sources::with_reader(|_| Err(io::Error::new(io::ErrorKind::InvalidData, "corrupt")));
    assert_eq!(
        corrupt.signal(Some(path), 3, parse).validity(),
        SignalValidity::TransientFailure
    );
}

#[test]
fn permission_denied_after_seen_is_a_transient_failure() {
    let dir = TempDir::new("sources-revoked");
    let file = dir.path().join("value");
    std::fs::write(&file, "7\n").unwrap();
    let parse = |text: &str| text.trim().parse::<u64>().ok();

    let mut sources = Sources::default();
    assert_eq!(sources.signal(Some(&file), 1, parse).get(), Some(7));

    sources.reader = |_| Err(io::Error::new(io::ErrorKind::PermissionDenied, "revoked"));
    assert_eq!(
        sources.signal(Some(&file), 2, parse).validity(),
        SignalValidity::TransientFailure
    );
}

fn latching_source(path: &str) -> OptionalSource {
    let source = OptionalSource::new(path.into());
    #[cfg(not(target_os = "android"))]
    let source = OptionalSource {
        skip_on_denial: true,
        ..source
    };
    source
}

#[test]
fn optional_sources_stop_reading_after_their_own_permission_denial() {
    let expected = ["proc/schedstat", "proc/diskstats", "sys/class/thermal"];
    let mut sources = expected.map(latching_source);
    let mut attempts = [0; 3];

    for sample in 0..5 {
        for (index, source) in sources.iter_mut().enumerate() {
            let read = source.read(|path| {
                assert_eq!(path, Path::new(expected[index]));
                attempts[index] += 1;
                if index == sample {
                    Err(io::Error::from(io::ErrorKind::PermissionDenied))
                } else {
                    Ok(())
                }
            });
            assert_eq!(read.transpose().unwrap(), (sample < index).then_some(()));
        }
    }
    assert_eq!(attempts, [1, 2, 3]);
}

#[test]
fn optional_sources_resume_reading_after_transient_errors() {
    let mut source = latching_source("proc/schedstat");
    let mut read = |result| {
        source
            .read(|_| result)
            .expect("source should remain active")
    };
    for kind in [
        io::ErrorKind::Interrupted,
        io::ErrorKind::NotFound,
        io::ErrorKind::InvalidData,
    ] {
        assert_eq!(read(Err(io::Error::from(kind))).unwrap_err().kind(), kind);
        assert_eq!(read(Ok("sample")).unwrap(), "sample");
    }
}

#[cfg(not(target_os = "android"))]
#[test]
fn optional_sources_retry_after_permission_denial_outside_android() {
    let mut source = OptionalSource::new("proc/diskstats".into());
    let read = source.read(|_| Err::<(), _>(io::Error::from(io::ErrorKind::PermissionDenied)));
    assert_eq!(
        read.unwrap().unwrap_err().kind(),
        io::ErrorKind::PermissionDenied
    );
    assert_eq!(source.read(|_| Ok("sample")).unwrap().unwrap(), "sample");
}
