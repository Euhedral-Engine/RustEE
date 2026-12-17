use std::mem::{align_of, offset_of, size_of};

use super::*;

#[test]
fn stream_info_head_matches_the_leading_fields_of_cstreaminfo() {
    // CStreamInfo begins `INT sampleRate; INT frameSize; INT numChannels;` and then a pointer.
    assert_eq!(size_of::<StreamInfoHead>(), 12);
    assert_eq!(align_of::<StreamInfoHead>(), 4);
    assert_eq!(offset_of!(StreamInfoHead, sample_rate), 0);
    assert_eq!(offset_of!(StreamInfoHead, frame_size), 4);
    assert_eq!(offset_of!(StreamInfoHead, num_channels), 8);
}

#[test]
fn library_name_and_codes_match_the_headers() {
    #[cfg(windows)]
    assert_eq!(AAC_LIBRARY, "fdk-aac.dll");
    #[cfg(not(windows))]
    assert_eq!(AAC_LIBRARY, "libfdk-aac.so.2");
    assert_eq!(TT_MP4_RAW, 0);
    assert_eq!(TT_MP4_ADTS, 2);
    assert_eq!(AAC_DEC_OK, 0);
    assert_eq!(AAC_DEC_NOT_ENOUGH_BITS, 0x1002);
}
