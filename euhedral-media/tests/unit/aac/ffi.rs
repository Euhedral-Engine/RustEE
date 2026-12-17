use std::mem::{align_of, offset_of, size_of};

use super::*;

#[test]
fn stream_info_head_matches_the_leading_fields_of_cstreaminfo() {
    // Probe of the installed aacdecoder_lib.h: sizeof(CStreamInfo) is 128, with sampleRate at 0, frameSize at 4 and
    // numChannels at 8; only that 12-byte prefix is bound.
    assert_eq!(size_of::<StreamInfoHead>(), 12);
    assert_eq!(align_of::<StreamInfoHead>(), 4);
    assert_eq!(offset_of!(StreamInfoHead, sample_rate), 0);
    assert_eq!(offset_of!(StreamInfoHead, frame_size), 4);
    assert_eq!(offset_of!(StreamInfoHead, num_channels), 8);
}
