use super::*;

/// An ADTS header (no CRC) for `profile`, sampling index, channel config and frame length.
fn adts(profile: u8, index: u8, channels: u8, frame_len: usize) -> Vec<u8> {
    let mut b = vec![0xFF, 0xF1, 0, 0, 0, 0, 0xFC];
    b[2] = (profile << 6) | (index << 2) | (channels >> 2);
    b[3] = ((channels & 3) << 6) | ((frame_len >> 11) & 3) as u8;
    b[4] = (frame_len >> 3) as u8;
    b[5] = (((frame_len & 7) << 5) as u8) | 0x1F;
    b.resize(frame_len.max(7), 0);
    b
}

#[test]
fn asc_gives_rate_and_layout_of_mono_stereo_and_5_1() {
    let stereo_44 = AudioSpecificConfig::parse(&[0x12, 0x10]).unwrap();
    assert_eq!(
        (stereo_44.sample_rate, stereo_44.channel_config),
        (44_100, 2)
    );
    assert_eq!(stereo_44.layout(), AudioLayout::stereo());
    let mono_48 = AudioSpecificConfig::parse(&[0x11, 0x88]).unwrap();
    assert_eq!((mono_48.sample_rate, mono_48.channel_config), (48_000, 1));
    assert_eq!(mono_48.layout(), AudioLayout::mono());
    let surround = AudioSpecificConfig::parse(&[0x11, 0xB0]).unwrap();
    assert_eq!(surround.channel_config, 6);
    assert_eq!(
        surround.layout().roles,
        [
            ChannelRole::FrontLeft,
            ChannelRole::FrontRight,
            ChannelRole::FrontCenter,
            ChannelRole::Lfe,
            ChannelRole::BackLeft,
            ChannelRole::BackRight
        ]
    );
}

#[test]
fn asc_reads_an_explicit_sampling_rate_and_ignores_extension_bytes() {
    // AOT 2, index 15, 12345 Hz in 24 bits, channel config 2, three zero flag bits (40 bits).
    let bits: u64 = (2 << 35) | (15 << 31) | (12_345 << 7) | (2 << 3);
    let asc = AudioSpecificConfig::parse(&bits.to_be_bytes()[3..]).unwrap();
    assert_eq!(asc.sample_rate, 12_345);
}

#[test]
fn asc_refusals_name_the_reason() {
    // 5 = SBR object type, 31 = escape to object type 39, truncated, reserved rate index 13.
    assert!(matches!(
        AudioSpecificConfig::parse(&[0x2B, 0x11, 0x90]),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        AudioSpecificConfig::parse(&[0xF8, 0x04, 0x00]),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        AudioSpecificConfig::parse(&[0x12]),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        AudioSpecificConfig::parse(&[]),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        AudioSpecificConfig::parse(&[0x16, 0x90]),
        Err(MediaError::InvalidConfig(_))
    ));
    // Channel configurations 0 (program config), 3 and 7.
    for config in [0u16, 3, 7] {
        let word = (2u16 << 11) | (4 << 7) | (config << 3);
        assert!(matches!(
            AudioSpecificConfig::parse(&word.to_be_bytes()),
            Err(MediaError::Unsupported(_))
        ));
    }
    // 960-sample frames and a core coder.
    let base = (2u16 << 11) | (4 << 7) | (2 << 3);
    assert!(matches!(
        AudioSpecificConfig::parse(&(base | 4).to_be_bytes()),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        AudioSpecificConfig::parse(&(base | 2).to_be_bytes()),
        Err(MediaError::Unsupported(_))
    ));
}

#[test]
fn adts_header_gives_parameters_and_lengths() {
    let header = AdtsHeader::parse(&adts(1, 4, 2, 300)).unwrap();
    assert_eq!(header.sample_rate, 44_100);
    assert_eq!(header.channel_config, 2);
    assert_eq!((header.header_len, header.frame_len), (7, 300));
    assert_eq!(header.layout(), AudioLayout::stereo());
    let mut crc = adts(1, 3, 6, 40);
    crc[1] = 0xF0;
    assert_eq!(AdtsHeader::parse(&crc).unwrap().header_len, 9);
}

#[test]
fn adts_header_refusals() {
    assert!(matches!(
        AdtsHeader::parse(&[0xFF, 0xF1, 0x4C]),
        Err(MediaError::Corrupt(_))
    ));
    let mut no_sync = adts(1, 4, 2, 20);
    no_sync[0] = 0;
    assert!(matches!(
        AdtsHeader::parse(&no_sync),
        Err(MediaError::Corrupt(_))
    ));
    assert!(matches!(
        AdtsHeader::parse(&adts(0, 4, 2, 20)),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        AdtsHeader::parse(&adts(1, 13, 2, 20)),
        Err(MediaError::Corrupt(_))
    ));
    assert!(matches!(
        AdtsHeader::parse(&adts(1, 4, 3, 20)),
        Err(MediaError::Unsupported(_))
    ));
    let mut long = adts(1, 4, 2, 20);
    long.truncate(19);
    assert!(matches!(
        AdtsHeader::parse(&long),
        Err(MediaError::Corrupt(_))
    ));
    assert!(matches!(
        AdtsHeader::parse(&adts(1, 4, 2, 6)),
        Err(MediaError::Corrupt(_))
    ));
}
