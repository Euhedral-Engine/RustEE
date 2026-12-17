use super::*;

fn head(channels: u8, family: u8, table: &[u8]) -> Vec<u8> {
    let mut b = b"OpusHead".to_vec();
    b.extend([
        1, channels, 0x38, 0x01, 0x80, 0xBB, 0, 0, 0xCD, 0xFF, family,
    ]);
    b.extend_from_slice(table);
    b
}

#[test]
fn family_0_is_mono_or_stereo_with_an_implied_mapping() {
    let stereo = OpusHead::parse(&head(2, 0, &[])).unwrap();
    assert_eq!((stereo.streams, stereo.coupled), (1, 1));
    assert_eq!(stereo.mapping, [0, 1]);
    assert_eq!(stereo.pre_skip, 312);
    assert_eq!(stereo.input_sample_rate, 48_000);
    assert_eq!(stereo.output_gain, -51);
    assert_eq!(stereo.layout().unwrap(), AudioLayout::stereo());
    let mono = OpusHead::parse(&head(1, 0, &[])).unwrap();
    assert_eq!((mono.streams, mono.coupled), (1, 0));
    assert_eq!(mono.layout().unwrap(), AudioLayout::mono());
}

#[test]
fn family_1_takes_its_table_and_gives_vorbis_order() {
    let h = OpusHead::parse(&head(6, 1, &[4, 2, 0, 4, 1, 2, 3, 5])).unwrap();
    assert_eq!((h.streams, h.coupled), (4, 2));
    assert_eq!(h.mapping, [0, 4, 1, 2, 3, 5]);
    use ChannelRole::*;
    assert_eq!(
        h.layout().unwrap().roles,
        [FrontLeft, FrontCenter, FrontRight, BackLeft, BackRight, Lfe]
    );
    for channels in 1..=8u8 {
        let table: Vec<u8> = [channels, 0].into_iter().chain(0..channels).collect();
        let h = OpusHead::parse(&head(channels, 1, &table)).unwrap();
        assert_eq!(h.layout().unwrap().channels(), usize::from(channels));
    }
}

#[test]
fn family_2_gives_acn_roles_with_an_optional_stereo_pair() {
    let first_order = OpusHead::parse(&head(4, 2, &[4, 0, 0, 1, 2, 3])).unwrap();
    assert_eq!(
        first_order.layout().unwrap(),
        AudioLayout::ambisonic(1).unwrap()
    );
    let table: Vec<u8> = [5, 1].into_iter().chain(0..6).collect();
    let with_pair = OpusHead::parse(&head(6, 2, &table))
        .unwrap()
        .layout()
        .unwrap();
    assert_eq!(with_pair.roles[3], ChannelRole::Ambisonic(3));
    assert_eq!(
        &with_pair.roles[4..],
        [ChannelRole::FrontLeft, ChannelRole::FrontRight]
    );
    assert_eq!(
        OpusHead::parse(&head(1, 2, &[1, 0, 0]))
            .unwrap()
            .layout()
            .unwrap(),
        AudioLayout::ambisonic(0).unwrap()
    );
}

#[test]
fn family_255_has_opaque_channels_and_silent_entries_are_allowed() {
    let h = OpusHead::parse(&head(3, 255, &[2, 1, 0, 255, 2])).unwrap();
    assert_eq!(h.layout().unwrap().roles, [ChannelRole::Other; 3]);
}

#[test]
fn head_refusals() {
    assert!(matches!(
        OpusHead::parse(b"OpusTags"),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        OpusHead::parse(&head(2, 0, &[])[..18]),
        Err(MediaError::InvalidConfig(_))
    ));
    let mut wrong_magic = head(2, 0, &[]);
    wrong_magic[0] = b'o';
    assert!(matches!(
        OpusHead::parse(&wrong_magic),
        Err(MediaError::InvalidConfig(_))
    ));
    let mut version = head(2, 0, &[]);
    version[8] = 0x10;
    assert!(matches!(
        OpusHead::parse(&version),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        OpusHead::parse(&head(0, 0, &[])),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        OpusHead::parse(&head(3, 0, &[])),
        Err(MediaError::InvalidConfig(_))
    ));
    // Projection (3) and a reserved family.
    assert!(matches!(
        OpusHead::parse(&head(4, 3, &[1, 1, 0, 1, 2, 3])),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        OpusHead::parse(&head(2, 9, &[])),
        Err(MediaError::Unsupported(_))
    ));
    // Family 1 holds at most eight channels; family 2 needs a square (plus two).
    let nine: Vec<u8> = [9, 0].into_iter().chain(0..9).collect();
    assert!(matches!(
        OpusHead::parse(&head(9, 1, &nine)),
        Err(MediaError::InvalidConfig(_))
    ));
    let five: Vec<u8> = [5, 0].into_iter().chain(0..5).collect();
    assert!(matches!(
        OpusHead::parse(&head(5, 2, &five)),
        Err(MediaError::InvalidConfig(_))
    ));
    // Table too short, no streams, more coupled than streams, mapping outside the decoded channels.
    assert!(matches!(
        OpusHead::parse(&head(2, 1, &[1, 1, 0])),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        OpusHead::parse(&head(2, 1, &[0, 0, 0, 1])),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        OpusHead::parse(&head(2, 1, &[1, 2, 0, 1])),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        OpusHead::parse(&head(2, 1, &[1, 1, 0, 2])),
        Err(MediaError::InvalidConfig(_))
    ));
}
