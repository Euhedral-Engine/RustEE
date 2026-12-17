use super::*;
use crate::audio::{ChannelRole::*, SampleFormat};
use crate::buf::MediaBuf;
use crate::types::Timestamp;

fn surround() -> AudioLayout {
    AudioLayout::new(vec![
        FrontLeft,
        FrontRight,
        FrontCenter,
        Lfe,
        BackLeft,
        BackRight,
    ])
}

fn block(channels: u8, frames: u32, samples: &[f32], format: SampleFormat) -> PcmBlock {
    let data = match format {
        SampleFormat::I16Interleaved => samples
            .iter()
            .flat_map(|s| ((*s * 32768.0) as i16).to_le_bytes())
            .collect(),
        _ => samples.iter().flat_map(|s| s.to_le_bytes()).collect(),
    };
    PcmBlock {
        pts: Timestamp::new(42),
        sample_rate: 48_000,
        channels,
        frames,
        format,
        data: MediaBuf::from_vec(data),
    }
}

fn floats(block: &PcmBlock) -> Vec<f32> {
    block
        .data
        .as_slice()
        .as_chunks::<4>()
        .0
        .iter()
        .map(|c| f32::from_le_bytes(*c))
        .collect()
}

#[test]
fn itu_defaults_mix_5_1_to_stereo() {
    let down = Downmix::itu(
        &surround(),
        &AudioLayout::stereo(),
        &DownmixSettings::default(),
    )
    .unwrap();
    let k = std::f32::consts::FRAC_1_SQRT_2;
    // One frame: FL FR FC LFE BL BR.
    let input = block(
        6,
        1,
        &[1.0, 0.5, 0.25, 1.0, 0.125, 0.0625],
        SampleFormat::F32Interleaved,
    );
    let out = down.apply(input).unwrap();
    assert_eq!(
        (out.channels, out.frames, out.pts, out.sample_rate),
        (2, 1, Timestamp::new(42), 48_000)
    );
    let got = floats(&out);
    assert!(
        (got[0] - (1.0 + k * 0.25 + k * 0.125)).abs() < 1e-6,
        "{got:?}"
    );
    assert!(
        (got[1] - (0.5 + k * 0.25 + k * 0.0625)).abs() < 1e-6,
        "{got:?}"
    );
}

#[test]
fn itu_mono_is_the_mean_of_the_stereo_pair() {
    let down = Downmix::itu(
        &surround(),
        &AudioLayout::mono(),
        &DownmixSettings::default(),
    )
    .unwrap();
    let out = down
        .apply(block(
            6,
            1,
            &[1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
            SampleFormat::F32Interleaved,
        ))
        .unwrap();
    assert!((floats(&out)[0] - 0.5).abs() < 1e-6);
}

#[test]
fn caller_gains_and_matrix_are_used() {
    let settings = DownmixSettings {
        center_gain: 1.0,
        surround_gain: 0.0,
        lfe_gain: 0.5,
    };
    let down = Downmix::itu(&surround(), &AudioLayout::stereo(), &settings).unwrap();
    let out = down
        .apply(block(
            6,
            1,
            &[0.0, 0.0, 0.5, 1.0, 1.0, 1.0],
            SampleFormat::F32Interleaved,
        ))
        .unwrap();
    assert_eq!(floats(&out), [1.0, 1.0]);

    let matrix = Downmix::with_matrix(
        &AudioLayout::stereo(),
        &AudioLayout::mono(),
        vec![0.25, 0.75],
    )
    .unwrap();
    let out = matrix
        .apply(block(
            2,
            2,
            &[1.0, 0.0, 0.0, 1.0],
            SampleFormat::F32Interleaved,
        ))
        .unwrap();
    assert_eq!((out.channels, out.frames), (1, 2));
    assert_eq!(floats(&out), [0.25, 0.75]);
}

#[test]
fn sixteen_bit_blocks_keep_their_format() {
    let matrix =
        Downmix::with_matrix(&AudioLayout::stereo(), &AudioLayout::mono(), vec![0.5, 0.5]).unwrap();
    let out = matrix
        .apply(block(2, 1, &[0.5, 0.25], SampleFormat::I16Interleaved))
        .unwrap();
    assert_eq!(out.format, SampleFormat::I16Interleaved);
    let sample = i16::from_le_bytes([out.data.as_slice()[0], out.data.as_slice()[1]]);
    assert!((i32::from(sample) - 12288).abs() <= 1, "{sample}");
}

#[test]
fn ambisonic_input_needs_a_caller_matrix() {
    let first_order = AudioLayout::ambisonic(1).unwrap();
    let err = Downmix::itu(
        &first_order,
        &AudioLayout::stereo(),
        &DownmixSettings::default(),
    )
    .unwrap_err();
    assert!(
        matches!(err, MediaError::Unsupported(ref t) if t.contains("matrix")),
        "{err:?}"
    );
    let matrix = vec![1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0];
    let down = Downmix::with_matrix(&first_order, &AudioLayout::stereo(), matrix).unwrap();
    let out = down
        .apply(block(
            4,
            1,
            &[0.5, 0.25, 0.0, 0.0],
            SampleFormat::F32Interleaved,
        ))
        .unwrap();
    assert_eq!(floats(&out), [0.5, 0.25]);
}

#[test]
fn settings_and_shapes_are_refused_early() {
    for settings in [
        DownmixSettings {
            center_gain: -0.1,
            ..Default::default()
        },
        DownmixSettings {
            surround_gain: 2.5,
            ..Default::default()
        },
        DownmixSettings {
            lfe_gain: f32::NAN,
            ..Default::default()
        },
    ] {
        assert!(matches!(
            settings.validate(),
            Err(MediaError::InvalidConfig(_))
        ));
        assert!(Downmix::itu(&surround(), &AudioLayout::stereo(), &settings).is_err());
    }
    let defaults = DownmixSettings::default();
    // Not smaller, empty, and an ITU target that is neither mono nor stereo.
    assert!(Downmix::itu(&AudioLayout::stereo(), &AudioLayout::stereo(), &defaults).is_err());
    assert!(Downmix::itu(&AudioLayout::new(vec![]), &AudioLayout::mono(), &defaults).is_err());
    let quad = AudioLayout::new(vec![FrontLeft, FrontRight, BackLeft, BackRight]);
    assert!(Downmix::itu(&surround(), &quad, &defaults).is_err());
    // Matrix: wrong length, out-of-range and non-finite coefficients.
    let (stereo, mono) = (AudioLayout::stereo(), AudioLayout::mono());
    assert!(Downmix::with_matrix(&stereo, &mono, vec![1.0]).is_err());
    assert!(Downmix::with_matrix(&stereo, &mono, vec![1.0, MAX_COEFFICIENT + 1.0]).is_err());
    assert!(Downmix::with_matrix(&stereo, &mono, vec![1.0, f32::INFINITY]).is_err());
    assert!(Downmix::with_matrix(&stereo, &mono, vec![1.0, -MAX_COEFFICIENT]).is_ok());
}

#[test]
fn a_refused_block_comes_back_untouched() {
    let down = Downmix::itu(
        &surround(),
        &AudioLayout::stereo(),
        &DownmixSettings::default(),
    )
    .unwrap();
    for bad in [
        block(2, 1, &[0.0, 0.0], SampleFormat::F32Interleaved),
        block(6, 2, &[0.0; 6], SampleFormat::F32Interleaved),
    ] {
        let copy = (
            bad.pts,
            bad.channels,
            bad.frames,
            bad.data.as_slice().to_vec(),
        );
        let (back, err) = down.apply(bad).unwrap_err();
        assert!(matches!(err, MediaError::InvalidConfig(_)), "{err:?}");
        assert_eq!(
            (
                back.pts,
                back.channels,
                back.frames,
                back.data.as_slice().to_vec()
            ),
            copy
        );
    }
}
