use super::*;
use crate::audio::SampleFormat;
use crate::buf::MediaBuf;

const MS: Rational = Rational::new(1, 1000);

fn tone_block(rate: u32, start: usize, frames: usize, freq: f64, pts: i64) -> PcmBlock {
    let mut data = Vec::with_capacity(frames * 8);
    for n in start..start + frames {
        let s = (2.0 * std::f64::consts::PI * freq * n as f64 / f64::from(rate)).sin() as f32 * 0.5;
        data.extend(s.to_le_bytes());
        data.extend((-s).to_le_bytes());
    }
    PcmBlock {
        pts: Timestamp::new(pts),
        sample_rate: rate,
        channels: 2,
        frames: frames as u32,
        format: SampleFormat::F32Interleaved,
        data: MediaBuf::from_vec(data),
    }
}

fn left(blocks: &[PcmBlock]) -> Vec<f32> {
    blocks
        .iter()
        .flat_map(|b| {
            b.data
                .as_slice()
                .as_chunks::<8>()
                .0
                .iter()
                .map(|c| f32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        })
        .collect()
}

/// Amplitude and phase-insensitive fit of `freq` in `samples` taken at `rate`.
fn amplitude(samples: &[f32], rate: u32, freq: f64) -> f64 {
    let w = 2.0 * std::f64::consts::PI * freq / f64::from(rate);
    let (mut re, mut im) = (0.0, 0.0);
    for (n, s) in samples.iter().enumerate() {
        re += f64::from(*s) * (w * n as f64).cos();
        im += f64::from(*s) * (w * n as f64).sin();
    }
    2.0 * (re * re + im * im).sqrt() / samples.len() as f64
}

fn run(from: u32, to: u32, total: usize, chunk: usize) -> Vec<PcmBlock> {
    let mut resampler = Resampler::new(ResamplerSettings::new(to), MS).unwrap();
    let mut out = Vec::new();
    let mut at = 0;
    while at < total {
        let n = chunk.min(total - at);
        let pts = (at as i64 * 1000) / i64::from(from);
        resampler
            .process(tone_block(from, at, n, 1000.0, pts), &mut out)
            .unwrap();
        at += n;
    }
    resampler.flush(&mut out);
    out
}

#[test]
fn a_tone_keeps_its_frequency_and_amplitude_across_rates() {
    for (from, to) in [
        (44_100, 48_000),
        (48_000, 44_100),
        (48_000, 16_000),
        (8_000, 48_000),
    ] {
        let total = from as usize / 2;
        let out = run(from, to, total, 1000);
        let samples = left(&out);
        // Within a frame of the exact count the stream's length implies.
        let expected = total as u64 * u64::from(to) / u64::from(from);
        assert!(
            samples.len().abs_diff(expected as usize) <= 1,
            "{from}->{to}: {} vs {expected}",
            samples.len()
        );
        let mid = &samples[samples.len() / 4..samples.len() * 3 / 4];
        let at_tone = amplitude(mid, to, 1000.0);
        assert!(
            (at_tone - 0.5).abs() < 0.01,
            "{from}->{to}: amplitude {at_tone}"
        );
        let off_tone = amplitude(mid, to, 1500.0);
        assert!(off_tone < 0.01, "{from}->{to}: leakage {off_tone}");
        assert!(out.iter().all(|b| b.sample_rate == to && b.channels == 2));
    }
}

#[test]
fn chunking_does_not_change_the_output() {
    let whole = left(&run(44_100, 48_000, 8000, 8000));
    let split = left(&run(44_100, 48_000, 8000, 333));
    assert_eq!(whole.len(), split.len());
    for (a, b) in whole.iter().zip(&split) {
        assert!((a - b).abs() < 1e-6);
    }
}

#[test]
fn timestamps_follow_the_output_sample_count() {
    let out = run(44_100, 48_000, 44_100, 1000);
    let mut frames = 0u64;
    for block in &out {
        let expected = (frames * 1000 + 24_000) / 48_000;
        assert!(
            block.pts.ticks().abs_diff(expected as i64) <= 1,
            "pts {} vs {expected}",
            block.pts.ticks()
        );
        frames += u64::from(block.frames);
    }
    assert!(frames.abs_diff(48_000) <= 1, "{frames}");
}

#[test]
fn a_block_at_the_output_rate_passes_through() {
    let mut resampler = Resampler::new(ResamplerSettings::new(48_000), MS).unwrap();
    let input = tone_block(48_000, 0, 100, 440.0, 5);
    let bytes = input.data.as_slice().to_vec();
    let mut out = Vec::new();
    resampler.process(input, &mut out).unwrap();
    assert_eq!(out.len(), 1);
    assert_eq!(
        (out[0].pts, out[0].frames, out[0].data.as_slice()),
        (Timestamp::new(5), 100, &bytes[..])
    );
}

#[test]
fn every_accepted_setting_works_and_every_refusal_is_early() {
    for (half, cutoff) in [(2, 0.5), (128, 1.0), (16, 0.95)] {
        let settings = ResamplerSettings {
            output_rate: MIN_RATE,
            filter_half_length: half,
            cutoff,
            ..ResamplerSettings::new(MIN_RATE)
        };
        let mut resampler = Resampler::new(settings, MS).unwrap();
        let mut out = Vec::new();
        resampler
            .process(tone_block(48_000, 0, 4800, 100.0, 0), &mut out)
            .unwrap();
        resampler.flush(&mut out);
        assert!(!out.is_empty());
    }
    assert!(Resampler::new(ResamplerSettings::new(MAX_RATE), MS).is_ok());
    for bad in [
        ResamplerSettings::new(MIN_RATE - 1),
        ResamplerSettings::new(MAX_RATE + 1),
        ResamplerSettings {
            filter_half_length: 1,
            ..ResamplerSettings::new(48_000)
        },
        ResamplerSettings {
            filter_half_length: 129,
            ..ResamplerSettings::new(48_000)
        },
        ResamplerSettings {
            cutoff: 0.49,
            ..ResamplerSettings::new(48_000)
        },
        ResamplerSettings {
            cutoff: 1.01,
            ..ResamplerSettings::new(48_000)
        },
        ResamplerSettings {
            max_table_bytes: 0,
            ..ResamplerSettings::new(48_000)
        },
        ResamplerSettings {
            cutoff: f32::NAN,
            ..ResamplerSettings::new(48_000)
        },
    ] {
        assert!(
            matches!(Resampler::new(bad, MS), Err(MediaError::InvalidConfig(_))),
            "{bad:?}"
        );
    }
    assert!(Resampler::new(ResamplerSettings::new(48_000), Rational::new(0, 1)).is_err());
}

#[test]
fn a_refused_block_comes_back_untouched_and_the_stream_goes_on() {
    let mut resampler = Resampler::new(ResamplerSettings::new(48_000), MS).unwrap();
    let mut out = Vec::new();
    resampler
        .process(tone_block(44_100, 0, 1000, 440.0, 0), &mut out)
        .unwrap();
    let before = out.len();
    // A different rate, and a byte length that does not match the frame count.
    let other_rate = tone_block(32_000, 0, 10, 440.0, 0);
    let mut short = tone_block(44_100, 1000, 10, 440.0, 22);
    short.frames = 11;
    for bad in [other_rate, short] {
        let copy = (
            bad.pts,
            bad.sample_rate,
            bad.frames,
            bad.data.as_slice().to_vec(),
        );
        let (back, err) = resampler.process(bad, &mut out).unwrap_err();
        assert!(matches!(err, MediaError::InvalidConfig(_)), "{err:?}");
        assert_eq!(
            (
                back.pts,
                back.sample_rate,
                back.frames,
                back.data.as_slice().to_vec()
            ),
            copy
        );
        assert_eq!(out.len(), before);
    }
    resampler
        .process(tone_block(44_100, 1000, 1000, 440.0, 23), &mut out)
        .unwrap();
    resampler.flush(&mut out);
    let frames: u32 = out.iter().map(|b| b.frames).sum();
    assert!(frames.abs_diff(2000 * 48_000 / 44_100) <= 1, "{frames}");
}

#[test]
fn reset_starts_a_new_stream() {
    let mut resampler = Resampler::new(ResamplerSettings::new(48_000), MS).unwrap();
    let mut out = Vec::new();
    resampler
        .process(tone_block(44_100, 0, 500, 440.0, 0), &mut out)
        .unwrap();
    resampler.reset();
    out.clear();
    resampler
        .process(tone_block(32_000, 0, 500, 440.0, 900), &mut out)
        .unwrap();
    resampler.flush(&mut out);
    assert_eq!(out.first().map(|b| b.pts), Some(Timestamp::new(900)));
}

#[test]
fn a_first_block_whose_filter_table_is_over_the_limit_comes_back_untouched() {
    let settings = ResamplerSettings {
        max_table_bytes: 100_000,
        ..ResamplerSettings::new(MIN_RATE)
    };
    let mut resampler = Resampler::new(settings, MS).unwrap();
    let mut out = Vec::new();
    // 48 kHz to 1 kHz lengthens the 16-tap half filter 48 times: far over 100 kB.
    let (back, err) = resampler
        .process(tone_block(48_000, 0, 480, 100.0, 0), &mut out)
        .unwrap_err();
    assert!(matches!(err, MediaError::InvalidConfig(_)), "{err:?}");
    assert_eq!(
        back.data.as_slice(),
        tone_block(48_000, 0, 480, 100.0, 0).data.as_slice()
    );
    assert!(out.is_empty());
    // A rate that needs a small table still works.
    resampler
        .process(tone_block(1_000, 0, 100, 10.0, 0), &mut out)
        .unwrap();
}
