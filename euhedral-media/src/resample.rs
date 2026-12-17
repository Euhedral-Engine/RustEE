//! Sample-rate conversion of [`PcmBlock`] streams by a windowed-sinc filter.
//!
//! A [`Resampler`] holds the filter history of one stream. Blocks must be contiguous and share one rate, channel count
//! and format; the filter has no group delay, so output sample `n` sits at exactly `n / output_rate` seconds after the
//! first input sample and a block's timestamp is derived from the first block's timestamp and the number of samples
//! emitted before it.
//!
//! Thread safety: [`Resampler`] is `Send`, driven by one owner at a time via `&mut self`. [`ResamplerSettings`] is
//! `Send + Sync`.

use std::f64::consts::PI;

use crate::audio::{PcmBlock, SampleFormat};
use crate::error::MediaError;
use crate::pcm::{pack, unpack};
use crate::timebase::{frames_to_ticks, validate_time_base};
use crate::types::{Rational, Timestamp};

/// Lowest and highest sample rate accepted, in hertz.
pub const MIN_RATE: u32 = 1_000;
pub const MAX_RATE: u32 = 768_000;
/// Table rows between two whole-sample positions; the filter is linearly interpolated between rows.
const PHASES: u64 = 256;

/// Settings of a [`Resampler`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ResamplerSettings {
    /// Output sample rate in hertz, in [`MIN_RATE`]..=[`MAX_RATE`].
    pub output_rate: u32,
    /// Filter half-length in input samples when the rate does not fall (it grows in proportion when it does), in
    /// `2..=128`. A longer filter has a narrower transition band and more stop-band attenuation. Default `16`.
    pub filter_half_length: u32,
    /// Cutoff as a fraction of the lower of the two Nyquist frequencies, in `0.5..=1.0`. Default `0.95`.
    pub cutoff: f32,
    /// Largest filter table a stream may build, in bytes, in `1..=1_073_741_824`. The table grows with the ratio of
    /// input to output rate (the filter lengthens in proportion when the rate falls); a first block whose stream
    /// would need more comes back with an error. Default `16_777_216`.
    pub max_table_bytes: u32,
}

impl ResamplerSettings {
    /// Settings for `output_rate` with the default filter.
    pub const fn new(output_rate: u32) -> Self {
        Self {
            output_rate,
            filter_half_length: 16,
            cutoff: 0.95,
            max_table_bytes: 16 * 1024 * 1024,
        }
    }

    /// Checks every field against its range.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] naming the field and its value.
    pub fn validate(&self) -> Result<(), MediaError> {
        check_rate(self.output_rate, "output_rate")?;
        if !(2..=128).contains(&self.filter_half_length) {
            return Err(MediaError::InvalidConfig(format!(
                "resampler filter_half_length must be in 2..=128, got {}",
                self.filter_half_length
            )));
        }
        if !(0.5..=1.0).contains(&self.cutoff) {
            return Err(MediaError::InvalidConfig(format!(
                "resampler cutoff must be in 0.5..=1.0, got {}",
                self.cutoff
            )));
        }
        if !(1..=1 << 30).contains(&self.max_table_bytes) {
            return Err(MediaError::InvalidConfig(format!(
                "resampler max_table_bytes must be in 1..=1073741824, got {}",
                self.max_table_bytes
            )));
        }
        Ok(())
    }

    /// Filter half-length and table size in bytes for a stream arriving at `in_rate`.
    fn table_for(&self, in_rate: u64) -> (usize, u64) {
        let ratio = (in_rate as f64 / f64::from(self.output_rate)).max(1.0);
        let half = (f64::from(self.filter_half_length) * ratio).ceil() as usize;
        (half, (PHASES + 1) * 2 * half as u64 * 4)
    }
}

fn check_rate(rate: u32, what: &str) -> Result<(), MediaError> {
    if !(MIN_RATE..=MAX_RATE).contains(&rate) {
        return Err(MediaError::InvalidConfig(format!(
            "resampler {what} must be in {MIN_RATE}..={MAX_RATE}, got {rate}"
        )));
    }
    Ok(())
}

/// What a stream's first block fixed, and the position in it.
#[derive(Debug)]
struct Stream {
    in_rate: u64,
    out_rate: u64,
    channels: usize,
    format: SampleFormat,
    /// Taps on each side of the interpolation point.
    half: usize,
    /// `(PHASES + 1)` rows of `2 * half` taps, each row summing to one.
    table: Vec<f32>,
    /// Per channel, the input samples from index `base` on.
    history: Vec<Vec<f32>>,
    base: i64,
    in_total: u64,
    out_next: u64,
    anchor: Timestamp,
}

/// Sample-rate converter for one stream of [`PcmBlock`]s.
#[derive(Debug)]
pub struct Resampler {
    settings: ResamplerSettings,
    time_base: Rational,
    stream: Option<Stream>,
}

impl Resampler {
    /// Creates a resampler whose block timestamps count ticks of `time_base` (seconds per tick).
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] for out-of-range settings or an invalid time base.
    pub fn new(settings: ResamplerSettings, time_base: Rational) -> Result<Self, MediaError> {
        settings.validate()?;
        validate_time_base(time_base, "resampler")?;
        Ok(Self {
            settings,
            time_base,
            stream: None,
        })
    }

    /// Drops the filter history: the next block starts a new stream.
    pub fn reset(&mut self) {
        self.stream = None;
    }

    /// Converts `block`, appending the blocks that became complete to `out` (none while the filter still waits for
    /// input). A block at the output rate passes through unchanged. The output has the input's format and channel
    /// count, the output rate, and timestamps of its first sample.
    ///
    /// A block that differs from the stream's first block in rate, channels or format, has a byte length that does
    /// not match its frame count, or has a rate outside [`MIN_RATE`]..=[`MAX_RATE`] comes back untouched with the
    /// error, and nothing is appended.
    pub fn process(
        &mut self,
        block: PcmBlock,
        out: &mut Vec<PcmBlock>,
    ) -> Result<(), (PcmBlock, MediaError)> {
        if let Err(err) = self.check(&block) {
            return Err((block, err));
        }
        if block.sample_rate == self.settings.output_rate {
            out.push(block);
            return Ok(());
        }
        let planar = match unpack(&block) {
            Ok(planar) => planar,
            Err(err) => return Err((block, err)),
        };
        let stream = self
            .stream
            .get_or_insert_with(|| Stream::new(&self.settings, &block));
        let frames = block.frames as usize;
        for (history, channel) in stream
            .history
            .iter_mut()
            .zip(planar.chunks_exact(frames.max(1)))
        {
            history.extend_from_slice(channel);
        }
        stream.in_total += u64::from(block.frames);
        let emitted = stream.run(false);
        self.emit(emitted, out);
        Ok(())
    }

    /// Emits the samples the filter still holds (the tail of the input) and ends the stream; the next block starts a
    /// new one.
    pub fn flush(&mut self, out: &mut Vec<PcmBlock>) {
        let Some(stream) = self.stream.as_mut() else {
            return;
        };
        let emitted = stream.run(true);
        self.emit(emitted, out);
        self.stream = None;
    }

    fn check(&self, block: &PcmBlock) -> Result<(), MediaError> {
        check_rate(block.sample_rate, "input rate")?;
        if block.channels == 0 {
            return Err(MediaError::InvalidConfig(
                "resampler block has 0 channels".into(),
            ));
        }
        let expected =
            usize::from(block.channels) * block.frames as usize * block.format.bytes_per_sample();
        if block.data.len() != expected {
            return Err(MediaError::InvalidConfig(format!(
                "pcm block holds {} bytes, but {} frames of {} channels need {expected}",
                block.data.len(),
                block.frames,
                block.channels
            )));
        }
        if self.stream.is_none() && block.sample_rate != self.settings.output_rate {
            let (_, bytes) = self.settings.table_for(u64::from(block.sample_rate));
            if bytes > u64::from(self.settings.max_table_bytes) {
                return Err(MediaError::InvalidConfig(format!(
                    "resampling {} Hz to {} Hz needs a {bytes}-byte filter table, over max_table_bytes {}",
                    block.sample_rate, self.settings.output_rate, self.settings.max_table_bytes
                )));
            }
        }
        if let Some(stream) = &self.stream
            && (u64::from(block.sample_rate) != stream.in_rate
                || usize::from(block.channels) != stream.channels
                || block.format != stream.format)
        {
            return Err(MediaError::InvalidConfig(format!(
                "resampler stream is {} Hz, {} channels, {:?}; block is {} Hz, {} channels, {:?}",
                stream.in_rate,
                stream.channels,
                stream.format,
                block.sample_rate,
                block.channels,
                block.format
            )));
        }
        Ok(())
    }

    /// Appends `emitted` as a block; its timestamp saturates instead of failing past 2^63 ticks.
    fn emit(&self, emitted: Emitted, out: &mut Vec<PcmBlock>) {
        let Some(stream) = self.stream.as_ref() else {
            return;
        };
        if emitted.frames == 0 {
            return;
        }
        let ticks = frames_to_ticks(
            emitted.first_index,
            self.settings.output_rate,
            self.time_base,
        )
        .unwrap_or(i64::MAX);
        out.push(PcmBlock {
            pts: Timestamp::new(stream.anchor.ticks().saturating_add(ticks)),
            sample_rate: self.settings.output_rate,
            channels: stream.channels as u8,
            frames: emitted.frames as u32,
            format: stream.format,
            data: pack(
                stream.format,
                &emitted.planar,
                stream.channels,
                emitted.frames,
            ),
        });
    }
}

/// Output samples produced by one step: planar like [`unpack`], starting at output index `first_index`.
struct Emitted {
    planar: Vec<f32>,
    frames: usize,
    first_index: u64,
}

impl Stream {
    fn new(settings: &ResamplerSettings, first: &PcmBlock) -> Self {
        let in_rate = u64::from(first.sample_rate);
        let out_rate = u64::from(settings.output_rate);
        let (half, _) = settings.table_for(in_rate);
        let cutoff = f64::from(settings.cutoff) * (out_rate as f64 / in_rate as f64).min(1.0);
        let channels = usize::from(first.channels);
        Self {
            in_rate,
            out_rate,
            channels,
            format: first.format,
            half,
            table: filter_table(half, cutoff),
            history: vec![vec![0.0; half - 1]; channels],
            base: -(half as i64 - 1),
            in_total: 0,
            out_next: 0,
            anchor: first.pts,
        }
    }

    /// Produces every output sample the history allows; with `finish`, the ones up to the end of the input.
    fn run(&mut self, finish: bool) -> Emitted {
        if finish {
            for history in &mut self.history {
                history.resize(history.len() + self.half, 0.0);
            }
        }
        let taps = 2 * self.half;
        let available = self.base + self.history[0].len() as i64;
        let first_index = self.out_next;
        let mut planar_by_channel: Vec<Vec<f32>> = vec![Vec::new(); self.channels];
        loop {
            let position = self.out_next * self.in_rate;
            let centre = (position / self.out_rate) as i64;
            if (finish && centre as u64 >= self.in_total) || centre + self.half as i64 >= available
            {
                break;
            }
            let scaled = (position % self.out_rate) * PHASES;
            let row = (scaled / self.out_rate) as usize;
            let weight = (scaled % self.out_rate) as f32 / self.out_rate as f32;
            let low = &self.table[row * taps..(row + 1) * taps];
            let high = &self.table[(row + 1) * taps..(row + 2) * taps];
            let start = (centre - (self.half as i64 - 1) - self.base) as usize;
            for (history, dst) in self.history.iter().zip(&mut planar_by_channel) {
                let window = &history[start..start + taps];
                let (mut a, mut b) = (0.0f32, 0.0f32);
                for ((x, l), h) in window.iter().zip(low).zip(high) {
                    a += x * l;
                    b += x * h;
                }
                dst.push(a + (b - a) * weight);
            }
            self.out_next += 1;
        }
        let frames = (self.out_next - first_index) as usize;
        let next_centre = (self.out_next * self.in_rate / self.out_rate) as i64;
        let drop = ((next_centre - (self.half as i64 - 1) - self.base).max(0) as usize)
            .min(self.history[0].len());
        for history in &mut self.history {
            history.drain(..drop);
        }
        self.base += drop as i64;
        Emitted {
            planar: planar_by_channel.concat(),
            frames,
            first_index,
        }
    }
}

/// `(PHASES + 1)` rows of `2 * half` windowed-sinc taps, row `r` for an interpolation point `r / PHASES` of a sample
/// past the centre sample; each row sums to one.
fn filter_table(half: usize, cutoff: f64) -> Vec<f32> {
    let taps = 2 * half;
    let mut table = Vec::with_capacity((PHASES as usize + 1) * taps);
    for row in 0..=PHASES {
        let fraction = row as f64 / PHASES as f64;
        let start = table.len();
        for j in 0..taps {
            let t = j as f64 - (half as f64 - 1.0) - fraction;
            let u = t / half as f64;
            let window = if u.abs() >= 1.0 {
                0.0
            } else {
                0.42 + 0.5 * (PI * u).cos() + 0.08 * (2.0 * PI * u).cos()
            };
            let x = PI * cutoff * t;
            let sinc = if x == 0.0 { 1.0 } else { x.sin() / x };
            table.push((cutoff * sinc * window) as f32);
        }
        let sum: f32 = table[start..].iter().sum();
        for tap in &mut table[start..] {
            *tap /= sum;
        }
    }
    table
}

#[cfg(test)]
#[path = "../tests/unit/resample.rs"]
mod tests;
