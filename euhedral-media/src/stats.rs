//! Plain per-owner driver call timing statistics for hardware video backends.
//!
//! All types in this module are plain value structs with zero atomics and zero locks. Callers
//! read or reset them from the single owner of the decoder or encoder.
//!
//! Thread safety: value types are `Send + Sync` (`Copy`).

use std::time::Duration;

/// Default threshold in nanoseconds (`1 ms`) at or above which a driver call is counted as slow.
pub const DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS: u64 = 1_000_000;

/// Timing summary for one hardware driver call site.
///
/// Accumulates call counts, total nanoseconds, slow-call counts and totals, and the maximum
/// observed call duration using saturating arithmetic.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DriverCallStat {
    /// Total number of recorded calls.
    pub count: u64,
    /// Cumulative elapsed nanoseconds across all recorded calls (saturating).
    pub total_ns: u64,
    /// Number of calls whose elapsed duration met or exceeded the slow threshold.
    pub slow_count: u64,
    /// Cumulative elapsed nanoseconds across slow calls (saturating).
    pub slow_total_ns: u64,
    /// Maximum single-call elapsed nanoseconds observed since construction or the last reset.
    pub max_ns: u64,
}

impl DriverCallStat {
    /// Records one call taking `elapsed_ns` nanoseconds against `slow_threshold_ns`.
    ///
    /// A call is counted as slow when `slow_threshold_ns > 0` and
    /// `elapsed_ns >= slow_threshold_ns`. Setting `slow_threshold_ns` to `0` disables slow-call
    /// counting while still updating `count`, `total_ns`, and `max_ns`.
    #[inline]
    pub fn record(&mut self, elapsed_ns: u64, slow_threshold_ns: u64) {
        self.count = self.count.saturating_add(1);
        self.total_ns = self.total_ns.saturating_add(elapsed_ns);
        if elapsed_ns > self.max_ns {
            self.max_ns = elapsed_ns;
        }
        if slow_threshold_ns > 0 && elapsed_ns >= slow_threshold_ns {
            self.slow_count = self.slow_count.saturating_add(1);
            self.slow_total_ns = self.slow_total_ns.saturating_add(elapsed_ns);
        }
    }

    /// Records one call taking `elapsed` against `slow_threshold_ns`, saturating at `u64::MAX` ns.
    #[inline]
    pub fn record_duration(&mut self, elapsed: Duration, slow_threshold_ns: u64) {
        self.record(duration_to_ns(elapsed), slow_threshold_ns);
    }

    /// Resets all counters to zero.
    #[inline]
    pub fn reset(&mut self) {
        *self = Self::default();
    }

    /// Returns `true` when no calls have been recorded since construction or the last reset.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }
}

/// Converts a [`Duration`] to nanoseconds, saturating at `u64::MAX`.
#[inline]
pub(crate) fn duration_to_ns(elapsed: Duration) -> u64 {
    elapsed.as_nanos().min(u128::from(u64::MAX)) as u64
}

/// Per-call NVDEC driver timing counters collected by `NvdecDecoder`.
///
/// Note that `cuvidParseVideoData` (`parse`) invokes parser callbacks synchronously on the calling
/// thread, so `parse` includes the time spent inside `create`, `reconfigure`, and `decode_submit`
/// callbacks triggered during that parse call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NvdecDriverStats {
    /// `cuvidParseVideoData` calls (outer parse duration, inclusive of synchronous callbacks).
    pub parse: DriverCallStat,
    /// `cuvidDecodePicture` calls invoked from the decode callback.
    pub decode_submit: DriverCallStat,
    /// `cuvidMapVideoFrame64` calls.
    pub map: DriverCallStat,
    /// `cuvidUnmapVideoFrame64` calls.
    pub unmap: DriverCallStat,
    /// `cuvidCreateDecoder` calls.
    pub create: DriverCallStat,
    /// `cuvidReconfigureDecoder` calls.
    pub reconfigure: DriverCallStat,
    /// `cuvidGetDecodeStatus` calls.
    pub query_status: DriverCallStat,
}

impl NvdecDriverStats {
    /// Resets every NVDEC driver call counter to zero.
    #[inline]
    pub fn reset(&mut self) {
        *self = Self::default();
    }

    /// Returns `true` when all counters are empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.parse.is_empty()
            && self.decode_submit.is_empty()
            && self.map.is_empty()
            && self.unmap.is_empty()
            && self.create.is_empty()
            && self.reconfigure.is_empty()
            && self.query_status.is_empty()
    }
}

/// Per-call NVENC driver timing counters collected by `NvencEncoder`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NvencDriverStats {
    /// `nvEncEncodePicture` calls.
    pub encode: DriverCallStat,
    /// `nvEncLockBitstream` calls.
    pub lock_bitstream: DriverCallStat,
    /// `nvEncUnlockBitstream` calls.
    pub unlock_bitstream: DriverCallStat,
    /// `nvEncMapInputResource` calls.
    pub map_input: DriverCallStat,
    /// `nvEncUnmapInputResource` calls.
    pub unmap_input: DriverCallStat,
    /// `nvEncReconfigureEncoder` calls.
    pub reconfigure: DriverCallStat,
}

impl NvencDriverStats {
    /// Resets every NVENC driver call counter to zero.
    #[inline]
    pub fn reset(&mut self) {
        *self = Self::default();
    }

    /// Returns `true` when all counters are empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.encode.is_empty()
            && self.lock_bitstream.is_empty()
            && self.unlock_bitstream.is_empty()
            && self.map_input.is_empty()
            && self.unmap_input.is_empty()
            && self.reconfigure.is_empty()
    }
}
