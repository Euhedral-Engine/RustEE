//! Backend-neutral video decoder trait and plain single-owner [`DecodeSession`].
//!
//! Thread safety: [`VideoDecoder`] and [`DecodeSession`] are `Send` and driven by one owner at a
//! time via `&mut self`, with no internal locks or background threads.

use std::time::Instant;

use euhedral_graph::{Clock, Marker};

use crate::bitstream::OpenGopFilter;
use crate::error::MediaError;
use crate::surface::{SurfaceMemory, VideoSurface, WakeDoorbell};
use crate::types::{EncodedPacket, Timestamp, VideoFormat};

/// One decoded video picture paired with its surface, optional device readiness [`Marker`], and
/// the decoder flush generation active when it was emitted.
#[derive(Debug)]
pub struct DecodedPicture {
    pub pts: Timestamp,
    pub surface: VideoSurface,
    pub ready: Option<Marker>,
    pub flush_generation: u64,
}

impl DecodedPicture {
    /// Returns the caller's packet tag if this output carried one.
    pub fn tag(&self) -> Option<u64> {
        match &self.surface.memory {
            SurfaceMemory::Presentation(buffer) => buffer.tag(),
            _ => None,
        }
    }
}

/// Output event produced by [`VideoDecoder::feed`], [`VideoDecoder::advance`], or
/// [`VideoDecoder::end_of_stream`].
#[derive(Debug)]
pub enum DecodeOutput {
    /// A decoded picture ready for presentation or downstream consumption.
    Picture(DecodedPicture),
    /// A packet or decoded picture with the given PTS was corrupt and skipped.
    Corrupt(Timestamp),
    /// All pictures preceding end-of-stream have been emitted.
    EndOfStream,
    /// Unrecoverable decoder error.
    Failed(MediaError),
}

/// Snapshot of asynchronous work and resource waits currently open inside a [`VideoDecoder`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DecodeWaits {
    /// Instant the oldest unretired decode job was submitted, if any.
    pub decode_submitted_at: Option<Instant>,
    /// `true` when device copies or hardware decode jobs are still in flight.
    pub copies_in_flight: bool,
    /// `true` when the decoder is blocked waiting for a surface slot to become free.
    pub waiting_for_surface_slot: bool,
    /// Accepted packets whose picture (or [`DecodeOutput::Corrupt`]) has not yet come out of
    /// `feed`, `advance`, `try_feed_held` or `end_of_stream`, including pictures a reordering
    /// stream still holds and a packet still being parsed.
    ///
    /// After a flush it counts only the decode jobs still running from before it, and reaches 0
    /// once `advance` retires them. It is 0 once [`DecodeOutput::EndOfStream`] has been emitted or
    /// the device is lost. A packet that carries no picture does not count once parsed. A picture the
    /// stream never shows may count for a short while.
    ///
    /// `feed` refuses with [`MediaError::Busy`] only while this is above 0, and it stays above 0
    /// until [`DecodeOutput::EndOfStream`] comes out after `end_of_stream`, so a caller that keeps
    /// calling `advance` while it is above 0 gets every output. The promise assumes the caller
    /// releases the output surfaces it is given: a caller that holds every output slot stalls
    /// while this is above 0.
    pub pending_decodes: usize,
}

/// Non-blocking readiness snapshot returned by [`VideoDecoder::probe`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DecodeProbe {
    /// `true` when at least one hardware job has completed and can be retired by `advance`.
    pub hardware_ready: bool,
    /// `true` when the decoder currently has queue room to accept another packet.
    pub room: bool,
}

/// Backend-neutral asynchronous video decoder driven by one owner via `&mut self`.
///
/// Refusal contract: if [`feed`](Self::feed) returns `Err((packet, err))` (including
/// [`MediaError::Busy`]), `packet` is returned untouched and no decoder state was consumed for it.
pub trait VideoDecoder: Send {
    fn configure(&mut self, format: &VideoFormat) -> Result<(), MediaError>;

    fn probe(&mut self) -> DecodeProbe;

    /// Submits `packet`; its outputs come out of this call or later ones.
    ///
    /// Refuses with [`MediaError::Busy`] only while [`DecodeWaits::pending_decodes`] is above 0,
    /// so calling `advance` until room opens never stalls while the caller releases its output
    /// surfaces.
    ///
    /// A packet that holds several pictures gives `Picture(pts)` first and then one
    /// `Corrupt(pts)` for each further picture, on every codec: for one packet, `Picture(pts)`
    /// comes out before the `Corrupt(pts)` of each further picture that decoded whole; a further
    /// picture that was itself damaged can come out first, and when the picture that comes out
    /// first is damaged the packet gives no `Picture`. The outputs of different packets can
    /// interleave in display order, and a packet whose only picture is damaged gives
    /// `Corrupt(pts)` with no `Picture`.
    fn feed(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)>;

    /// Submits a packet with a caller-selected tag, independent of its timestamp.
    ///
    /// Unsupported decoders return the packet untouched. Supporting decoders preserve the tag
    /// on the corresponding picture, including when packets share a PTS or outputs reorder.
    fn feed_tagged(
        &mut self,
        packet: EncodedPacket,
        _tag: u64,
        _out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        Err((
            packet,
            MediaError::Unsupported("tagged video decoding".into()),
        ))
    }

    /// Installs a reusable wake callback for asynchronous decoder progress, including errors.
    ///
    /// An asynchronous decoder publishes work before ringing. A newly installed callback also
    /// receives notification if work is already pending. Callbacks must be non-blocking and
    /// must not reenter this decoder. Unsupported decoders return the callback untouched.
    fn set_event_doorbell(
        &mut self,
        doorbell: Option<WakeDoorbell>,
    ) -> Result<(), Option<WakeDoorbell>> {
        Err(doorbell)
    }

    fn end_of_stream(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError>;

    /// Retires finished work into `out`. Outputs may be pushed even when it returns `Err`.
    fn advance(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError>;

    fn waits(&self) -> DecodeWaits;

    /// Returns the number of currently free output surface slots.
    fn available_surface_slots(&self) -> usize;

    /// Returns `true` when at least one output surface slot is currently available.
    #[inline]
    fn has_free_surface_slot(&self) -> bool {
        self.available_surface_slots() > 0
    }

    /// Arms a one-shot wake notification on the decoder's output surface pool.
    #[inline]
    fn arm_slot_wake(&mut self) -> bool {
        false
    }

    fn flush(&mut self);
}

/// Plain single-owner session wrapping a [`VideoDecoder`], [`OpenGopFilter`], and [`Clock`].
///
/// Handles open-GOP leading-picture dropping without violating the refusal contract on
/// [`MediaError::Busy`], and optionally holds a caller-parked packet across [`advance`](Self::advance)
/// calls with zero locks or threads.
#[derive(Debug)]
pub struct DecodeSession<D: VideoDecoder> {
    decoder: D,
    open_gop: OpenGopFilter,
    clock: Clock,
    held: Option<EncodedPacket>,
    flush_generation: u64,
}

impl<D: VideoDecoder> DecodeSession<D> {
    /// Creates a new decode session wrapping `decoder` and `clock`.
    pub fn new(decoder: D, clock: Clock) -> Self {
        Self {
            decoder,
            open_gop: OpenGopFilter::new(),
            clock,
            held: None,
            flush_generation: 0,
        }
    }

    /// Returns the current flush generation, starting at `0` and advancing on each
    /// [`flush`](Self::flush).
    #[inline]
    pub const fn flush_generation(&self) -> u64 {
        self.flush_generation
    }

    #[inline]
    fn stamp_flush_generation(&self, slice: &mut [DecodeOutput]) {
        for item in slice {
            if let DecodeOutput::Picture(pic) = item {
                pic.flush_generation = self.flush_generation;
            }
        }
    }

    /// Configures the underlying decoder, clearing any held packet and resetting the open-GOP
    /// filter only if configuration succeeds.
    pub fn configure(&mut self, format: &VideoFormat) -> Result<(), MediaError> {
        format.validate()?;
        self.decoder.configure(format)?;
        self.held = None;
        self.open_gop.reset();
        Ok(())
    }

    /// Feeds `packet` through the open-GOP filter and into the decoder.
    ///
    /// Refusal contract: if a held packet is still pending or fails, or if the decoder returns
    /// `Err((packet, err))` (such as [`MediaError::Busy`]), `packet` is returned untouched and the
    /// open-GOP filter state is not advanced.
    pub fn feed(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<DecodeOutput>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        let out_start = out.len();
        if self.held.is_some() {
            match self.try_feed_held(out) {
                Ok(true) => {}
                Ok(false) => {
                    self.stamp_flush_generation(&mut out[out_start..]);
                    return Err((packet, MediaError::Busy));
                }
                Err(err) => {
                    self.stamp_flush_generation(&mut out[out_start..]);
                    return Err((packet, err));
                }
            }
        }
        if self.open_gop.would_drop(packet.key, packet.pts) {
            self.stamp_flush_generation(&mut out[out_start..]);
            return Ok(());
        }
        let key = packet.key;
        let pts = packet.pts;
        let res = self.decoder.feed(packet, out);
        self.stamp_flush_generation(&mut out[out_start..]);
        match res {
            Ok(()) => {
                self.open_gop.observe_accepted(key, pts);
                Ok(())
            }
            Err((packet, err)) => Err((packet, err)),
        }
    }

    /// Parks a packet previously refused with [`MediaError::Busy`] so future [`advance`](Self::advance)
    /// calls retry submitting it once room opens.
    ///
    /// Returns `Err(packet)` untouched if a packet is already held.
    pub fn hold_packet(&mut self, packet: EncodedPacket) -> Result<(), EncodedPacket> {
        if self.held.is_some() {
            return Err(packet);
        }
        self.held = Some(packet);
        Ok(())
    }

    /// Returns `true` when a previously refused packet is currently held.
    #[inline]
    pub fn has_held(&self) -> bool {
        self.held.is_some()
    }

    /// Removes and returns the currently held packet, if any.
    #[inline]
    pub fn take_held(&mut self) -> Option<EncodedPacket> {
        self.held.take()
    }

    /// Attempts to feed a currently held packet into the decoder.
    ///
    /// Returns `Ok(true)` if no held packet remains (either none was held or it was accepted or
    /// dropped by open-GOP filtering), `Ok(false)` if the decoder is still [`MediaError::Busy`],
    /// or `Err(err)` on a non-`Busy` decoder error (keeping the packet held).
    pub fn try_feed_held(&mut self, out: &mut Vec<DecodeOutput>) -> Result<bool, MediaError> {
        let Some(packet) = self.held.take() else {
            return Ok(true);
        };
        if self.open_gop.would_drop(packet.key, packet.pts) {
            return Ok(true);
        }
        let key = packet.key;
        let pts = packet.pts;
        let out_start = out.len();
        let res = self.decoder.feed(packet, out);
        self.stamp_flush_generation(&mut out[out_start..]);
        match res {
            Ok(()) => {
                self.open_gop.observe_accepted(key, pts);
                Ok(true)
            }
            Err((packet, MediaError::Busy)) => {
                self.held = Some(packet);
                Ok(false)
            }
            Err((packet, err)) => {
                self.held = Some(packet);
                Err(err)
            }
        }
    }

    /// Signals end-of-stream to the decoder.
    ///
    /// Returns [`MediaError::Busy`] if a held packet has not yet been accepted by the decoder.
    pub fn end_of_stream(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        let out_start = out.len();
        if self.held.is_some() {
            match self.try_feed_held(out) {
                Ok(true) => {}
                Ok(false) => {
                    self.stamp_flush_generation(&mut out[out_start..]);
                    return Err(MediaError::Busy);
                }
                Err(err) => {
                    self.stamp_flush_generation(&mut out[out_start..]);
                    return Err(err);
                }
            }
        }
        let res = self.decoder.end_of_stream(out);
        self.stamp_flush_generation(&mut out[out_start..]);
        res
    }

    /// Advances the decoder to retire completed work and retries any held packet. Outputs may be
    /// pushed even when it returns `Err`.
    pub fn advance(&mut self, out: &mut Vec<DecodeOutput>) -> Result<(), MediaError> {
        let out_start = out.len();
        let res = self.decoder.advance(out);
        self.stamp_flush_generation(&mut out[out_start..]);
        res?;
        if self.held.is_some() {
            let _ = self.try_feed_held(out)?;
        }
        Ok(())
    }

    /// Advances the flush generation, drops any held packet, resets open-GOP filtering, and
    /// flushes the decoder.
    pub fn flush(&mut self) {
        self.flush_generation = self.flush_generation.wrapping_add(1);
        self.held = None;
        self.open_gop.reset();
        self.decoder.flush();
    }

    /// Returns the decoder's current wait snapshot.
    ///
    /// `pending_decodes` is the decoder's count unchanged. Open-GOP leading packets are dropped
    /// before the decoder accepts them, so they never count.
    #[inline]
    pub fn waits(&self) -> DecodeWaits {
        self.decoder.waits()
    }

    /// Probes decoder readiness and queue room.
    #[inline]
    pub fn probe(&mut self) -> DecodeProbe {
        self.decoder.probe()
    }

    /// Returns the number of currently free output surface slots.
    #[inline]
    pub fn available_surface_slots(&self) -> usize {
        self.decoder.available_surface_slots()
    }

    /// Returns `true` when at least one output surface slot is currently available.
    #[inline]
    pub fn has_free_surface_slot(&self) -> bool {
        self.decoder.has_free_surface_slot()
    }

    /// Arms a one-shot wake notification on the underlying decoder's surface pool.
    #[inline]
    pub fn arm_slot_wake(&mut self) -> bool {
        self.decoder.arm_slot_wake()
    }

    /// Returns the current instant from this session's [`Clock`].
    #[inline]
    pub fn now(&self) -> Instant {
        self.clock.now()
    }

    /// Borrows this session's [`Clock`].
    #[inline]
    pub fn clock(&self) -> &Clock {
        &self.clock
    }

    /// Borrows the underlying decoder.
    #[inline]
    pub fn decoder(&self) -> &D {
        &self.decoder
    }

    /// Mutably borrows the underlying decoder.
    #[inline]
    pub fn decoder_mut(&mut self) -> &mut D {
        &mut self.decoder
    }

    /// Borrows the session's [`OpenGopFilter`].
    #[inline]
    pub fn open_gop_filter(&self) -> &OpenGopFilter {
        &self.open_gop
    }
}
