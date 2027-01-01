use std::collections::HashSet;
use std::mem::forget;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::thread;

use super::*;

const FIRST_CHUNK: u32 = 64;
const LARGEST_CHUNK: u32 = 4096;
const TEST_IGNORED: u64 = u64::MAX;

fn slot_of(user_data: u64) -> u32 {
    user_data as u32
}

impl<T> OpSlab<T> {
    fn new(max: u32) -> Self {
        Self::with_chunks(max, FIRST_CHUNK, LARGEST_CHUNK)
    }

    /// Visits every active (non-idle) operation mutably during exclusive teardown, passing its
    /// packed `(slot, generation)` `user_data` token and payload.
    fn for_each_active_mut(&mut self, mut f: impl FnMut(u64, &mut T)) {
        for (chunk, entry) in self.chunks.iter().enumerate() {
            let base = entry.load(Ordering::Acquire);
            if base.is_null() {
                continue;
            }
            let (start, len) = self.geometry.span(chunk);
            // SAFETY: `&mut self` grants exclusive access to all `len` cells in this chunk.
            let cells = unsafe { from_raw_parts_mut(base, len as usize) };
            for (offset, cell) in cells.iter_mut().enumerate() {
                let word = cell.load();
                if word.state() != State::Idle
                    && let Some(op) = cell.op.get_mut().as_mut()
                {
                    let slot = start + offset as u32;
                    f(pack_user_data(slot, word.generation()), op);
                }
            }
        }
    }
}

#[test]
fn word_state_discriminants_and_fields_round_trip() {
    for (bits, expected) in [
        (0u64, State::Idle),
        (1u64, State::Issuing),
        (2u64, State::InFlight),
        (3u64, State::Busy),
    ] {
        assert_eq!(expected as u8 as u64, bits);
        assert_eq!(State::from_bits(bits), expected);
        let w = Word::idle(0xDEAD_BEEF)
            .with_state(expected)
            .with_piece(0x0123_4567)
            .with_cancelled();
        assert_eq!(w.state(), expected);
        assert!(w.cancelled());
        assert_eq!(w.piece(), 0x0123_4567);
        assert_eq!(w.generation(), 0xDEAD_BEEF);
    }

    // Piece counter wraps cleanly within 25 bits without touching state, flags, or gen.
    let max_piece = Word::issuing(0xABCD_1234)
        .with_piece(PIECE_VALUE_MASK)
        .with_cancelled();
    let wrapped = max_piece.next_piece();
    assert_eq!(wrapped.piece(), 0);
    assert_eq!(wrapped.state(), State::Issuing);
    assert!(wrapped.cancelled());
    assert_eq!(wrapped.generation(), 0xABCD_1234);

    // Packing and unpacking preserve slot and generation and never collide with IGNORED.
    let token = pack_user_data(MAX_OPS - 1, u32::MAX);
    assert_ne!(token, TEST_IGNORED);
    assert_eq!(unpack_user_data(token), (MAX_OPS - 1, u32::MAX));
    assert_eq!(slot_of(token), MAX_OPS - 1);
}

#[test]
fn chunk_geometry_covers_slots_contiguously() {
    for (min_chunk, max_chunk) in [
        (FIRST_CHUNK, LARGEST_CHUNK),
        (1, 1),
        (1, 16),
        (64, 64),
        (256, 1024),
    ] {
        let geom = ChunkGeometry::new(min_chunk, max_chunk);
        let mut expected_start = 0;
        for chunk in 0..12 {
            let (start, len) = geom.span(chunk);
            assert_eq!(start, expected_start);
            assert_eq!(geom.locate(start), (chunk, 0));
            assert_eq!(geom.locate(start + len - 1), (chunk, len as usize - 1));
            expected_start += len;
        }
    }
}

#[test]
fn cancel_needed_drains_respecting_room_and_clears_once() {
    let slab: OpSlab<u32> = OpSlab::with_chunks(16, 4, 8);
    let mut tokens = Vec::new();
    for i in 0..6u32 {
        let slot = slab.alloc().unwrap();
        let (ud, gen_id, piece, ()) = slab.open(slot, i, |_, _| ());
        assert!(!slab.finish_issue(slot, gen_id, piece));
        tokens.push(ud);
    }

    // Mark 4 slots for cancel; slot 1 uses fast-path clear_cancel_needed.
    assert_eq!(slab.request_cancel(tokens[0]), CancelAction::OfferCancel);
    assert_eq!(slab.request_cancel(tokens[1]), CancelAction::OfferCancel);
    assert_eq!(slab.request_cancel(tokens[3]), CancelAction::OfferCancel);
    assert_eq!(slab.request_cancel(tokens[5]), CancelAction::OfferCancel);
    assert!(slab.clear_cancel_needed(tokens[1]));
    assert!(!slab.clear_cancel_needed(tokens[1]));

    // Drain with room for only 2 cancels: stops with `true` leaving the 3rd marked.
    let mut drained = Vec::new();
    let remaining = slab.drain_cancel_needed(&mut drained, |d| d.len() < 2, |d, ud| d.push(ud));
    assert!(remaining);
    assert_eq!(drained, vec![tokens[0], tokens[3]]);

    // Second drain finishes the last pending cancel and returns `false`.
    let remaining = slab.drain_cancel_needed(&mut drained, |_| true, |d, ud| d.push(ud));
    assert!(!remaining);
    assert_eq!(drained, vec![tokens[0], tokens[3], tokens[5]]);

    // Third drain finds nothing.
    let mut extra = 0usize;
    assert!(!slab.drain_cancel_needed(&mut extra, |_| true, |count, _| *count += 1));
    assert_eq!(extra, 0);

    // Complete all slots so chunks free cleanly under Miri.
    for ud in tokens {
        let (s, _, c) = slab.take_busy(ud).unwrap();
        let _ = slab.complete(s, c);
    }
}

#[test]
fn aborted_cancel_sets_flags_without_needing_kernel_cancel() {
    let slab: OpSlab<u32> = OpSlab::new(4);
    let slot = slab.alloc().unwrap();
    let (ud, gen_id, _, ()) = slab.open(slot, 99, |_, _| ());
    slab.mark_aborted_cancel(slot, gen_id);
    // Aborted cancel is already cancelled and needs no kernel AsyncCancel.
    assert_eq!(slab.request_cancel(ud), CancelAction::Nothing);
    assert!(!slab.clear_cancel_needed(ud));
    let mut drained = 0usize;
    assert!(!slab.drain_cancel_needed(&mut drained, |_| true, |count, _| *count += 1));
    assert_eq!(drained, 0);
    let (s, _, c) = slab.take_busy(ud).unwrap();
    assert!(c.is_cancelled());
    assert!(c.is_aborted_cancel());
    assert_eq!(slab.complete(s, c), 99);
}

#[test]
fn alloc_reuse_bumps_generation_and_stale_tokens_are_ignored() {
    let slab: OpSlab<u64> = OpSlab::new(4);
    let slot = slab.alloc().unwrap();
    let (ud1, gen1, piece0, built) = slab.open(slot, 100, |ud, op| (*op, ud));
    assert_eq!(built, (100, ud1));
    assert!(!slab.finish_issue(slot, gen1, piece0));
    assert_eq!(slab.request_cancel(ud1), CancelAction::OfferCancel);
    assert_eq!(
        slab.request_cancel(ud1),
        CancelAction::Nothing,
        "second cancel is idempotent"
    );
    let (taken_slot, taken_gen, cell) = slab.take_busy(ud1).unwrap();
    assert_eq!((taken_slot, taken_gen), (slot, gen1));
    assert!(cell.is_cancelled());
    assert_eq!(slab.complete(taken_slot, cell), 100);

    // Ended operation ignores both cancel and stray completion.
    assert_eq!(slab.request_cancel(ud1), CancelAction::Nothing);
    assert!(slab.take_busy(ud1).is_none());

    // Reusing the same slot bumps generation; stale token still fails.
    let slot2 = slab.alloc().unwrap();
    assert_eq!(slot2, slot);
    let (ud2, gen2, piece2, _) = slab.open(slot2, 200, |_, _| ());
    assert_eq!(gen2, gen1.wrapping_add(1));
    assert!(!slab.finish_issue(slot2, gen2, piece2));
    assert_eq!(slab.request_cancel(ud1), CancelAction::Nothing);
    assert!(slab.take_busy(ud1).is_none());
    let (s, _, c) = slab.take_busy(ud2).unwrap();
    assert_eq!(slab.complete(s, c), 200);
}

#[test]
fn interrupted_links_join_in_either_order_and_ignore_retired_generations() {
    let slab = OpSlab::new(1);
    let slot = slab.alloc().unwrap();
    slab.set_deadline(slot, 123);
    let (token, generation, piece, ()) = slab.open(slot, 42, |_, _| ());
    assert!(!slab.finish_issue(slot, generation, piece));
    assert!(matches!(
        slab.reap_link(token, true),
        LinkState::InFlight(123)
    ));
    let (_, _, cell) = slab.take_busy(token).unwrap();
    assert!(cell.link_reaped());
    assert!(!cell.link_failed());
    let next = cell.begin_resubmit(generation).unwrap();
    assert!(!cell.finish_issue(generation, next));
    let (_, _, cell) = slab.take_busy(token).unwrap();
    assert!(!cell.link_reaped());
    assert!(matches!(
        slab.reap_link(token, false),
        LinkState::Interrupted
    ));
    assert!(cell.link_failed());
    assert_eq!(slab.complete(slot, cell), 42);

    let slot = slab.alloc().unwrap();
    let (new, generation, piece, ()) = slab.open(slot, 43, |_, _| ());
    assert!(!slab.finish_issue(slot, generation, piece));
    assert!(matches!(slab.reap_link(token, false), LinkState::Retired));
    let (_, _, cell) = slab.take_busy(new).unwrap();
    assert!(!cell.link_reaped());
    assert_eq!(slab.complete(slot, cell), 43);
}

#[test]
fn cancel_during_issuing_defers_and_stale_finish_issue_does_not_clobber_next_piece() {
    let slab: OpSlab<u64> = OpSlab::new(8);
    let slot = slab.alloc().unwrap();
    let (ud, generation, piece0, _) = slab.open(slot, 7, |_, _| ());

    // Cancel while Issuing records CANCELLED and defers offering to finish_issue.
    assert_eq!(slab.request_cancel(ud), CancelAction::Deferred);
    assert_eq!(slab.request_cancel(ud), CancelAction::Nothing);
    assert!(
        slab.finish_issue(slot, generation, piece0),
        "finish_issue observes deferred cancel"
    );
    let (s, _, c) = slab.take_busy(ud).unwrap();
    assert!(c.is_cancelled());
    assert_eq!(slab.complete(s, c), 7);

    // Completion arrives before finish_issue (Issuing -> Busy -> resubmit piece 1):
    // the delayed finish_issue(generation, 0) must not advance piece 1 to InFlight.
    let slot = slab.alloc().unwrap();
    let (ud, generation, piece0, _) = slab.open(slot, 9, |_, _| ());
    let (s, g, c) = slab.take_busy(ud).expect("reap may take Issuing slot");
    assert_eq!((s, g), (slot, generation));
    let piece1 = c.begin_resubmit(g).expect("not cancelled");
    assert_eq!(piece1, 1);

    // Stale finish_issue from piece 0 must be a no-op.
    assert!(!slab.finish_issue(slot, generation, piece0));
    // Cancel now sees piece 1 still in Issuing (not prematurely InFlight!).
    assert_eq!(slab.request_cancel(ud), CancelAction::Deferred);
    // Piece 1's own finish_issue observes the deferred cancel and transitions to InFlight.
    assert!(c.finish_issue(generation, piece1));

    let (s, _, c) = slab.take_busy(ud).unwrap();
    assert_eq!(slab.complete(s, c), 9);
}

#[test]
fn cancel_during_busy_prevents_resubmit() {
    let slab: OpSlab<u64> = OpSlab::new(8);
    let slot = slab.alloc().unwrap();
    let (ud, generation, piece0, _) = slab.open(slot, 42, |_, _| ());
    assert!(!slab.finish_issue(slot, generation, piece0));

    let (s, g, c) = slab.take_busy(ud).unwrap();
    // Cancel arrives while Busy.
    assert_eq!(slab.request_cancel(ud), CancelAction::Deferred);
    // Short-piece resubmit refuses and leaves slot Busy for immediate cancellation end.
    assert_eq!(c.begin_resubmit(g), Err(()));
    assert!(c.is_cancelled());
    assert_eq!(slab.complete(s, c), 42);
}

#[test]
fn full_slab_returns_none_until_a_slot_is_completed() {
    let slab: OpSlab<u32> = OpSlab::new(2);
    let s0 = slab.alloc().unwrap();
    let s1 = slab.alloc().unwrap();
    assert_eq!(slab.alloc(), None);

    let (ud0, gen0, p0, _) = slab.open(s0, 10, |_, _| ());
    let (ud1, gen1, p1, _) = slab.open(s1, 20, |_, _| ());
    slab.finish_issue(s0, gen0, p0);
    slab.finish_issue(s1, gen1, p1);

    let (s, _, c) = slab.take_busy(ud0).unwrap();
    assert_eq!(slab.complete(s, c), 10);

    let s2 = slab.alloc().expect("freed slot recycled");
    assert_eq!(s2, s0);
    let (ud2, gen2, p2, _) = slab.open(s2, 30, |_, _| ());
    slab.finish_issue(s2, gen2, p2);

    let (s, _, c) = slab.take_busy(ud1).unwrap();
    assert_eq!(slab.complete(s, c), 20);
    let (s, _, c) = slab.take_busy(ud2).unwrap();
    assert_eq!(slab.complete(s, c), 30);
}

#[test]
fn concurrent_submit_reap_resubmit_and_cancel_linearizes_every_op() {
    struct StopOnDrop<'a>(&'a AtomicBool);
    impl Drop for StopOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    struct SimOp {
        id: usize,
        pieces_left: usize,
    }

    let ops_count = if cfg!(miri) { 24 } else { 400 };
    let slab: OpSlab<SimOp> = OpSlab::new(if cfg!(miri) { 16 } else { 64 });
    let submitted_q: MpmcQueue<u64> = MpmcQueue::with_pool(32, 2);
    let to_cancel_q: MpmcQueue<(usize, u64)> = MpmcQueue::with_pool(32, 2);
    let sub_tx = submitted_q.producer();
    let sub_rx = submitted_q.consumer();
    let cancel_tx = to_cancel_q.producer();
    let cancel_rx = to_cancel_q.consumer();

    let done_reaping = AtomicBool::new(false);
    let abort = AtomicBool::new(false);
    let cancel_offers: Vec<AtomicUsize> = (0..ops_count).map(|_| AtomicUsize::new(0)).collect();

    let completed_ids = thread::scope(|scope| {
        let submitter = scope.spawn(|| {
            let mut abort_guard = Some(StopOnDrop(&abort));
            for (id, cancel_count) in cancel_offers.iter().enumerate() {
                let slot = loop {
                    if abort.load(Ordering::Acquire) {
                        return;
                    }
                    if let Some(slot) = slab.alloc() {
                        break slot;
                    }
                    thread::yield_now();
                };
                let pieces_left = (id % 3) + 1;
                let (ud, generation, piece, _) =
                    slab.open(slot, SimOp { id, pieces_left }, |_, _| ());
                let _ = sub_tx.offer(ud);
                if id % 2 == 0 {
                    let _ = cancel_tx.offer((id, ud));
                }
                if slab.finish_issue(slot, generation, piece) {
                    cancel_count.fetch_add(1, Ordering::Relaxed);
                }
            }
            if let Some(guard) = abort_guard.take() {
                forget(guard);
            }
        });

        let canceller = scope.spawn(|| {
            let mut abort_guard = Some(StopOnDrop(&abort));
            loop {
                if abort.load(Ordering::Acquire) {
                    return;
                }
                if let Some((id, ud)) = cancel_rx.poll() {
                    if slab.request_cancel(ud) == CancelAction::OfferCancel {
                        cancel_offers[id].fetch_add(1, Ordering::Relaxed);
                    }
                    continue;
                }
                if done_reaping.load(Ordering::Acquire) {
                    break;
                }
                thread::yield_now();
            }
            if let Some(guard) = abort_guard.take() {
                forget(guard);
            }
        });

        let reaper = scope.spawn(|| {
            let _stop = StopOnDrop(&done_reaping);
            let mut abort_guard = Some(StopOnDrop(&abort));
            let mut completed = Vec::with_capacity(ops_count);
            while completed.len() < ops_count {
                assert!(
                    !abort.load(Ordering::Acquire),
                    "a peer thread aborted before reaping finished"
                );
                let Some(ud) = sub_rx.poll() else {
                    thread::yield_now();
                    continue;
                };
                let Some((slot, generation, cell)) = slab.take_busy(ud) else {
                    panic!("expected active slot for {ud:#x}");
                };
                // SAFETY: exclusive `Busy` ownership from `take_busy`; closure does not change
                // slot state.
                let (resubmit, op_id) = unsafe {
                    cell.with_op_mut(|op| {
                        op.pieces_left -= 1;
                        (op.pieces_left > 0 && !cell.is_cancelled(), op.id)
                    })
                };
                if resubmit {
                    match cell.begin_resubmit(generation) {
                        Ok(next_piece) => {
                            let _ = sub_tx.offer(ud);
                            if cell.finish_issue(generation, next_piece) {
                                cancel_offers[op_id].fetch_add(1, Ordering::Relaxed);
                            }
                        }
                        Err(()) => {
                            let finished = slab.complete(slot, cell);
                            assert_eq!(finished.id, op_id);
                            completed.push(finished.id);
                        }
                    }
                } else {
                    let finished = slab.complete(slot, cell);
                    assert_eq!(finished.id, op_id);
                    completed.push(finished.id);
                }
            }
            if let Some(guard) = abort_guard.take() {
                forget(guard);
            }
            completed
        });

        let completed = reaper.join().unwrap();
        submitter.join().unwrap();
        canceller.join().unwrap();
        completed
    });

    assert_eq!(completed_ids.len(), ops_count);
    let unique: HashSet<usize> = completed_ids.into_iter().collect();
    assert_eq!(unique.len(), ops_count, "every op completed exactly once");
    for (id, count) in cancel_offers.iter().enumerate() {
        let offers = count.load(Ordering::Relaxed);
        if id % 2 == 0 {
            assert!(
                offers <= 1,
                "cancelled op {id} offered {offers} cancels (expected at most 1)"
            );
        } else {
            assert_eq!(
                offers, 0,
                "uncancelled op {id} unexpectedly offered {offers} cancels"
            );
        }
    }
}

#[test]
fn for_each_active_mut_visits_only_active_slots() {
    let mut slab: OpSlab<usize> = OpSlab::new(8);
    let s0 = slab.alloc().unwrap();
    let s1 = slab.alloc().unwrap();
    let s2 = slab.alloc().unwrap();
    let (u0, g0, p0, ()) = slab.open(s0, 10, |_, _| ());
    let (u1, g1, p1, ()) = slab.open(s1, 20, |_, _| ());
    let (u2, g2, p2, ()) = slab.open(s2, 30, |_, _| ());
    slab.finish_issue(s0, g0, p0);
    slab.finish_issue(s1, g1, p1);
    slab.finish_issue(s2, g2, p2);

    // Complete s1 so it is Idle and must not be visited.
    let (slot, _, cell) = slab.take_busy(u1).unwrap();
    assert_eq!(slab.complete(slot, cell), 20);

    let mut seen = Vec::new();
    slab.for_each_active_mut(|user_data, value| {
        *value += 1;
        seen.push((user_data, *value));
    });
    assert_eq!(seen, vec![(u0, 11), (u2, 31)]);

    // Complete the remaining slots so all chunks are idle on drop under Miri.
    let (slot, _, cell) = slab.take_busy(u0).unwrap();
    assert_eq!(slab.complete(slot, cell), 11);
    let (slot, _, cell) = slab.take_busy(u2).unwrap();
    assert_eq!(slab.complete(slot, cell), 31);
}
