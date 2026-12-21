use super::*;
use std::collections::HashSet;

impl<T> SlotCell<T> {
    /// The holder of a `Busy` slot issues its next piece: a new generation in `state`. Not if it
    /// was asked to end meanwhile: that is the reason, and the slot stays as it was.
    fn reissue(&self, state: State) -> Result<u32, End> {
        loop {
            let seen = self.load();
            debug_assert_eq!(seen.state(), State::Busy);
            if let Some(why) = seen.end() {
                return Err(why);
            }
            let new = seen.next_generation().with_state(state);
            if self.swap(seen, new) {
                return Ok(new.generation());
            }
        }
    }
}

impl<T> Slab<T> {
    /// Counts a slot as made without making its chunk, as a thread that was paused between the
    /// two does.
    pub(in crate::win) fn reserve_without_chunk(&self) {
        self.made.fetch_add(1, Ordering::AcqRel);
    }

    /// Same as [`Self::slot_at`], also returning `(probes, indexed_chunks)` for complexity tests.
    fn slot_at_counted(&self, address: usize) -> (Option<u32>, usize, usize) {
        let node = self.index.load(Ordering::Acquire);
        if node.is_null() {
            return (None, 0, 0);
        }
        // SAFETY: `node` was published via `Box::into_raw`, is immutable after publication, and
        // is freed only in `Slab::drop`.
        let ranges = unsafe { &(*node).ranges };
        let (slot, probes) = lookup_range(ranges, address, size_of::<SlotCell<T>>());
        (slot, probes, ranges.len())
    }

    /// Returns a copy of the currently published sorted chunk spans for unit tests.
    fn published_ranges(&self) -> Vec<ChunkRange> {
        let node = self.index.load(Ordering::Acquire);
        if node.is_null() {
            return Vec::new();
        }
        // SAFETY: `node` was published via `Box::into_raw`, is immutable after publication, and
        // is freed only in `Slab::drop`.
        unsafe { (*node).ranges.to_vec() }
    }
}

type Rec = Option<u32>;

#[test]
fn slabs_chunks_are_laid_end_to_end() {
    let mut next = 0;
    for chunk in 0..12 {
        let (start, len) = chunk_span(chunk);
        assert_eq!(start, next);
        assert_eq!(locate(start), (chunk, 0));
        assert_eq!(locate(start + len - 1), (chunk, len as usize - 1));
        next = start + len;
    }
}

#[test]
fn the_word_keeps_each_field_apart() {
    let slab: Slab<Rec> = Slab::new(100);
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    let generation = cell.open(State::Issuing, RouteTag::Ring, 200, true, 9);
    let word = cell.load();
    assert_eq!(word.generation(), generation);
    assert_eq!(
        (word.state(), word.route(), word.ring(), word.cancellable()),
        (State::Issuing, RouteTag::Ring, 200, true)
    );
    assert_eq!((word.end(), word.pinned()), (None, false));
    assert_eq!(cell.serial(), 9);
}

#[test]
fn a_slot_is_reused_with_a_new_generation_and_an_id_that_ended_asks_nothing() {
    let slab: Slab<Rec> = Slab::new(100);
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    let first = cell.open(State::Issuing, RouteTag::Port, 0, true, 1);
    cell.arm(State::Busy);
    cell.release();
    slab.free(slot);
    assert_eq!(cell.ask_to_end(1, End::Cancelled), Asked::Nothing);
    let again = slab.alloc().unwrap();
    assert_eq!(again, slot);
    let second = cell.open(State::Issuing, RouteTag::Port, 0, true, 2);
    assert_eq!(second, first.wrapping_add(1));
    assert_eq!(
        cell.ask_to_end(1, End::Cancelled),
        Asked::Nothing,
        "an old serial"
    );
    assert_eq!(cell.ask_to_end(2, End::Cancelled), Asked::Recorded);
    assert_eq!(
        cell.ask_to_end(2, End::TimedOut),
        Asked::Nothing,
        "the first reason stays"
    );
    assert_eq!(cell.load().end(), Some(End::Cancelled));
}

#[test]
fn a_cancel_of_a_call_in_flight_pins_the_slot_until_it_is_made() {
    let slab: Slab<Rec> = Slab::new(100);
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    cell.open(State::Issuing, RouteTag::Port, 0, true, 5);
    assert!(!cell.arm(State::InFlight));
    assert_eq!(cell.ask_to_end(5, End::Cancelled), Asked::Cancel);
    let taken = cell.take(|word| if word.pinned() { Err(()) } else { Ok(()) });
    assert_eq!(taken, Err(()), "a pinned slot is left for the next poll");
    cell.unpin();
    let taken = cell.take(|word| if word.pinned() { Err(()) } else { Ok(()) });
    assert_eq!(taken.unwrap().end(), Some(End::Cancelled));
    assert_eq!(cell.load().state(), State::Busy);
    assert_eq!(cell.reissue(State::Issuing), Err(End::Cancelled));
}

#[test]
fn an_operation_asked_to_end_while_issuing_has_its_call_cancelled_when_armed() {
    let slab: Slab<Rec> = Slab::new(100);
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    cell.open(State::Issuing, RouteTag::Port, 0, true, 5);
    assert_eq!(cell.ask_to_end(5, End::TimedOut), Asked::Recorded);
    assert!(cell.arm(State::InFlight));
    assert!(cell.load().pinned());
    cell.unpin();
    assert!(!cell.load().pinned());
}

#[test]
fn an_address_maps_to_its_slot_and_a_stranger_to_none() {
    let slab: Slab<Rec> = Slab::new(10_000);
    let slots: Vec<u32> = (0..200).map(|_| slab.alloc().unwrap()).collect();
    for &slot in &slots {
        let cell = slab.cell(slot).unwrap();
        assert_eq!(slab.slot_at(cell.rec() as usize), Some(slot));
        assert_eq!(slab.slot_at(cell.rec() as usize + 1), None);
    }
    assert_eq!(slab.slot_at(8), None);
    let stranger = 5u32;
    assert_eq!(slab.slot_at(&raw const stranger as usize), None);
}

#[test]
fn slots_given_out_from_many_threads_are_each_held_once() {
    let slab: Slab<Rec> = Slab::new(10_000);
    let rounds = if cfg!(miri) { 20 } else { 300 };
    let got: Vec<Vec<u32>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..4)
            .map(|_| {
                scope.spawn(|| {
                    let mut mine = Vec::new();
                    for _ in 0..rounds {
                        let slot = slab.alloc().unwrap();
                        let cell = slab.cell(slot).unwrap();
                        cell.open(State::Issuing, RouteTag::Pool, 0, false, 1);
                        mine.push(slot);
                    }
                    mine
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let all: HashSet<u32> = got.iter().flatten().copied().collect();
    assert_eq!(all.len(), 4 * rounds, "no slot went to two threads");
    for slot in all {
        let cell = slab.cell(slot).unwrap();
        cell.arm(State::Busy);
        cell.release();
    }
}

#[test]
fn a_slot_asked_to_end_while_issuing_stays_pinned_after_its_arm_until_the_arm_callers_unpin() {
    let slab: Slab<Rec> = Slab::new(10);
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    cell.open(State::Issuing, RouteTag::Port, 0, true, 1);
    // The cancel comes while the call is being made: recorded, no pin.
    assert_eq!(cell.ask_to_end(1, End::Cancelled), Asked::Recorded);
    assert!(!cell.load().pinned());
    // The call goes in flight: the arm pins, and only its caller's unpin lets the slot go
    // (no canceller is left to clear it).
    assert!(cell.arm(State::InFlight));
    assert!(cell.load().pinned());
    assert!(
        cell.take(|word| if word.pinned() { Err(()) } else { Ok(()) })
            .is_err()
    );
    // A second ask finds the reason recorded already and pins nothing more.
    assert_eq!(cell.ask_to_end(1, End::TimedOut), Asked::Nothing);
    cell.unpin();
    let word = cell.take(|word| if word.pinned() { Err(()) } else { Ok(()) });
    assert_eq!(word.unwrap().end(), Some(End::Cancelled));
    cell.release();
    assert!(!cell.load().pinned());
}

#[test]
fn a_cancel_racing_the_end_of_the_operation_never_pins_the_next_one() {
    let slab: Slab<Rec> = Slab::new(100);
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    let rounds = if cfg!(miri) { 10 } else { 200 };
    // Set when the canceller ends, even by a failed assertion: the poller's side then stops
    // waiting for an unpin that will not come.
    let gone = std::sync::atomic::AtomicBool::new(false);
    struct Gone<'a>(&'a std::sync::atomic::AtomicBool);
    impl Drop for Gone<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }
    std::thread::scope(|scope| {
        let canceller = scope.spawn(|| {
            let _gone = Gone(&gone);
            let mut pinned = Vec::new();
            for serial in 1..=rounds {
                if cell.ask_to_end(serial, End::Cancelled) == Asked::Cancel {
                    // The slot is pinned, so it is still this operation's.
                    assert_eq!(cell.serial(), serial);
                    assert!(cell.load().pinned());
                    cell.unpin();
                    pinned.push(serial);
                }
            }
            pinned
        });
        for serial in 1..=rounds {
            cell.open(State::Issuing, RouteTag::Port, 0, true, serial);
            // Asked to end while issuing, the arm pins the slot and its caller cancels, then
            // unpins: the contract of `arm`.
            if cell.arm(State::InFlight) {
                assert!(cell.load().pinned());
                cell.unpin();
            }
            // The poller's side: a pinned slot is left, and taken once it is not.
            while cell
                .take(|word| if word.pinned() { Err(()) } else { Ok(()) })
                .is_err()
            {
                if gone.load(Ordering::Acquire) {
                    // The canceller failed or ended with the slot pinned.
                    assert!(!cell.load().pinned(), "a pin was left behind");
                }
            }
            cell.release();
        }
        canceller.join().unwrap();
    });
}

#[test]
fn slot_at_finds_boundaries_and_rejects_invalid_addresses_across_many_chunks() {
    let target_chunks: usize = if cfg!(miri) { 5 } else { 12 };
    let (last_start, _) = chunk_span(target_chunks - 1);
    let total_slots = last_start + 1;
    let slab: Slab<Rec> = Slab::new(total_slots + 64);

    // Empty slab returns None for any address.
    assert_eq!(slab.slot_at(0), None);
    assert_eq!(slab.slot_at(usize::MAX), None);

    for expected in 0..total_slots {
        assert_eq!(slab.alloc(), Some(expected));
    }

    let size = size_of::<SlotCell<Rec>>();
    let max_probes = target_chunks.ilog2() as usize + 1;
    let ranges = slab.published_ranges();
    assert_eq!(ranges.len(), target_chunks);
    for pair in ranges.windows(2) {
        assert!(pair[0].base < pair[0].end);
        assert!(pair[0].end <= pair[1].base);
    }

    // First, middle, and last slot of every installed chunk resolve with logarithmic probes,
    // while misaligned offsets inside each cell return None.
    for chunk in 0..target_chunks {
        let (start, len) = chunk_span(chunk);
        let last_in_chunk = (start + len - 1).min(total_slots - 1);
        let mid = start + (last_in_chunk - start) / 2;
        for slot in [start, mid, last_in_chunk] {
            let addr = slab.cell(slot).unwrap().rec() as usize;
            let (found, probes, indexed) = slab.slot_at_counted(addr);
            assert_eq!(found, Some(slot));
            assert_eq!(indexed, target_chunks);
            assert!(probes <= max_probes, "probes={probes} > {max_probes}");
            assert_eq!(slab.slot_at(addr + 1), None);
            assert_eq!(slab.slot_at(addr + size - 1), None);
        }
    }

    // Out-of-range addresses and any gaps between chunks return None in logarithmic probes.
    let mut misses = vec![0usize, usize::MAX];
    if ranges[0].base > 0 {
        misses.push(ranges[0].base - 1);
    }
    misses.push(ranges[ranges.len() - 1].end);
    for pair in ranges.windows(2) {
        if pair[0].end < pair[1].base {
            misses.push(pair[0].end);
            misses.push(pair[1].base - 1);
        }
    }
    for addr in misses {
        let (found, probes, _) = slab.slot_at_counted(addr);
        assert_eq!(found, None, "unexpected match for {addr:#x}");
        assert!(probes <= max_probes, "probes={probes} > {max_probes}");
    }
}

#[test]
fn lookup_range_searches_logarithmically_across_256_chunks() {
    let size = size_of::<SlotCell<Rec>>();
    let chunk_count = 256usize;
    let max_probes = chunk_count.ilog2() as usize + 1;
    let mut ranges = Vec::with_capacity(chunk_count);
    let mut next_addr = 0x10_000usize;
    for chunk in 0..chunk_count {
        let (start, len) = chunk_span(chunk);
        let base = next_addr;
        let end = base + size * len as usize;
        ranges.push(ChunkRange { base, end, start });
        // Deliberate gap between every pair of chunks.
        next_addr = end + size * 3;
    }

    for (i, range) in ranges.iter().enumerate() {
        let (_, len) = chunk_span(i);
        let offsets = [0usize, len as usize / 2, len as usize - 1];
        for off in offsets {
            let addr = range.base + off * size;
            let (found, probes) = lookup_range(&ranges, addr, size);
            assert_eq!(found, Some(range.start + off as u32));
            assert!(
                probes <= max_probes,
                "chunk {i}: probes={probes} > {max_probes}"
            );
            assert_eq!(lookup_range(&ranges, addr + 1, size).0, None);
            assert_eq!(lookup_range(&ranges, addr + size - 1, size).0, None);
        }
        // Gap immediately after each chunk.
        let (miss_end, probes_end) = lookup_range(&ranges, range.end, size);
        assert_eq!(miss_end, None);
        assert!(probes_end <= max_probes);
        let (miss_gap, probes_gap) = lookup_range(&ranges, range.end + size, size);
        assert_eq!(miss_gap, None);
        assert!(probes_gap <= max_probes);
    }

    for miss in [
        0usize,
        ranges[0].base - 1,
        ranges[chunk_count - 1].end,
        usize::MAX,
    ] {
        let (found, probes) = lookup_range(&ranges, miss, size);
        assert_eq!(found, None);
        assert!(probes <= max_probes);
    }
}

#[test]
fn concurrent_alloc_and_slot_at_across_chunks_is_linearizable() {
    use euhedral_data_structures::queues::MpscQueue;

    let producers = 3usize;
    let rounds = if cfg!(miri) { 40usize } else { 400usize };
    let total = producers * rounds;
    let slab: Slab<Rec> = Slab::new(total as u32 + 64);
    let queue: MpscQueue<(u32, usize)> = MpscQueue::with_pool(128, 2);
    let aborted = AtomicBool::new(false);
    struct AbortOnDrop<'a>(&'a AtomicBool, bool);
    impl Drop for AbortOnDrop<'_> {
        fn drop(&mut self) {
            if self.1 {
                self.0.store(true, Ordering::Release);
            }
        }
    }

    std::thread::scope(|scope| {
        let slab = &slab;
        let aborted = &aborted;
        let Some(mut consumer) = queue.try_consumer() else {
            panic!("expected the test consumer to be available");
        };
        let reader = scope.spawn(move || {
            let mut seen = HashSet::with_capacity(total);
            let stranger = 7u32;
            let stranger_addr = &raw const stranger as usize;
            while seen.len() < total {
                if let Some((slot, addr)) = consumer.poll() {
                    assert_eq!(slab.slot_at(addr), Some(slot));
                    assert_eq!(slab.slot_at(addr + 1), None);
                    assert_eq!(slab.slot_at(stranger_addr), None);
                    assert!(seen.insert(slot), "duplicate slot {slot}");
                } else if aborted.load(Ordering::Acquire) {
                    panic!("producer aborted after {} of {total} slots", seen.len());
                } else {
                    #[cfg(miri)]
                    #[allow(
                        clippy::disallowed_methods,
                        reason = "yields to Miri scheduler while waiting for producer threads in unit test"
                    )]
                    std::thread::yield_now();
                }
            }
            seen
        });

        let handles: Vec<_> = (0..producers)
            .map(|_| {
                let tx = queue.producer();
                scope.spawn(move || {
                    let mut guard = AbortOnDrop(aborted, true);
                    for _ in 0..rounds {
                        let slot = slab.alloc().unwrap();
                        let addr = slab.cell(slot).unwrap().rec() as usize;
                        assert_eq!(slab.slot_at(addr), Some(slot));
                        tx.offer((slot, addr))
                            .expect("unbounded queue accepts item");
                    }
                    guard.1 = false;
                })
            })
            .collect();

        for h in handles {
            h.join().unwrap();
        }
        let seen = reader.join().unwrap();
        assert_eq!(seen.len(), total);
    });
}

#[test]
fn record_arrived_bridges_issuing_and_pin_in_one_word() {
    let slab: Slab<Rec> = Slab::new(64);
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();

    // Arriving while Issuing sets ARRIVED and survives arm(InFlight).
    cell.open(State::Issuing, RouteTag::Port, 0, true, 1);
    assert_eq!(cell.record_arrived(42), RecordArrived::Recorded);
    assert!(cell.load().arrived());
    assert_eq!(cell.record_arrived(99), RecordArrived::AlreadySet);
    assert!(!cell.arm(State::InFlight));
    assert!(cell.load().arrived());
    let (word, bytes) = cell
        .take_arrived(|w, b| {
            assert_eq!(b, 42);
            if w.state() == State::InFlight && w.arrived() && !w.pinned() {
                Ok(())
            } else {
                Err(())
            }
        })
        .unwrap();
    assert_eq!(bytes, 42);
    assert!(word.arrived());
    assert_eq!(cell.load().state(), State::Busy);
    assert!(!cell.load().arrived());
    cell.release();
    slab.free(slot);

    // Arriving while PIN is set waits until unpin(), then take_arrived succeeds.
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    cell.open(State::Issuing, RouteTag::Port, 0, true, 2);
    assert!(!cell.arm(State::InFlight));
    assert_eq!(cell.ask_to_end(2, End::Cancelled), Asked::Cancel);
    assert_eq!(cell.record_arrived(17), RecordArrived::Recorded);
    assert!(cell.load().pinned());
    assert!(cell.load().arrived());
    assert_eq!(
        cell.take_arrived(|w, _| if w.pinned() { Err(()) } else { Ok(()) }),
        Err(())
    );
    cell.unpin();
    let (_, bytes) = cell
        .take_arrived(|w, _| {
            if w.state() == State::InFlight && w.arrived() && !w.pinned() {
                Ok(())
            } else {
                Err(())
            }
        })
        .unwrap();
    assert_eq!(bytes, 17);
    cell.release();
    slab.free(slot);

    // abort_issuing clears ARRIVED and reports whether a packet had already arrived.
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    cell.open(State::Issuing, RouteTag::Port, 0, false, 3);
    assert_eq!(cell.record_arrived(5), RecordArrived::Recorded);
    assert!(cell.abort_issuing());
    assert_eq!(cell.load().state(), State::Busy);
    assert!(!cell.load().arrived());
    cell.release();
    slab.free(slot);

    // clear_arrived rejects a stale deferred packet while leaving InFlight intact.
    let slot = slab.alloc().unwrap();
    let cell = slab.cell(slot).unwrap();
    cell.open(State::Issuing, RouteTag::Port, 0, false, 4);
    assert_eq!(cell.record_arrived(0), RecordArrived::Recorded);
    assert!(!cell.arm(State::InFlight));
    assert!(cell.clear_arrived());
    assert!(!cell.clear_arrived());
    assert_eq!(cell.load().state(), State::InFlight);
    assert!(!cell.load().arrived());
    assert_eq!(cell.record_arrived(12), RecordArrived::ReadyNow);
    cell.arm(State::Busy);
    cell.release();
    slab.free(slot);
}
