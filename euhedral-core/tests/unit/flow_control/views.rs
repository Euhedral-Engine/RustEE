use super::*;
use std::sync::atomic::AtomicUsize;
use std::thread;

fn registry() -> Arc<UpstreamRegistry> {
    UpstreamRegistry::with_topology(4, euhedral_hardware_utils::util::CpuSet::new())
}

/// A value that counts its drops.
struct Counted(u64, Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.1.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn a_thread_that_reads_without_registering_becomes_a_light_reader_on_its_first_read() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    assert!(!registry.is_reader());
    assert!(registry.with_view(|view| view.get(&cell).is_none()));
    assert!(registry.is_reader(), "the first read registered the thread");
    registry.set_cell(&cell, Some(Arc::new(7)));
    assert_eq!(registry.with_view(|view| view.get(&cell).copied()), Some(7));
    registry.set_cell(&cell, None);
    assert!(registry.with_view(|view| view.get(&cell).is_none()));
    registry.remove_reader();
    assert!(!registry.is_reader());
}

#[test]
#[allow(clippy::disallowed_methods)] // The test's own thread stands for a pusher that exits.
fn a_thread_that_exits_withdraws_its_mailbox() {
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    let cell = Arc::new(registry.cell::<Counted>());
    registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
    {
        let (registry, cell) = (registry.clone(), cell.clone());
        thread::spawn(move || {
            assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
        })
        .join()
        .unwrap();
    }
    registry.set_cell(&cell, None);
    assert_eq!(
        drops.load(Ordering::SeqCst),
        1,
        "the exited thread no longer holds the value"
    );
    assert_eq!(
        registry.views().store.lock().readers.len(),
        0,
        "its mailbox is gone"
    );
}

#[test]
fn a_light_reader_keeps_a_generation_only_for_the_length_of_its_read() {
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    let cell = registry.cell::<Counted>();
    registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
    registry.with_view(|v| {
        assert_eq!(v.get(&cell).map(|c| c.0), Some(1));
        // Replaced during the read: the read keeps what it began with.
        registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        assert_eq!(v.get(&cell).map(|c| c.0), Some(1));
    });
    assert_eq!(
        drops.load(Ordering::SeqCst),
        1,
        "let go when the read ended, with no further read by the thread"
    );
    assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(2));
    registry.set_cell(&cell, None);
    assert_eq!(drops.load(Ordering::SeqCst), 2);
    assert!(registry.with_view(|v| v.get(&cell).is_none()));
}

#[test]
fn a_dropped_cell_gives_its_id_to_the_next_and_the_readers_forget_what_it_held() {
    let registry = registry();
    let first = registry.cell::<u64>();
    registry.set_cell(&first, Some(Arc::new(5)));
    registry.register_reader();
    assert_eq!(registry.with_view(|v| v.get(&first).copied()), Some(5));
    let id = first.id;
    drop(first);
    let second = registry.cell::<u64>();
    assert_eq!(second.id, id, "the id came back");
    assert_eq!(
        registry.with_view(|v| v.get(&second).copied()),
        None,
        "the new cell starts empty, not with the old one's value"
    );
    // Churn: cells made and dropped do not grow the store.
    for _ in 0..1_000 {
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(1)));
    }
    assert!(registry.views().store.lock().slots.values().len() <= 3);
    registry.remove_reader();
}

#[test]
fn a_light_reader_that_stops_reading_is_dropped_when_its_mailbox_backs_up() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    registry.set_cell(&cell, Some(Arc::new(0)));
    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(0));
    assert_eq!(registry.views().store.lock().readers.len(), 1);
    for value in 1..=(LIGHT_BACKLOG + 10) {
        registry.set_cell(&cell, Some(Arc::new(value)));
    }
    assert_eq!(
        registry.views().store.lock().readers.len(),
        0,
        "the writer stopped feeding a reader that never drains"
    );
    // The thread reads again: it registers again and sees the current value.
    assert_eq!(
        registry.with_view(|v| v.get(&cell).copied()),
        Some(LIGHT_BACKLOG + 10)
    );
    assert_eq!(registry.views().store.lock().readers.len(), 1);
    registry.remove_reader();
}

/// A read in progress does not drain, so its view still holds the value of a cell that was dropped; a cell that
/// took the dropped one's id must not be given that value. Run by
/// `a_full_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id` and
/// `a_light_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id`.
fn check_nested_read_of_a_reused_id(full: bool) {
    let registry = registry();
    let old = registry.cell::<u64>();
    registry.set_cell(&old, Some(Arc::new(7)));
    if full {
        registry.register_reader();
    }
    assert_eq!(registry.with_view(|v| v.get(&old).copied()), Some(7));
    registry.with_view(|outer| {
        let prior = outer.get(&old).unwrap();
        let id = old.id;
        drop(old);
        let new = registry.cell::<u64>();
        assert_eq!(new.id, id, "the id was reused");
        registry.set_cell(&new, Some(Arc::new(9)));
        assert_eq!(
            registry.with_view(|nested| nested.get(&new).copied()),
            Some(9),
            "a nested read cannot drain, and must still not see the dead cell's 7"
        );
        assert_eq!(outer.get(&new).copied(), Some(9));
        assert_eq!(*prior, 7);
    });
    registry.remove_reader();
}

#[test]
fn a_full_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id() {
    check_nested_read_of_a_reused_id(true);
}

#[test]
fn a_light_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id() {
    check_nested_read_of_a_reused_id(false);
}

#[test]
fn a_full_reader_keeps_its_cold_borrow_after_reusing_the_slot() {
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    registry.register_reader();
    registry.with_view(|view| {
        let old = registry.cell::<Counted>();
        registry.set_cell(&old, Some(Arc::new(Counted(7, drops.clone()))));
        let prior = view.get(&old).unwrap();
        let id = old.id;
        registry.remove_reader();
        drop(old);
        assert_eq!(drops.load(Ordering::SeqCst), 0);

        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _cache = RestoreColdValues::take(&view.cold);
            panic!("interrupt the cold cache update");
        }));
        assert!(unwind.is_err());
        assert_eq!(drops.load(Ordering::SeqCst), 0);

        let replacement = registry.cell::<u64>();
        assert_eq!(replacement.id, id);
        registry.set_cell(&replacement, Some(Arc::new(9)));
        assert_eq!(view.get(&replacement).copied(), Some(9));
        assert_eq!(prior.0, 7);
    });
    assert_eq!(drops.load(Ordering::SeqCst), 1);
}

#[test]
fn an_outer_light_read_finds_a_value_after_nested_promotion() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    registry.set_cell(&cell, Some(Arc::new(7)));
    registry.with_view(|outer| {
        for _ in 0..PROMOTE_THRESHOLD {
            assert_eq!(
                registry.with_view(|inner| inner.get(&cell).copied()),
                Some(7)
            );
        }
        assert!(matches!(
            registry.local_view_kind(),
            Some((_, ReaderKind::AutoFull))
        ));
        assert_eq!(outer.get(&cell).copied(), Some(7));
    });
}

/// The writer drops a light reader whose mailbox backed up and skips the offers after that; a read that was
/// already under way must still find the current value.
#[test]
fn a_light_read_that_is_evicted_while_it_runs_still_finds_the_current_value() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    registry.set_cell(&cell, Some(Arc::new(0)));
    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(0));
    let seen = registry.with_view(|v| {
        for value in 1..=(LIGHT_BACKLOG + 10) {
            registry.set_cell(&cell, Some(Arc::new(value)));
        }
        v.get(&cell).copied()
    });
    assert_eq!(seen, Some(LIGHT_BACKLOG + 10));
    registry.remove_reader();
}

/// A cell made while a read is in progress is unknown to the view of that read: a nested read of it finds the value
/// under the lock instead of nothing. Run by `a_full_readers_nested_read_of_a_new_cell_finds_its_value` and
/// `a_light_readers_nested_read_of_a_new_cell_finds_its_value`.
fn check_nested_read_of_a_new_cell(full: bool) {
    let registry = registry();
    if full {
        registry.register_reader();
    }
    registry.with_view(|_| {
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(5)));
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(5));
    });
    registry.remove_reader();
}

#[test]
fn a_full_readers_nested_read_of_a_new_cell_finds_its_value() {
    check_nested_read_of_a_new_cell(true);
}

#[test]
fn a_light_readers_nested_read_of_a_new_cell_finds_its_value() {
    check_nested_read_of_a_new_cell(false);
}

#[test]
fn registering_a_light_reader_makes_it_a_full_one() {
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    let cell = registry.cell::<Counted>();
    registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
    assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
    registry.register_reader();
    assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
    registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
    assert_eq!(drops.load(Ordering::SeqCst), 0, "a full reader holds it");
    registry.remove_reader();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    registry.set_cell(&cell, None);
}

#[test]
fn a_reader_sees_a_change_at_its_next_read_and_the_replaced_value_is_dropped_by_the_last_holder() {
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    let cell = registry.cell::<Counted>();
    registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
    registry.register_reader();
    assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));

    registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
    // The store let go of the first; the reader's view still holds it until it drains.
    assert_eq!(drops.load(Ordering::SeqCst), 0);
    assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(2));
    assert_eq!(
        drops.load(Ordering::SeqCst),
        1,
        "dropped by the reader that held it last"
    );

    registry.remove_reader();
    registry.set_cell(&cell, None);
    assert_eq!(drops.load(Ordering::SeqCst), 2);
}

#[test]
fn a_read_in_progress_keeps_its_reference_valid_when_an_update_arrives() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    registry.set_cell(&cell, Some(Arc::new(1)));
    registry.register_reader();
    registry.with_view(|view| {
        let held = view.get(&cell).unwrap();
        registry.set_cell(&cell, Some(Arc::new(2)));
        // A nested read does not drain: `held` stays what it was and `dirty` stays set.
        assert_eq!(
            registry.with_view(|inner| inner.get(&cell).copied()),
            Some(1)
        );
        assert_eq!(
            registry.with_view(|inner| inner.get(&cell).copied()),
            Some(1)
        );
        assert_eq!(*held, 1);
    });
    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(2));
    // A clean read leaves the view drained; a later write wakes it again.
    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(2));
    registry.set_cell(&cell, Some(Arc::new(3)));
    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(3));
    registry.remove_reader();
}

#[test]
fn a_light_reader_handles_more_than_inline_held_cells_and_drops_them() {
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    let count = HELD_INLINE + 4;
    let cells: Vec<_> = (0..count)
        .map(|i| {
            let cell = registry.cell::<Counted>();
            registry.set_cell(&cell, Some(Arc::new(Counted(i as u64, drops.clone()))));
            cell
        })
        .collect();
    registry.with_view(|view| {
        for (i, cell) in cells.iter().enumerate() {
            assert_eq!(view.get(cell).map(|c| c.0), Some(i as u64));
        }
        // Re-reading already-held cells hits both inline and spilled entries.
        for (i, cell) in cells.iter().enumerate() {
            assert_eq!(view.get(cell).map(|c| c.0), Some(i as u64));
        }
        for cell in &cells {
            registry.set_cell(cell, None);
        }
        assert_eq!(drops.load(Ordering::SeqCst), 0);
    });
    assert_eq!(drops.load(Ordering::SeqCst), count);
    registry.remove_reader();
}

#[test]
fn set_cell_if_compares_under_the_lock() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    registry.set_cell(&cell, Some(Arc::new(5)));
    assert!(!registry.set_cell_if(&cell, |held| held == Some(&6), None));
    assert_eq!(registry.cell_value(&cell).as_deref(), Some(&5));
    assert!(registry.set_cell_if(&cell, |held| held == Some(&5), Some(Arc::new(9))));
    assert_eq!(registry.cell_value(&cell).as_deref(), Some(&9));
}

#[test]
#[allow(clippy::disallowed_methods)] // The test's own threads stand for workers and a remapper.
fn readers_see_every_generation_in_order_and_each_is_dropped_once() {
    const READERS: usize = if cfg!(miri) { 2 } else { 6 };
    const GENERATIONS: u64 = if cfg!(miri) { 20 } else { 2_000 };
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    let cell = Arc::new(registry.cell::<Counted>());
    registry.set_cell(&cell, Some(Arc::new(Counted(0, drops.clone()))));
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let readers: Vec<_> = (0..READERS)
        .map(|_| {
            let (registry, cell, stop) = (registry.clone(), cell.clone(), stop.clone());
            thread::spawn(move || {
                registry.register_reader();
                let mut last = 0;
                while !stop.load(Ordering::Acquire) {
                    let now = registry.with_view(|v| v.get(&cell).map(|c| c.0)).unwrap();
                    assert!(
                        now >= last,
                        "a reader never goes back to an older generation"
                    );
                    last = now;
                }
                last
            })
        })
        .collect();
    for generation in 1..=GENERATIONS {
        registry.set_cell(&cell, Some(Arc::new(Counted(generation, drops.clone()))));
    }
    stop.store(true, Ordering::Release);
    for reader in readers {
        reader.join().unwrap();
    }
    registry.set_cell(&cell, None);
    assert_eq!(
        drops.load(Ordering::SeqCst) as u64,
        GENERATIONS + 1,
        "every generation dropped exactly once"
    );
}

#[test]
fn raw_ptr_full_read_handles_type_change_on_reused_cell_id_and_empty_cells() {
    let registry = registry();
    registry.register_reader();
    let first = registry.cell::<u64>();
    assert_eq!(registry.with_view(|v| v.get(&first).copied()), None);
    registry.set_cell(&first, Some(Arc::new(42)));
    assert_eq!(registry.with_view(|v| v.get(&first).copied()), Some(42));
    let reused_id = first.id;
    drop(first);

    let second = registry.cell::<String>();
    assert_eq!(second.id, reused_id);
    assert_eq!(registry.with_view(|v| v.get(&second).cloned()), None);
    registry.set_cell(&second, Some(Arc::new("reused".to_owned())));
    assert_eq!(
        registry.with_view(|v| v.get(&second).cloned()),
        Some("reused".to_owned())
    );
    registry.remove_reader();
}

#[test]
#[allow(clippy::disallowed_methods)] // Spawns a peer thread to test external-pusher promotion and exit reclamation.
fn sustained_external_pusher_promotes_in_place_and_reclaims_on_update_and_exit() {
    let registry = registry();
    let drops = Arc::new(AtomicUsize::new(0));
    let cell = Arc::new(registry.cell::<Counted>());
    registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));

    // Spawned external pusher exceeds PROMOTE_THRESHOLD, promotes to full in place, sees updates,
    // and releases its mailbox and held generation on thread exit.
    {
        let (registry, cell) = (registry.clone(), cell.clone());
        thread::spawn(move || {
            for _ in 0..=(PROMOTE_THRESHOLD + 4) {
                assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
            }
            let readers = registry.views().store.lock();
            assert_eq!(readers.readers.len(), 1);
            assert!(
                readers.readers[0].kind == ReaderKind::AutoFull,
                "sustained external pusher promoted in place to auto-full reader"
            );
        })
        .join()
        .unwrap();
    }
    assert_eq!(registry.views().store.lock().readers.len(), 0);
    registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
    assert_eq!(drops.load(Ordering::SeqCst), 1);

    // Same-thread promoted reader reclaims immediately when this thread updates the cell.
    for _ in 0..=(PROMOTE_THRESHOLD + 4) {
        assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(2));
    }
    registry.set_cell(&cell, None);
    assert_eq!(
        drops.load(Ordering::SeqCst),
        2,
        "same-thread update drains auto-promoted reader immediately"
    );
    registry.remove_reader();
    assert_eq!(registry.views().store.lock().readers.len(), 0);
}

#[test]
fn remove_reader_inside_with_view_clears_fast_view_on_exit() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    registry.set_cell(&cell, Some(Arc::new(99)));
    registry.register_reader();
    // Prime FAST_VIEW.
    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(99));
    registry.with_view(|v| {
        let held = v.get(&cell).unwrap();
        registry.remove_reader();
        assert_eq!(*held, 99);
    });
    assert!(!registry.is_reader());
    assert_eq!(registry.views().store.lock().readers.len(), 0);
}

#[test]
fn cross_registry_view_get_returns_none_without_type_confusion() {
    let reg_a = registry();
    let reg_b = registry();
    let cell_a = reg_a.cell::<u64>();
    let cell_b = reg_b.cell::<String>();
    reg_a.set_cell(&cell_a, Some(Arc::new(0xdead_beef_u64)));
    reg_b.set_cell(&cell_b, Some(Arc::new("hello".to_owned())));

    reg_a.register_reader();
    assert_eq!(
        reg_a.with_view(|v| v.get(&cell_a).copied()),
        Some(0xdead_beef_u64)
    );
    assert_eq!(reg_a.with_view(|v| v.get(&cell_b).cloned()), None);
    reg_a.remove_reader();

    // Also check from a light reader on reg_a.
    assert_eq!(reg_a.with_view(|v| v.get(&cell_b).cloned()), None);
    reg_a.remove_reader();
}

#[test]
#[should_panic(expected = "cell does not belong to this registry")]
fn set_cell_panics_on_foreign_registry_cell() {
    let reg_a = registry();
    let reg_b = registry();
    let cell_b = reg_b.cell::<u64>();
    reg_a.set_cell(&cell_b, Some(Arc::new(1)));
}

#[test]
#[allow(clippy::disallowed_methods)] // Spawns a peer thread to test idle AutoFull eviction.
fn idle_auto_full_reader_is_evicted_on_mailbox_backlog_and_recovers() {
    let registry = registry();
    let cell = Arc::new(registry.cell::<u64>());
    registry.set_cell(&cell, Some(Arc::new(0)));

    let (promoted_tx, promoted_rx) = std::sync::mpsc::channel::<()>();
    let (resume_tx, resume_rx) = std::sync::mpsc::channel::<()>();
    let reader_thread = {
        let (registry, cell) = (registry.clone(), cell.clone());
        thread::spawn(move || {
            for _ in 0..=(PROMOTE_THRESHOLD + 4) {
                assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(0));
            }
            promoted_tx.send(()).unwrap();
            resume_rx.recv().unwrap();
            // After eviction while idle, the next read recovers cleanly with the latest value.
            assert_eq!(
                registry.with_view(|v| v.get(&cell).copied()),
                Some(LIGHT_BACKLOG + 10)
            );
        })
    };

    promoted_rx.recv().unwrap();
    assert_eq!(registry.views().store.lock().readers.len(), 1);
    for value in 1..=(LIGHT_BACKLOG + 10) {
        registry.set_cell(&cell, Some(Arc::new(value)));
    }
    assert_eq!(
        registry.views().store.lock().readers.len(),
        0,
        "idle AutoFull reader is evicted once its mailbox exceeds LIGHT_BACKLOG"
    );
    resume_tx.send(()).unwrap();
    reader_thread.join().unwrap();
    assert_eq!(registry.views().store.lock().readers.len(), 0);
}

#[test]
fn nested_with_view_after_remove_reader_does_not_hit_stale_fast_view() {
    let registry = registry();
    let cell = registry.cell::<u64>();
    registry.set_cell(&cell, Some(Arc::new(10)));
    registry.register_reader();
    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(10));

    registry.with_view(|outer| {
        let held = outer.get(&cell).unwrap();
        registry.remove_reader();
        registry.set_cell(&cell, Some(Arc::new(20)));
        // Nested read must not hit the stale FAST_VIEW holding 10; it re-registers and sees 20.
        assert_eq!(
            registry.with_view(|inner| inner.get(&cell).copied()),
            Some(20)
        );
        assert_eq!(*held, 10);
    });
    registry.remove_reader();
}
