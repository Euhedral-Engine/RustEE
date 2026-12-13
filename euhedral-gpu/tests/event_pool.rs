use euhedral_gpu::event_pool::{
    EventPin as ModEventPin, EventPool as ModEventPool, EventQuery as ModEventQuery,
    SlotReservation as ModSlotReservation,
};
use euhedral_gpu::{EventPin, EventPool, EventQuery, GpuError, SlotReservation};

fn assert_send_sync<T: Send + Sync>() {}

#[test]
fn reserve_record_scan_and_reclaim_lifecycle() {
    let pool = EventPool::new(3).unwrap();
    assert_eq!(pool.capacity(), 3);
    assert_eq!((pool.issued(), pool.done()), (0, 0));

    let r1: SlotReservation<'_> = pool.reserve(|| {}).unwrap();
    let s1 = r1.slot();
    let seq1 = r1
        .record(|slot| {
            assert_eq!(slot, s1);
            Ok(())
        })
        .unwrap();
    assert_eq!(seq1, 1);

    let r2 = pool.reserve(|| {}).unwrap();
    let s2 = r2.slot();
    assert_ne!(s1, s2);
    let seq2 = r2.record(|_| Ok(())).unwrap();
    assert_eq!(seq2, 2);

    assert_eq!((pool.issued(), pool.done()), (2, 0));

    // Pending stops scan cleanly; Done advances in order.
    let mut queried = Vec::new();
    assert_eq!(
        pool.scan(|slot| {
            queried.push(slot);
            if slot == s1 {
                EventQuery::Done
            } else {
                EventQuery::Pending
            }
        }),
        None
    );
    assert_eq!(queried, [s1, s2]);
    assert_eq!(pool.done(), 1);

    assert_eq!(pool.scan(|_| EventQuery::Failed(77)), Some(77));
    assert_eq!(pool.done(), 1);

    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert_eq!(pool.done(), 2);
}

#[test]
fn cancel_drop_and_record_error_leave_no_sequence_gaps() {
    let pool = EventPool::new(1).unwrap();

    // Dropped reservation returns slot without allocating a sequence.
    drop(pool.reserve(|| {}).unwrap());
    // Cancelled reservation returns slot without allocating a sequence.
    pool.reserve(|| {}).unwrap().cancel();
    // Failed record closure returns slot without allocating a sequence.
    let err = pool
        .reserve(|| {})
        .unwrap()
        .record(|_| Err(GpuError::Invalid("driver error".into())))
        .unwrap_err();
    assert!(matches!(err, GpuError::Invalid(_)));
    assert_eq!(pool.issued(), 0);

    // First successful record gets sequence 1.
    assert_eq!(pool.reserve(|| {}).unwrap().record(|_| Ok(())).unwrap(), 1);
}

#[test]
fn pin_protects_slot_across_scan_while_other_slots_progress() {
    let pool = EventPool::new(2).unwrap();
    let s1 = {
        let r = pool.reserve(|| {}).unwrap();
        let s = r.slot();
        assert_eq!(r.record(|_| Ok(())).unwrap(), 1);
        s
    };
    let s2 = {
        let r = pool.reserve(|| {}).unwrap();
        let s = r.slot();
        assert_eq!(r.record(|_| Ok(())).unwrap(), 2);
        s
    };

    let pin: EventPin<'_> = pool.pin(1).expect("sequence 1 is live");
    assert_eq!(pin.slot(), s1);

    // Scan advances done past both 1 and 2, freeing s2 while s1 stays pinned.
    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert_eq!(pool.done(), 2);

    // s2 is immediately reusable while s1 is pinned.
    let r3 = pool.reserve(|| {}).unwrap();
    assert_eq!(r3.slot(), s2);
    assert_eq!(r3.record(|_| Ok(())).unwrap(), 3);

    // Pool is now full (s1 pinned, s2 holds seq 3).
    let mut scan_calls = 0;
    assert_eq!(
        pool.reserve(|| scan_calls += 1).unwrap_err(),
        GpuError::Busy
    );
    assert_eq!(scan_calls, 1);

    drop(pin);

    // Dropping pin releases s1 immediately.
    let r4 = pool.reserve(|| {}).unwrap();
    assert_eq!(r4.slot(), s1);
    assert_eq!(r4.record(|_| Ok(())).unwrap(), 4);
}

#[test]
fn invalid_capacity_and_non_live_pins_are_refused() {
    let err = EventPool::new(0).unwrap_err();
    assert!(matches!(err, GpuError::Invalid(_)));

    let pool = EventPool::new(2).unwrap();
    assert!(pool.pin(0).is_none());
    assert!(pool.pin(1).is_none());

    assert_eq!(pool.reserve(|| {}).unwrap().record(|_| Ok(())).unwrap(), 1);
    assert!(pool.pin(2).is_none());
    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert!(pool.pin(1).is_none());
}

#[test]
fn debug_and_send_sync_contracts() {
    assert_send_sync::<EventPool>();
    assert_send_sync::<SlotReservation<'_>>();
    assert_send_sync::<EventPin<'_>>();

    let pool: ModEventPool = EventPool::new(2).unwrap();
    let res: ModSlotReservation<'_> = pool.reserve(|| {}).unwrap();
    assert!(format!("{pool:?}").contains("EventPool"));
    assert!(format!("{res:?}").contains("SlotReservation"));
    let seq = res.record(|_| Ok(())).unwrap();
    let pin: ModEventPin<'_> = pool.pin(seq).unwrap();
    assert!(format!("{pin:?}").contains("EventPin"));
    drop(pin);
    assert_eq!(pool.scan(|_| ModEventQuery::Done), None);
}
