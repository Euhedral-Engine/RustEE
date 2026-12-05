use euhedral_data_structures::atomics::ClosableCount;

#[test]
fn entries_count_in_and_out() {
    let count = ClosableCount::new();
    assert_eq!(count.count(), 0);
    assert!(count.enter());
    assert!(count.enter());
    assert_eq!(count.count(), 2);
    count.leave(1);
    assert_eq!(count.count(), 1);
    count.leave(0);
    assert_eq!(count.count(), 1);
    assert!(!count.is_closed());
}

#[test]
fn close_if_empty_closes_only_at_zero() {
    let count = ClosableCount::new();
    assert!(count.enter());
    assert!(!count.close_if_empty(), "one entry is in");
    assert!(!count.is_closed());
    count.leave(1);
    assert!(count.close_if_empty());
    assert!(count.is_closed());
    assert!(!count.close_if_empty(), "already closed");
}

#[test]
fn a_refused_entry_is_not_undone_and_the_count_stays_closed() {
    let count = ClosableCount::new();
    assert!(count.close_if_empty());
    assert!(!count.enter());
    assert!(!count.enter());
    assert!(count.is_closed());
    assert_eq!(count.count(), 2);
}

#[test]
fn close_keeps_the_entries_and_leaving_them_stays_closed() {
    let count = ClosableCount::new();
    assert!(count.enter());
    assert!(count.enter());
    count.close();
    assert!(count.is_closed());
    assert_eq!(count.count(), 2);
    count.leave(2);
    assert!(count.is_closed());
    assert_eq!(count.count(), 0);
    assert!(!count.enter());
    assert!(!count.close_if_empty());
}
