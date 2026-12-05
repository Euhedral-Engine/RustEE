use super::*;

#[test]
fn an_offer_enters_until_the_source_is_closed_and_the_refused_entry_is_not_undone() {
    let entries = Entries::new();
    assert!(entries.enter());
    assert!(!entries.close_if_empty(), "one offer is in");
    entries.leave(1);
    assert!(entries.close_if_empty());
    assert!(entries.is_closed());
    assert!(!entries.enter());
    assert!(entries.is_closed(), "refused entries leave it closed");
}

#[test]
fn a_forced_close_keeps_the_entries_and_leaving_them_stays_closed() {
    let entries = Entries::new();
    assert!(entries.enter());
    assert!(entries.enter());
    entries.close();
    entries.leave(2);
    assert!(entries.is_closed());
    assert!(!entries.enter());
    assert!(!entries.close_if_empty(), "already closed");
}
