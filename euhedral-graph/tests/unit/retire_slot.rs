//! A retirement slot reads as arrived, with the callback's status, once the callback ran.

use super::*;

#[test]
fn a_slot_reads_as_arrived_with_its_status_after_the_callback() {
    let slot = RetireSlot::new();
    assert!(!slot.arrived());
    assert_eq!(slot.status(), None);
    slot.arrive(0);
    assert!(slot.arrived());
    assert_eq!(slot.status(), Some(0));
}

#[test]
fn a_fault_status_reads_back_as_stored() {
    for status in [-7, i32::MIN, i32::MAX, 700] {
        let slot = RetireSlot::new();
        slot.arrive(status);
        assert_eq!(slot.status(), Some(status));
    }
}

#[test]
fn a_rearmed_slot_is_empty_until_the_next_arrival() {
    let slot = RetireSlot::new();
    slot.arrive(-3);
    slot.rearm();
    assert!(!slot.arrived());
    assert_eq!(slot.status(), None);
    slot.arrive(0);
    assert_eq!(slot.status(), Some(0));
}
