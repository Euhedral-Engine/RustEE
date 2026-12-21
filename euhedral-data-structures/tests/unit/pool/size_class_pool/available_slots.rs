use super::AvailableSlots;

#[test]
fn a_slot_reservation_reduces_capacity_until_its_slot_is_returned() {
    let slots = AvailableSlots::new(2);

    let reservation = slots.credits.reserve();
    assert_ne!(reservation, 0);
    let other = slots
        .acquire()
        .expect("a paused reservation must leave the other slot available");
    assert_eq!(slots.acquire(), None);

    slots.release(other);
    let next = slots
        .acquire()
        .expect("a completed release restores capacity during the paused reservation");
    let reserved = slots.claim_reserved(reservation);
    assert_ne!(next, reserved);
    assert_eq!(slots.acquire(), None);

    slots.release(next);
    slots.release(reserved);
    let first = slots.acquire().unwrap();
    let second = slots.acquire().unwrap();
    assert_ne!(first, second);
    assert_eq!(slots.acquire(), None);
}

#[test]
fn a_partial_bitmap_word_hands_out_only_configured_slots() {
    const CAPACITY: u32 = 65;
    let slots = AvailableSlots::new(CAPACITY);
    let mut claimed = [false; CAPACITY as usize];

    for _ in 0..CAPACITY {
        let index = slots.acquire().unwrap() as usize;
        assert!(index < claimed.len());
        assert!(!claimed[index]);
        claimed[index] = true;
    }
    assert_eq!(slots.acquire(), None);

    slots.release(CAPACITY - 1);
    assert_eq!(slots.acquire(), Some(CAPACITY - 1));
    assert_eq!(slots.acquire(), None);
}
