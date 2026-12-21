use super::{AvailableSlots, Ghost, Tracked};

fn acquire(slots: &AvailableSlots) -> Option<u32> {
    slots
        .acquire_with_tokens(
            Tracked::assume_new(),
            Ghost::assume_new(),
            Tracked::assume_new(),
        )
        .0
}

fn reserve(slots: &AvailableSlots) -> u32 {
    slots
        .credits
        .reserve_with_progress(Tracked::assume_new(), Tracked::assume_new())
        .0
}

fn claim_reserved(slots: &AvailableSlots, reservation: u32) -> u32 {
    slots
        .scan_reserved(
            reservation,
            Tracked::assume_new(),
            Tracked::assume_new(),
            Ghost::assume_new(),
        )
        .0
}

#[test]
fn a_slot_reservation_reduces_capacity_until_its_slot_is_returned() {
    let slots = AvailableSlots::try_new(2).unwrap();

    let reservation = reserve(&slots);
    assert_ne!(reservation, 0);
    let other = acquire(&slots).expect("a paused reservation must leave the other slot available");
    assert_eq!(acquire(&slots), None);

    slots.release(other);
    let next = acquire(&slots)
        .expect("a completed release restores capacity during the paused reservation");
    let reserved = claim_reserved(&slots, reservation);
    assert_ne!(next, reserved);
    assert_eq!(acquire(&slots), None);

    slots.release(next);
    slots.release(reserved);
    let first = acquire(&slots).unwrap();
    let second = acquire(&slots).unwrap();
    assert_ne!(first, second);
    assert_eq!(acquire(&slots), None);
}

#[test]
fn a_reservation_can_claim_a_returned_slot_before_its_credit_is_restored() {
    let slots = AvailableSlots::try_new(2).unwrap();
    let returned = acquire(&slots).unwrap();
    let reservation = reserve(&slots);
    assert_ne!(reservation, 0);

    slots.words[0].publish_return(returned, Tracked::assume_new(), Tracked::assume_new());
    assert_eq!(acquire(&slots), None);
    assert_eq!(claim_reserved(&slots, reservation), returned);

    slots.credits.return_credit();
    let other = acquire(&slots).unwrap();
    assert_ne!(other, returned);
    assert_eq!(acquire(&slots), None);

    slots.release(returned);
    slots.release(other);
}

#[test]
fn a_partial_bitmap_word_hands_out_only_configured_slots() {
    const CAPACITY: u32 = 65;
    let slots = AvailableSlots::try_new(CAPACITY).unwrap();
    let mut claimed = [false; CAPACITY as usize];

    for _ in 0..CAPACITY {
        let index = acquire(&slots).unwrap() as usize;
        assert!(index < claimed.len());
        assert!(!claimed[index]);
        claimed[index] = true;
    }
    assert_eq!(acquire(&slots), None);

    slots.release(CAPACITY - 1);
    assert_eq!(acquire(&slots), Some(CAPACITY - 1));
    assert_eq!(acquire(&slots), None);
}
