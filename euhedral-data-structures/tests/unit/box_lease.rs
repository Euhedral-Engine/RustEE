use super::{into_box, into_raw};
use std::cell::Cell;
use std::ptr;

struct DropCount<'a>(&'a Cell<usize>);

impl Drop for DropCount<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn a_raw_round_trip_recovers_the_same_box_allocation() {
    let drops = Cell::new(0);
    let owned = Box::new(DropCount(&drops));
    let address = ptr::from_ref(&*owned);

    let (raw, lease, seen) = into_raw(owned);
    assert_eq!(raw.cast_const(), address);
    assert_eq!(drops.get(), 0);

    // SAFETY: raw and lease came from the same box on this thread, with no intervening access.
    let recovered = unsafe { into_box(raw, lease, seen) };
    assert_eq!(ptr::from_ref(&*recovered), address);
    assert_eq!(drops.get(), 0);
    drop(recovered);
    assert_eq!(drops.get(), 1);
}
