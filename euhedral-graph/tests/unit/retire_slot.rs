//! A retirement slot hands its parked frame to its target once, whichever of the callback and the park comes first.

use super::*;
use crate::sync::{AtomicU64, AtomicUsize, Ordering};
use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};

struct Tag;

impl Frame for Tag {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        Ok(())
    }
}

/// One park of one arming: each test parks once per arming, on one thread.
fn park(slot: &RetireSlot, probe: Arc<Probe>) {
    // SAFETY: the callers park once per arming and never concurrently on one slot.
    unsafe { slot.park(frame(), probe) }
}

fn frame() -> FrameBox {
    TypedFrame::new(FrameHeader::new(1), Tag).into_box()
}

/// Takes the frames it is handed, and notes the status the slot held when it was.
struct Probe {
    slot: Arc<RetireSlot>,
    handed: AtomicUsize,
    /// The status seen at the last hand-back, plus one.
    seen: AtomicU64,
}

impl Probe {
    fn new(slot: &Arc<RetireSlot>) -> Arc<Self> {
        Arc::new(Self {
            slot: slot.clone(),
            handed: AtomicUsize::new(0),
            seen: AtomicU64::new(0),
        })
    }

    fn handed(&self) -> usize {
        self.handed.load(Ordering::SeqCst)
    }
}

impl RetireTarget for Probe {
    fn hand_back(&self, frame: FrameBox) {
        let status = self
            .slot
            .status()
            .expect("the slot arrived before the hand-back");
        self.seen
            .store(u64::from(status as u32) + 1, Ordering::SeqCst);
        self.handed.fetch_add(1, Ordering::SeqCst);
        drop(frame);
    }
}

#[cfg(not(loom))]
mod single {
    use super::*;

    #[test]
    fn a_frame_parked_before_the_callback_is_handed_back_by_it() {
        let slot = Arc::new(RetireSlot::new());
        let probe = Probe::new(&slot);
        park(&slot, probe.clone());
        assert_eq!(probe.handed(), 0, "nothing arrived");
        assert!(!slot.arrived());
        slot.arrive(0);
        assert_eq!(probe.handed(), 1);
        assert_eq!(slot.status(), Some(0));
    }

    #[test]
    fn a_frame_parked_after_the_callback_is_handed_back_at_once() {
        let slot = Arc::new(RetireSlot::new());
        let probe = Probe::new(&slot);
        slot.arrive(0);
        assert_eq!(probe.handed(), 0, "no frame was parked");
        park(&slot, probe.clone());
        assert_eq!(probe.handed(), 1);
    }

    #[test]
    fn a_rearmed_slot_hands_back_the_next_frame_once_more() {
        let slot = Arc::new(RetireSlot::new());
        let probe = Probe::new(&slot);
        park(&slot, probe.clone());
        slot.arrive(0);
        // SAFETY: the arrival was settled and the test is the only user.
        unsafe { slot.rearm() };
        assert!(!slot.arrived());
        assert_eq!(slot.status(), None);
        slot.arrive(0);
        // SAFETY: the arrival was settled and the test is the only user.
        unsafe { slot.rearm() };
        park(&slot, probe.clone());
        assert_eq!(
            probe.handed(),
            1,
            "the earlier arrival is not the new one's"
        );
        slot.arrive(0);
        assert_eq!(probe.handed(), 2);
    }

    #[test]
    fn a_fault_status_reaches_the_target_in_either_order() {
        for park_first in [true, false] {
            let slot = Arc::new(RetireSlot::new());
            let probe = Probe::new(&slot);
            if park_first {
                park(&slot, probe.clone());
                slot.arrive(-7);
            } else {
                slot.arrive(-7);
                park(&slot, probe.clone());
            }
            assert_eq!(
                probe.seen.load(Ordering::SeqCst),
                u64::from((-7i32) as u32) + 1
            );
            assert_eq!(slot.status(), Some(-7));
            assert_eq!(probe.handed(), 1);
        }
    }
}

#[cfg(loom)]
mod model {
    use super::*;
    use loom::thread;

    /// The parker and the callback race: the frame is handed back exactly once, with the status the callback stored.
    #[test]
    fn loom_a_park_racing_the_callback_hands_the_frame_back_once() {
        loom::model(|| {
            let slot = Arc::new(RetireSlot::new());
            let probe = Probe::new(&slot);
            let parker = {
                let (slot, probe) = (slot.clone(), probe.clone());
                thread::spawn(move || park(&slot, probe))
            };
            let callback = {
                let slot = slot.clone();
                thread::spawn(move || slot.arrive(-3))
            };
            parker.join().unwrap();
            callback.join().unwrap();
            assert_eq!(probe.handed(), 1);
            assert_eq!(
                probe.seen.load(Ordering::SeqCst),
                u64::from((-3i32) as u32) + 1
            );
        });
    }
}
