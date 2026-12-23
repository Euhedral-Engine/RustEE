// verus: proven
//! The real recycler carries a boxed slot's required view to its next owner.

use crate::queues::chunk::ring::Ring;
use crate::queues::chunk::{EMPTY, TaggedSlot};
use euhedral_weak_memory::thread_view::{ViewAt, group_thread_view_axioms};
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

#[verus_verify]
fn taking_a_boxed_slot_imports_the_staged_vacancy_view() {
    proof_decl! {
        broadcast use group_thread_view_axioms;
        let tracked value;
        let tracked point;
        let tracked seen;
        let ghost stamp;
    }
    let slot = {
        proof_with! { => (Tracked(value), Tracked(point), Tracked(seen), Ghost(stamp)) }
        TaggedSlot::<u64>::initialize_payload()
    };
    proof_decl! {
        let tracked (parked, sending) = ViewAt::new_incl((value, point), seen);
        let ghost expected_value = slot.value.id();
        let ghost expected_word = slot.state.loc();
        let ghost required = parked.thread_view();
        let ghost accepts = |value: TaggedSlot<u64>| value.value.id() == expected_value
            && value.state.loc() == expected_word;
        let ghost view_for = |_: TaggedSlot<u64>| Some(required);
        assert(pow2(0) == 1) by {
            reveal(vstd::arithmetic::power::pow);
        }
        assert(exists |shift: nat| shift < usize::BITS && 1 == #[trigger] pow2(shift)) by {
            assert(0nat < usize::BITS);
        }
        let tracked start;
    }
    let ring = {
        proof_with! { Ghost(1), Ghost(accepts), Ghost(view_for), Ghost(90) => Tracked(start) }
        Ring::new(1)
    };
    proof_decl! {
        let tracked (shared, mut take, mut give, start_view) = start;
        let tracked mut returning = start_view.join(sending);
        let tracked mut receiving = start_view;
        let ghost staged;
    }
    {
        proof_with! { Tracked(&shared), Tracked(&mut give), Tracked(&mut returning) => (Ghost(staged), _dropped) }
        ring.push(1, 0, Box::new(slot));
    }
    proof_decl! { assert(staged.is_some()); let ghost transfer; }
    let result = {
        proof_with! { Tracked(&shared), Tracked(&mut take), Tracked(&mut receiving) => Ghost(transfer) }
        ring.pop(1, 0)
    };
    if result.is_some() {
        let slot = result.unwrap();
        proof! {
            assert(transfer.is_some());
            let tracked (value, point) = parked.into_inner(receiving);
            assert(value.is_uninit());
            assert(slot.value.id() == value.id());
            assert(slot.state.loc() == point.loc());
            assert(point.hist().get_value(stamp) == Some(EMPTY));
        }
    }
}
