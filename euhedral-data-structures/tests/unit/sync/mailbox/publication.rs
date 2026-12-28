// verus: proven
#![cfg(verus_keep_ghost)]
//! Ordered replacement, removal and disposal through the current publication.

use crate::sync::mailbox::checked::{destroy, replace, take};
use crate::sync::mailbox::head::{Action, Head};
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
use vstd::prelude::*;

verus! {

fn check_value_handoffs<T>(head: &mut Head<T>, first: T, second: T, last: T)
    requires old(head).wf(), old(head).initial(),
    ensures final(head).detached(),
    opens_invariants any
{
    let tracked mut cursor = Some(head.take_initial().1);
    let mut order = LocalOrder::begin();
    let (Tracked(original), (Tracked(empty), Tracked(none)), _, _, _, _) =
        replace::<T, false>(head, first, &mut order, head.begin(), Tracked(&mut cursor));
    proof {
        assert(empty.element().1.is_none() && none.is_none());
    }
    let (Tracked(latest), (Tracked(displaced), Tracked(disposed)), _, _, Tracked(view), _) =
        replace::<T, false>(head, second, &mut order, head.begin(), Tracked(&mut cursor));
    proof {
        assert(displaced.element() == original.0.element());
        assert(disposed.is_some());
        disposed.tracked_borrow().agrees(&original.1);
        assert(disposed.unwrap().value() == first);
    }
    let (_taken, Tracked(source), Tracked(removed), Tracked(after), Tracked(completed)) =
        take(head, Tracked(Some(view)), Ghost(Some(latest.0.element().0)), head.begin(), Tracked(&mut cursor));
    proof {
        assert(source.element() == latest.0.element());
        removed.tracked_borrow().agree(&latest.1);
        assert(_taken == Some(second));
        assert(completed.action() == (Action::Swap {
            source: latest.0.element(), written: (latest.0.element().0 + 1, None),
        }));
    }
    let (_empty, _, _, _, _) =
        take(head, Tracked(Some(after)), Ghost(None), head.begin(), Tracked(&mut cursor));
    proof { assert(_empty.is_none()); }
    let (Tracked(pending), _, _, _, _, _) =
        replace::<T, false>(head, last, &mut order, head.begin(), Tracked(&mut cursor));
    let ready = head.prepare_drop();
    proof {
        ready.borrow().matches(cursor.tracked_borrow());
    }
    let (Tracked(original_slot), Tracked(disposed)) = destroy(head, ready);
    proof {
        assert(original_slot.element() == pending.0.element());
        disposed.tracked_borrow().agrees(&pending.1);
        assert(disposed.unwrap().value() == last);
    }
}

fn check_zst_handoffs()
    opens_invariants any
{
    let (mut head, _) = Head::<()>::new(Ghost(0));
    check_value_handoffs(&mut head, (), (), ());
}

} // verus!

use crate::sync::mailbox::{
    Completed, Cursor, Disposal, Mailbox, Observation, Published, ValueAuth,
};
use euhedral_weak_memory::atomic_weak::full_fence::Event;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::create_open_invariant_credit;
use vstd::thread::IsThread;

type Publish<T> = (
    Published<T>,
    (Observation, Option<Disposal<T>>),
    ViewSeen,
    Completed,
);
type Stop<T> = (
    Published<T>,
    (Observation, Option<Disposal<T>>),
    Ghost<Event>,
    IsThread,
    ViewSeen,
    Completed,
);
type Receive<T> = (Observation, Option<ValueAuth<T>>, ViewSeen, Completed);
type Observe = (Observation, Ghost<Event>, IsThread);

#[verus_verify]
#[verus_spec(received =>
    ensures received == Some(latest),
    opens_invariants any
)]
fn ordered_replacement<T>(use_default: bool, first: T, latest: T) -> Option<T> {
    let mut mailbox = if use_default {
        Mailbox::<T>::default()
    } else {
        proof_decl! { let tracked _created: ViewSeen; }
        proof_with! { Ghost(0) => Tracked(_created) }
        Mailbox::<T>::new()
    };
    proof_decl! {
        let tracked (empty_view, initial) = mailbox.take_initial();
        let tracked mut cursor: Option<Cursor> = Some(initial);
        let tracked empty: Observe;
    }
    let begins_empty = {
        proof_with! { Tracked(Some(empty_view)), Tracked(Some(cursor.tracked_borrow())) => Tracked(empty) }
        mailbox.is_empty_seq_cst()
    };
    proof! { assert(begins_empty); }
    proof_decl! { let tracked sent: Publish<T>; }
    {
        proof_with! { Tracked(&mut cursor) => Tracked(sent) }
        mailbox.replace(first);
    }
    proof! {
        assert(sent.1.0.element() == empty.0.element());
        assert(sent.1.1.is_none());
    }
    proof_decl! { let tracked replaced: Stop<T>; }
    {
        proof_with! { Tracked(&mut cursor) => Tracked(replaced) }
        mailbox.replace_seq_cst(latest);
    }
    proof! {
        assert(replaced.1.0.element() == sent.0.0.element());
        assert(replaced.1.1.is_some());
        replaced.1.1.tracked_borrow().agrees(&sent.0.1);
        assert(replaced.1.1.unwrap().value() == first);
        assert(replaced.0.0.element().0 == sent.0.0.element().0 + 1);
    }
    proof_decl! { let tracked full: Observe; }
    let now_empty = {
        proof_with! { Tracked(Some(replaced.4)), Tracked(Some(cursor.tracked_borrow())) => Tracked(full) }
        mailbox.is_empty_seq_cst()
    };
    proof! {
        assert(!now_empty);
        assert(full.0.element() == replaced.0.0.element());
    }
    proof_decl! { let tracked taken: Receive<T>; }
    let received = {
        proof_with! { Tracked(Some(replaced.4)), Ghost(None), Tracked(&mut cursor) => Tracked(taken) }
        mailbox.take()
    };
    proof! {
        assert(taken.0.element() == replaced.0.0.element());
        assert(taken.1.is_some());
        taken.1.tracked_borrow().agree(&replaced.0.1);
        assert(received == Some(latest));
    }
    proof_decl! { let tracked repeated: Receive<T>; }
    let second = {
        proof_with! { Tracked(Some(taken.2)), Ghost(None), Tracked(&mut cursor) => Tracked(repeated) }
        mailbox.take()
    };
    proof! {
        assert(second.is_none());
        assert(repeated.3.action() == Action::EmptyRead(taken.0.element().0 + 1));
    }
    received
}

#[verus_verify]
#[verus_spec(_ =>
    opens_invariants any
)]
fn shared_take<T>(value: T) {
    proof_decl! { let tracked _created: ViewSeen; }
    let mut mailbox = {
        proof_with! { Ghost(0) => Tracked(_created) }
        Mailbox::<T>::new()
    };
    proof_decl! {
        let tracked (_, cursor) = mailbox.take_initial();
        let tracked credit = create_open_invariant_credit();
        mailbox.share(credit, cursor);
        let tracked mut access = None;
        let tracked sent: Publish<T>;
    }
    {
        proof_with! { Tracked(&mut access) => Tracked(sent) }
        mailbox.replace(value);
    }
    proof_decl! { let tracked taken: Receive<T>; }
    let received = {
        proof_with! {
            Tracked(Some(sent.2)), Ghost(Some(sent.0.0.element().0)), Tracked(&mut access)
                => Tracked(taken)
        }
        mailbox.take()
    };
    proof_decl! { let tracked check = create_open_invariant_credit(); }
    proof! {
        if taken.0.element().0 == sent.0.0.element().0 {
            mailbox.same_write(&sent.0.0, &taken.0);
            taken.1.tracked_borrow().agree(&sent.0.1);
            assert(received == Some(value));
        } else {
            let tracked first = mailbox.successor(check, &sent.0.0, &taken.0);
            assert(first.element().source == sent.0.0.element());
            assert(first.element().written.0 == sent.0.0.element().0 + 1);
            assert(first.element().written.0 <= taken.0.element().0);
        }
        assert(received == Some(value) || taken.0.element().0 > sent.0.0.element().0);
    }
}
