// verus: proven

use vstd::prelude::*;

verus! {

pub(super) const COMPLETE_ADDRESS: usize = 8;

pub(super) enum State<T> {
    Empty,
    Attached(*mut T),
    Complete,
}

pub(super) enum Refusal {
    AlreadyAttached,
    Complete,
}

#[inline]
pub(super) fn classify<T>(word: *mut T) -> (state: State<T>)
    ensures state == state_from(word),
{
    let address = word.addr();
    if address == 0 {
        State::Empty
    } else if address == COMPLETE_ADDRESS {
        State::Complete
    } else {
        State::Attached(word)
    }
}

pub(super) open spec fn state_from<T>(word: *mut T) -> State<T> {
    if word.addr() == 0 {
        State::Empty
    } else if word.addr() == COMPLETE_ADDRESS {
        State::Complete
    } else {
        State::Attached(word)
    }
}

#[inline]
pub(super) fn finish<T>(
    previous: *mut T,
    retire: impl FnOnce(*mut T),
    notify: impl FnOnce(),
)
    requires
        state_from(previous) is Attached ==> retire.requires((previous,)),
        !(state_from(previous) is Complete) ==> notify.requires(()),
    ensures
        state_from(previous) is Attached ==> retire.ensures((previous,), ()),
        !(state_from(previous) is Complete) ==> notify.ensures((), ()),
{
    match classify(previous) {
        State::Complete => return,
        State::Attached(link) => retire(link),
        State::Empty => {}
    }
    notify();
}

} // verus!
