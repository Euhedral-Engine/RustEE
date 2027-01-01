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
pub(super) fn attach<T>(
    first: *mut T,
    publish: impl FnOnce(*mut T) -> Result<*mut T, *mut T>,
) -> (outcome: Result<(), Refusal>)
    requires
        first.addr() == 0 ==> publish.requires((first,)),
        forall|previous: *mut T| #[trigger] publish.ensures((first,), Err(previous))
            && first.addr() == 0 ==> previous.addr() != 0,
    ensures
        outcome == Ok(()) ==> first.addr() == 0
            && exists|previous: *mut T| #[trigger] publish.ensures((first,), Ok(previous)),
        outcome == Err(Refusal::AlreadyAttached) ==>
            state_from(first) is Attached
            || exists|previous: *mut T| #[trigger] publish.ensures((first,), Err(previous))
                && state_from(previous) is Attached,
        outcome == Err(Refusal::Complete) ==>
            state_from(first) is Complete
            || exists|previous: *mut T| #[trigger] publish.ensures((first,), Err(previous))
                && state_from(previous) is Complete,
{
    let observed = if let State::Empty = classify(first) {
        let result = publish(first);
        proof { assert(publish.ensures((first,), result)); }
        match result {
            Ok(_previous) => {
                proof { assert(publish.ensures((first,), Ok(_previous))); }
                return Ok(());
            },
            Err(previous) => previous,
        }
    } else {
        first
    };

    match classify(observed) {
        State::Complete => Err(Refusal::Complete),
        State::Attached(_) => Err(Refusal::AlreadyAttached),
        State::Empty => unreachable!(),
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
