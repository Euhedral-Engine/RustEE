// verus: proven

use super::box_owner::BoxOwner;
use super::frame_ownership::{
    CANCELLED_ADDRESS, Terminal, cast_pointer, decode_error, decode_result, drop_failure,
    select_owner,
};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::std_specs::result::ResultAdditionalSpecFns;

#[verus_verify]
#[verus_spec(typed =>
    with Tracked(custody): Tracked<BoxOwner<F>> -> transferred: Tracked<BoxOwner<F>>
    requires custody.ptr() == pointer, custody.is_init(), pointer.addr() != 0,
        vstd::layout::size_of::<F>() != vstd::layout::size_of::<Rejected>(),
    ensures typed == pointer, transferred@ == custody,
)]
pub(super) fn exercise_downcasts<F, H, Rejected>(pointer: *mut F) -> *mut F {
    proof_decl! { let tracked erased_custody; }
    let erased = {
        proof_with! { Tracked(custody) => Tracked(erased_custody) }
        super::frame_ownership::transfer_pointer::<F, F, H>(pointer)
    };
    let compact = cast_pointer::<H, u8>(erased);
    let recovered = cast_pointer::<u8, H>(compact);
    let result = select_owner(recovered, false);
    proof_decl! {
        let tracked declined = route_downcast::<F, Rejected, H>(erased_custody, recovered, result, false);
    }
    let refused = match result {
        Ok(_) => unreached(),
        Err(owner) => owner,
    };
    proof_decl! {
        let tracked refused_custody = declined.tracked_unwrap_err();
    }
    let result = select_owner(refused, true);
    proof_decl! {
        let tracked matched = route_downcast::<F, F, H>(refused_custody, refused, result, true);
    }
    let accepted = match result {
        Ok(owner) => owner,
        Err(_) => unreached(),
    };
    proof_decl! {
        let tracked accepted_custody = matched.tracked_unwrap();
    }
    proof_decl! { let tracked typed_custody; }
    let typed = {
        proof_with! { Tracked(accepted_custody) => Tracked(typed_custody) }
        super::frame_ownership::transfer_pointer::<F, H, F>(accepted)
    };
    proof! {
        broadcast use vstd::raw_ptr::ptrs_mut_eq_sized;
        assert(typed == pointer);
    }
    proof_decl! { let tracked permission = typed_custody.readable(); }
    let payload = verus_exec_expr! { ptr_ref(typed, Tracked(permission)) };
    proof! { assert(*payload == typed_custody.value()); }
    proof_with! { |= Tracked(typed_custody) }
    typed
}

verus! {

proof fn route_downcast<F, Requested, H>(
    tracked custody: BoxOwner<F>,
    pointer: *mut H,
    branch: Result<*mut H, *mut H>,
    matches: bool,
) -> (tracked transferred: Result<BoxOwner<F>, BoxOwner<F>>)
    requires
        custody.is_init(),
        custody.ptr().addr() == pointer.addr(),
        custody.ptr()@.provenance == pointer@.provenance,
        branch == if matches { Ok(pointer) } else { Err(pointer) },
        matches ==> vstd::layout::size_of::<F>() == vstd::layout::size_of::<Requested>(),
    ensures transferred == if branch.is_ok() { Ok(custody) } else { Err(custody) },
{
    if branch.is_ok() {
        Ok(custody)
    } else {
        Err(custody)
    }
}


pub(super) fn consume_result<T>(pointer: *mut T) -> (effect: Result<(), Option<*mut T>>)
    ensures
        pointer.addr() == 0 ==> effect == Ok(()),
        pointer.addr() == CANCELLED_ADDRESS ==> effect == Err(None),
        pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS
            ==> effect == Err(Some(pointer)),
{
    decode_result(pointer, |error: *mut T| -> (out: Option<*mut T>)
        requires error.addr() != 0,
        ensures
            error.addr() == CANCELLED_ADDRESS ==> out == None,
            error.addr() != CANCELLED_ADDRESS ==> out == Some(error),
        {
            decode_error(error, None, |failure: *mut T| -> (out: Option<*mut T>)
                ensures out == Some(failure),
                { Some(failure) })
        })
}

pub(super) fn discard_result<T>(pointer: *mut T) -> (effect: Option<*mut T>)
    ensures
        (pointer.addr() == 0 || pointer.addr() == CANCELLED_ADDRESS) ==> effect == None,
        pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS ==> effect == Some(pointer),
{
    drop_failure(pointer, |failure: *mut T| -> (released: *mut T)
        ensures released == failure,
        { failure })
}

} // verus!

#[verus_verify]
#[verus_spec(out =>
    requires vstd::layout::size_of::<F>() != vstd::layout::size_of::<Rejected>(),
    ensures *out == *original,
)]
pub(super) fn exercise_terminal<F, Rejected>(original: Box<F>) -> Box<F> {
    proof_decl! { let tracked exposed; }
    let pointer = {
        proof_with! { => Tracked(exposed) }
        super::box_owner::into_raw(original)
    };
    proof_decl! { let tracked recovered; }
    let typed = {
        proof_with! { Tracked(exposed) => Tracked(recovered) }
        exercise_downcasts::<F, u8, Rejected>(pointer)
    };
    // SAFETY: The original allocation is owned by the recovered permission.
    unsafe {
        proof_with! { Tracked(recovered) }
        super::box_owner::from_raw(typed)
    }
}

#[verus_verify]
#[verus_spec(out =>
    requires vstd::layout::align_of::<F>() >= 2,
    ensures match out { Err(owner) => dispose && *owner == *original,
        Ok(owner) => !dispose && *owner == *original },
)]
pub(super) fn exercise_failure<F>(original: Box<F>, dispose: bool) -> Result<Box<F>, Box<F>> {
    proof_decl! { let tracked exposed; }
    let failure = {
        proof_with! { => Tracked(exposed) }
        super::box_owner::into_raw(original)
    };
    proof! {
        if failure.addr() == CANCELLED_ADDRESS {
            vstd::arithmetic::div_mod::lemma_small_mod(
                failure.addr() as nat, vstd::layout::align_of::<F>(),
            );
            assert(false);
        }
    }
    if dispose {
        let pointer = match discard_result(failure) {
            Some(pointer) => pointer,
            None => unreached(),
        };
        // SAFETY: The destruction path consumes the exact original failure allocation.
        let owner = unsafe {
            proof_with! { Tracked(exposed) }
            super::frame_ownership::recover_failure(pointer)
        };
        Err(owner)
    } else {
        let pointer = match consume_result(failure) {
            Err(Some(pointer)) => pointer,
            _ => unreached(),
        };
        // SAFETY: The decoding path consumes the exact original failure allocation.
        let owner = unsafe {
            proof_with! { Tracked(exposed) }
            super::frame_ownership::recover_failure(pointer)
        };
        Ok(owner)
    }
}

#[verus_verify]
#[verus_spec(out => ensures *out.0 == *original, out.1 == terminal)]
pub(super) fn receive_finalization<F>(original: Box<F>, terminal: Terminal) -> (Box<F>, Terminal) {
    proof_decl! { let tracked exposed; }
    let pointer = {
        proof_with! { => Tracked(exposed) }
        super::box_owner::into_raw(original)
    };
    proof_decl! { let tracked received; }
    let (pointer, operation) = {
        proof_with! { Tracked(exposed) => Tracked(received) }
        super::frame_ownership::finish_frame::<F, _>(pointer, terminal)
    };
    // SAFETY: This recipient owns the allocation passed in the terminal handoff.
    let owner = unsafe {
        proof_with! { Tracked(received) }
        super::box_owner::from_raw(pointer)
    };
    (owner, operation)
}

#[verus_verify]
#[verus_spec(out => ensures *out.0 == *original, out.1 == error)]
pub(super) fn receive_error_finalization<F, E>(original: Box<F>, error: E) -> (Box<F>, E) {
    proof_decl! { let tracked exposed; }
    let pointer = {
        proof_with! { => Tracked(exposed) }
        super::box_owner::into_raw(original)
    };
    proof_decl! { let tracked received; }
    let (pointer, error) = {
        proof_with! { Tracked(exposed) => Tracked(received) }
        super::frame_ownership::finish_frame_with_error::<F, _, _>(pointer, error)
    };
    // SAFETY: This recipient owns the allocation passed in the error handoff.
    let owner = unsafe {
        proof_with! { Tracked(received) }
        super::box_owner::from_raw(pointer)
    };
    (owner, error)
}

#[verus_verify]
#[verus_spec(out => ensures *out == *original)]
pub(super) fn refuse_u8_from_u16(original: Box<u16>) -> Box<u16> {
    exercise_terminal::<u16, u8>(original)
}

#[verus_verify]
#[verus_spec(out =>
    ensures *out.0.0 == *finished, out.0.1 == Terminal::Finally,
        *out.1.0 == *recycled, out.1.1 == Terminal::Recycle,
)]
pub(super) fn receive_normal_and_recycle<F, R>(
    finished: Box<F>,
    recycled: Box<R>,
) -> ((Box<F>, Terminal), (Box<R>, Terminal)) {
    (
        receive_finalization(finished, Terminal::Finally),
        receive_finalization(recycled, Terminal::Recycle),
    )
}
