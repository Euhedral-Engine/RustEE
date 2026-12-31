// verus: proven

use super::box_owner::{_VERUS_VERIFIED_into_raw, BoxOwner};
use super::frame_ownership::{
    _VERUS_VERIFIED_finish_frame, _VERUS_VERIFIED_finish_frame_with_error,
    _VERUS_VERIFIED_transfer_pointer, CANCELLED_ADDRESS, Terminal, cast_pointer, decode_error,
    decode_result, drop_failure, select_owner,
};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::std_specs::result::ResultAdditionalSpecFns;

verus! {

proof fn exposure_identifies_the_initialized_allocation<F>(original: Box<F>) {
    assert(call_requires(_VERUS_VERIFIED_into_raw::<F>, (original,)));
    assert forall|exposed: (*mut F, Tracked<BoxOwner<F>>)|
        #[trigger] call_ensures(_VERUS_VERIFIED_into_raw::<F>, (original,), exposed)
        implies exposed.0.addr() != 0
            && exposed.0.addr() as nat % vstd::layout::align_of::<F>() == 0
            && exposed.1@.ptr() == exposed.0 && exposed.1@.is_init()
            && exposed.1@.value() == *original by {}
}

proof fn route_downcast<F, H>(
    tracked custody: BoxOwner<F>, pointer: *mut H, matches: bool,
    branch: Result<*mut H, *mut H>,
) -> (tracked transferred: Result<BoxOwner<F>, BoxOwner<F>>)
    requires
        custody.ptr().addr() == pointer.addr(),
        custody.ptr()@.provenance == pointer@.provenance,
        call_ensures(select_owner, (pointer, matches), branch),
    ensures
        branch == if matches { Ok(pointer) } else { Err(pointer) },
        transferred == if matches { Ok(custody) } else { Err(custody) },
{
    assert(call_requires(select_owner, (pointer, matches)));
    if branch.is_ok() { Ok(custody) } else { Err(custody) }
}

/// Refusal retains the original allocation type. The type decision itself is native.
proof fn refusal_then_recovery_preserves_the_payload<F, H>(
    original: Box<F>, pointer: *mut F, tracked custody: BoxOwner<F>,
    erased: (*mut H, Tracked<BoxOwner<F>>), compact: *mut u8, restored: *mut H,
    refused: Result<*mut H, *mut H>, accepted: Result<*mut H, *mut H>,
    typed: (*mut F, Tracked<BoxOwner<F>>),
) -> (tracked recovered: BoxOwner<F>)
    requires
        call_ensures(_VERUS_VERIFIED_into_raw::<F>, (original,), (pointer, Tracked(custody))),
        call_ensures(_VERUS_VERIFIED_transfer_pointer::<F, F, H>, (pointer, Tracked(custody)), erased),
        call_ensures(cast_pointer::<H, u8>, (erased.0,), compact),
        call_ensures(cast_pointer::<u8, H>, (compact,), restored),
        call_ensures(select_owner, (restored, false), refused),
        call_ensures(select_owner, (refused.unwrap_err(), true), accepted),
        call_ensures(_VERUS_VERIFIED_transfer_pointer::<F, H, F>, (accepted.unwrap(), erased.1), typed),
    ensures
        refused == Err(restored), accepted == Ok(restored),
        typed.0 == pointer, typed.1@ == recovered, recovered == custody,
        recovered.ptr() == typed.0, recovered.is_init(), recovered.value() == *original,
{
    broadcast use vstd::raw_ptr::ptrs_mut_eq_sized;
    assert(call_requires(_VERUS_VERIFIED_into_raw::<F>, (original,)));
    assert(call_requires(_VERUS_VERIFIED_transfer_pointer::<F, F, H>, (pointer, Tracked(custody))));
    assert(call_requires(cast_pointer::<H, u8>, (erased.0,)));
    assert(call_requires(cast_pointer::<u8, H>, (compact,)));
    let tracked declined = route_downcast(custody, restored, false, refused);
    let tracked retained = declined.tracked_unwrap_err();
    let tracked matched = route_downcast(retained, refused.unwrap_err(), true, accepted);
    let tracked recovered = matched.tracked_unwrap();
    assert(call_requires(_VERUS_VERIFIED_transfer_pointer::<F, H, F>,
        (accepted.unwrap(), Tracked(recovered))));
    assert(typed.0 == pointer);
    let tracked permission = recovered.readable();
    assert(call_requires(ptr_ref::<F>, (typed.0, Tracked(permission))));
    assert forall|payload: &F|
        #[trigger] call_ensures(ptr_ref::<F>, (typed.0, Tracked(permission)), payload)
        implies *payload == *original by {}
    recovered
}

proof fn terminal_operations_preserve_the_frame<F, H, E>(
    pointer: *mut H, custody: Tracked<BoxOwner<F>>, operation: Terminal, error: E,
)
    requires
        custody@.is_init(), pointer.addr() != 0,
        custody@.ptr().addr() == pointer.addr(),
        custody@.ptr()@.provenance == pointer@.provenance,
{
    let normal = (pointer, operation, custody);
    assert(call_requires(_VERUS_VERIFIED_finish_frame::<F, H>, normal));
    assert forall|out: ((*mut H, Terminal), Tracked<BoxOwner<F>>)|
        #[trigger] call_ensures(_VERUS_VERIFIED_finish_frame::<F, H>, normal, out)
        implies out.0 == (pointer, operation) && out.1@ == custody@ by {}
    let failed = (pointer, error, custody);
    assert(call_requires(_VERUS_VERIFIED_finish_frame_with_error::<F, H, E>, failed));
    assert forall|out: ((*mut H, E), Tracked<BoxOwner<F>>)|
        #[trigger] call_ensures(_VERUS_VERIFIED_finish_frame_with_error::<F, H, E>, failed, out)
        implies out.0 == (pointer, error) && out.1@ == custody@ by {}
}

proof fn result_selection_preserves_the_failure_pointer<
    T, E, R, D: FnOnce(*mut T) -> E, C: FnOnce(*mut T) -> E, L: FnOnce(*mut T) -> R,
>(
    pointer: *mut T, decode: D, cancelled: E, recover: C, release: L,
)
    requires
        pointer.addr() != 0 ==> call_requires(decode, (pointer,)),
        pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS ==>
            call_requires(recover, (pointer,)) && call_requires(release, (pointer,)),
{
    assert(call_requires(decode_result, (pointer, decode)));
    assert forall|out: Result<(), E>| #[trigger] call_ensures(decode_result, (pointer, decode), out)
        implies if pointer.addr() == 0 { out == Ok(()) }
            else { out.is_err() && call_ensures(decode, (pointer,), out.unwrap_err()) } by {}
    if pointer.addr() != 0 {
        let args = (pointer, cancelled, recover);
        assert(call_requires(decode_error, args));
        assert forall|out: E| #[trigger] call_ensures(decode_error, args, out)
            implies if pointer.addr() == CANCELLED_ADDRESS { out == cancelled }
                else { call_ensures(recover, (pointer,), out) } by {}
    }
    assert(call_requires(drop_failure, (pointer, release)));
    assert forall|out: Option<R>| #[trigger] call_ensures(drop_failure, (pointer, release), out)
        implies if pointer.addr() == 0 || pointer.addr() == CANCELLED_ADDRESS { out.is_none() }
            else { out.is_some() && call_ensures(release, (pointer,), out.unwrap()) } by {}
}

proof fn failure_recovery_has_one_initialized_permission<F>(
    original: Box<F>, pointer: *mut F, tracked custody: BoxOwner<F>, dispose: bool,
    cancelled: *mut F,
) -> (tracked branch: Result<BoxOwner<F>, BoxOwner<F>>)
    requires
        vstd::layout::align_of::<F>() >= 2,
        call_ensures(_VERUS_VERIFIED_into_raw::<F>, (original,), (pointer, Tracked(custody))),
    ensures
        pointer.addr() != 0, pointer.addr() != CANCELLED_ADDRESS,
        custody.ptr() == pointer, custody.is_init(), custody.value() == *original,
        branch == if dispose { Err(custody) } else { Ok(custody) },
{
    assert(call_requires(_VERUS_VERIFIED_into_raw::<F>, (original,)));
    if pointer.addr() == CANCELLED_ADDRESS {
        vstd::arithmetic::div_mod::lemma_small_mod(
            pointer.addr() as nat, vstd::layout::align_of::<F>(),
        );
        assert(false);
    }
    // An identity cast exposes the exact callback argument on each path.
    broadcast use vstd::raw_ptr::ptrs_mut_eq_sized;
    let args = (pointer, cast_pointer::<F, F>);
    if dispose {
        assert(call_requires(drop_failure, args));
        assert forall|released: Option<*mut F>|
            #[trigger] call_ensures(drop_failure, args, released)
            implies released == Some(pointer) by {}
        Err(custody)
    } else {
        assert(call_requires(decode_result, args));
        assert forall|decoded: Result<(), *mut F>|
            #[trigger] call_ensures(decode_result, args, decoded)
            implies decoded == Err(pointer) by {}
        let recovery = (pointer, cancelled, cast_pointer::<F, F>);
        assert(call_requires(decode_error, recovery));
        assert forall|recovered: *mut F|
            #[trigger] call_ensures(decode_error, recovery, recovered)
            implies recovered == pointer by {}
        Ok(custody)
    }
}

} // verus!
