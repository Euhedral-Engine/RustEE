// verus: proven
//! External-style public contract clients for `crate::atomics` mounted outside `crate::atomics`.

use std::ops::{Deref, DerefMut};
use std::sync::atomic::Ordering;

use crate::atomics::{
    AtomicDouble, AtomicLong, CachePadded, CallbackWitness, DoubleObservation, DoubleReset,
    DoubleStoreObservation, FloatAddWitness, FloatCallbackWitness, IntegerObservation,
    IntegerReset, LoadWitness, PaddedAtomicDoubleArray, PaddedAtomicLong, PaddedAtomicLongArray,
    PaddedDoubleAdder, PaddedLayout, PaddedLongAdder, RandomStep, RetryAttempt, StoreObservation,
    StoreWitness, UpdateWitness, WordCursors, WordKey, binary64_add_result, binary64_div_result,
    binary64_integer_result, binary64_is_finite, binary64_max_result, binary64_min_result,
    chained_views, earlier_attempts_failed, exact_sum, exchanged_at, finite_count, max_step,
    min_step, observed_attempt, padded_inner, physical_index, raw_index, read_from, replaced_at,
    requested_shift, retry_chain, retry_views, slot_stride, stored_to, sum_step, uses_mask,
    wrapping_sum,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
use vstd::wrapping::i64_specs::wrapping_add;

verus! {

/// `CachePadded<T>` `new`, `Deref`, `DerefMut`, `Default`, and `padded_inner` specs.
proof fn cache_padded_specs(
    initial: u64,
    padded: CachePadded<u64>,
    zero: CachePadded<u64>,
    cell: &&mut CachePadded<u64>,
)
    requires
        call_ensures(CachePadded::<u64>::new, (initial,), padded),
        call_ensures(<CachePadded<u64> as Default>::default, (), zero),
{
    assert(call_requires(CachePadded::<u64>::new, (initial,)));
    assert(padded.0 == initial);
    assert(padded_inner(padded) == initial);

    assert(call_requires(<CachePadded<u64> as Default>::default, ()));
    assert(call_ensures(u64::default, (), zero.0));
    assert(zero.0 == 0u64);
    assert(padded_inner(zero) == 0u64);

    assert(call_requires(<CachePadded<u64> as Deref>::deref, (&padded,)));
    assert forall|inner: &u64|
        #[trigger] call_ensures(<CachePadded<u64> as Deref>::deref, (&padded,), inner)
        implies *inner == initial by {}

    assert(call_requires(<CachePadded<u64> as DerefMut>::deref_mut, (*cell,)));
    assert forall|inner: &mut u64|
        #[trigger] call_ensures(<CachePadded<u64> as DerefMut>::deref_mut, (*cell,), inner)
        implies mut_ref_current(inner) == mut_ref_current(*cell).0
            && mut_ref_future(*cell).0 == mut_ref_future(inner) by {}
}

/// External caller verifies contracts naming every re-exported ghost witness type and spec helper
/// across `PaddedAtomicLong`, `AtomicDouble`, `PaddedAtomicLongArray`, `PaddedAtomicDoubleArray`,
/// `PaddedLongAdder`, and `PaddedDoubleAdder`.
proof fn atomics_public_ghost_exports_client<Fi: FnMut(i64) -> i64, Ff: FnMut(f64) -> f64>(
    long: PaddedAtomicLong,
    dbl: AtomicDouble,
    larr: PaddedAtomicLongArray,
    darr: PaddedAtomicDoubleArray,
    ladder: PaddedLongAdder,
    dadder: PaddedDoubleAdder,
    view: &&mut ViewSeen,
    integers: &&mut WordCursors<i64>,
    encodings: &&mut WordCursors<u64>,
    inc: Fi,
    keep_f: Ff,
)
    requires
        forall|x: i64| #[trigger] call_requires(inc, (x,)),
        forall|x: f64| #[trigger] call_requires(keep_f, (x,)),
        long.key().ready(mut_ref_current(*integers), mut_ref_current(*view)@),
        dbl.key().ready(mut_ref_current(*encodings), mut_ref_current(*view)@),
        larr.ready(mut_ref_current(*integers), mut_ref_current(*view)@),
        darr.ready(mut_ref_current(*encodings), mut_ref_current(*view)@),
        ladder.array().ready(mut_ref_current(*integers), mut_ref_current(*view)@),
        dadder.array().ready(mut_ref_current(*encodings), mut_ref_current(*view)@),
        larr.valid(),
        darr.valid(),
        ladder.array().valid(),
        ladder.array().layout().logical_length() > 0,
        dadder.array().valid(),
{
    let tracked_view = Tracked(*view);
    let integer_words = Tracked(*integers);
    let encoded_words = Tracked(*encodings);
    let key: WordKey<i64> = long.key();
    let entry_view: ThreadView = mut_ref_current(*view)@;
    let exit_view: ThreadView = mut_ref_future(*view)@;

    assert(call_requires(PaddedAtomicLong::_VERUS_VERIFIED_new, (5i64, Ghost(10int), Ghost(false))));
    assert(call_requires(PaddedAtomicLong::_VERUS_VERIFIED_get_acquire, (&long, tracked_view, integer_words)));
    assert forall|out: (i64, Ghost<LoadWitness<i64>>)|
        #[trigger] call_ensures(PaddedAtomicLong::_VERUS_VERIFIED_get_acquire, (&long, tracked_view, integer_words), out)
        implies read_from(out.1@, long.location(), entry_view, exit_view, out.0, Ordering::Acquire)
            && key.observed(mut_ref_current(*integers), out.0) by {}

    assert(call_requires(PaddedAtomicLong::_VERUS_VERIFIED_set_release, (&long, 7i64, tracked_view, integer_words)));
    assert forall|out: ((), Ghost<StoreWitness<i64>>)|
        #[trigger] call_ensures(PaddedAtomicLong::_VERUS_VERIFIED_set_release, (&long, 7i64, tracked_view, integer_words), out)
        implies stored_to(out.1@, long.location(), entry_view, exit_view, 7i64, Ordering::Release) by {}

    assert(call_requires(PaddedAtomicLong::_VERUS_VERIFIED_get_and_add, (&long, 1i64, tracked_view, integer_words)));
    assert forall|out: (i64, Ghost<UpdateWitness<i64>>)|
        #[trigger] call_ensures(PaddedAtomicLong::_VERUS_VERIFIED_get_and_add, (&long, 1i64, tracked_view, integer_words), out)
        implies out.1@.0.loc() == long.location() by {}

    assert(call_requires(PaddedAtomicLong::_VERUS_VERIFIED_get_and_update, (&long, inc, tracked_view, integer_words)));
    assert forall|out: (i64, Ghost<CallbackWitness<i64, Fi>>)|
        #[trigger] call_ensures(PaddedAtomicLong::_VERUS_VERIFIED_get_and_update, (&long, inc, tracked_view, integer_words), out)
        implies {
            let attempts: Seq<RetryAttempt<i64, i64>> = out.1@.attempts;
            &&& earlier_attempts_failed(attempts)
            &&& retry_chain(
                attempts,
                long.location(),
                |value: i64| value,
                |input: i64, output: i64| call_ensures(inc, (input,), output),
                Ordering::SeqCst,
                Ordering::SeqCst,
                true,
                entry_view,
                exit_view,
            )
            &&& observed_attempt(
                attempts.last(),
                long.location(),
                |value: i64| value,
                |input: i64, output: i64| call_ensures(inc, (input,), output),
                Ordering::SeqCst,
                Ordering::SeqCst,
                true,
            )
            &&& exchanged_at(
                attempts.last().exchange,
                long.location(),
                attempts.last().before_exchange,
                attempts.last().after_exchange,
                attempts.last().previous,
                attempts.last().next,
                Ordering::SeqCst,
                Ordering::SeqCst,
                true,
                attempts.last().outcome,
            )
            &&& retry_views(attempts.last()).1 == exit_view
        } by {
            let attempts = out.1@.attempts;
            let last = attempts.last();
            assert(attempts[attempts.len() - 1] == last);
        }

    assert(call_requires(AtomicDouble::_VERUS_VERIFIED_get_and_add, (&dbl, 2.0f64, tracked_view, encoded_words)));
    assert forall|out: (f64, Ghost<FloatAddWitness>)|
        #[trigger] call_ensures(AtomicDouble::_VERUS_VERIFIED_get_and_add, (&dbl, 2.0f64, tracked_view, encoded_words), out)
        implies out.1@.previous == out.0 && out.1@.exchange.0.loc() == dbl.location() by {}

    assert(call_requires(AtomicDouble::_VERUS_VERIFIED_get_and_update, (&dbl, keep_f, tracked_view, encoded_words)));
    assert forall|out: (f64, Ghost<FloatCallbackWitness<Ff>>)|
        #[trigger] call_ensures(AtomicDouble::_VERUS_VERIFIED_get_and_update, (&dbl, keep_f, tracked_view, encoded_words), out)
        implies out.1@.attempts.len() > 0 by {}

    let l_layout: PaddedLayout = larr.layout();
    if l_layout.logical_length() > 0 {
        let _w: AtomicLong = larr.logical_word(0);
        let _r: int = raw_index(0, l_layout.logical_length());
    }
    let _p: int = physical_index(0, requested_shift(false));
    let _s: int = slot_stride(requested_shift(true));
    let _m: bool = uses_mask(2);

    assert(call_requires(PaddedAtomicLongArray::_VERUS_VERIFIED_fill_release, (&larr, 0i64, tracked_view, integer_words)));
    assert forall|out: ((), Ghost<Seq<StoreObservation>>)|
        #[trigger] call_ensures(PaddedAtomicLongArray::_VERUS_VERIFIED_fill_release, (&larr, 0i64, tracked_view, integer_words), out)
        implies chained_views(
            out.1@,
            |event: StoreObservation| (event.1, event.2),
            entry_view,
            exit_view,
        ) by {}

    assert(call_requires(PaddedAtomicDoubleArray::_VERUS_VERIFIED_fill_release, (&darr, 0.0f64, tracked_view, encoded_words)));
    assert forall|out: ((), Ghost<Seq<DoubleStoreObservation>>)|
        #[trigger] call_ensures(PaddedAtomicDoubleArray::_VERUS_VERIFIED_fill_release, (&darr, 0.0f64, tracked_view, encoded_words), out)
        implies chained_views(
            out.1@,
            |event: DoubleStoreObservation| (event.1, event.2),
            entry_view,
            exit_view,
        ) by {}

    assert(call_requires(PaddedLongAdder::_VERUS_VERIFIED_add, (&ladder, 1i64, tracked_view, integer_words)));
    assert forall|out: ((), Ghost<(i64, UpdateWitness<i64>, u64, RandomStep)>)|
        #[trigger] call_ensures(PaddedLongAdder::_VERUS_VERIFIED_add, (&ladder, 1i64, tracked_view, integer_words), out)
        implies {
            &&& out.1@.3.after == out.1@.3.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64)
            &&& replaced_at(
                out.1@.1,
                ladder.array().raw_word(crate::atomics::thread_random::signed(out.1@.2)).location(),
                entry_view,
                exit_view,
                out.1@.0,
                wrapping_add(out.1@.0, 1i64),
                Ordering::Release,
            )
        } by {}

    assert(call_requires(PaddedLongAdder::_VERUS_VERIFIED_sum, (&ladder, tracked_view, integer_words)));
    assert forall|out: (i64, Ghost<(Seq<i64>, Seq<IntegerObservation>)>)|
        #[trigger] call_ensures(PaddedLongAdder::_VERUS_VERIFIED_sum, (&ladder, tracked_view, integer_words), out)
        implies out.0 == wrapping_sum(out.1@.0) by {}

    assert(call_requires(PaddedLongAdder::_VERUS_VERIFIED_mean, (&ladder, tracked_view, integer_words)));
    assert forall|out: (f64, Ghost<(Seq<i64>, Seq<IntegerObservation>, f64, f64)>)|
        #[trigger] call_ensures(PaddedLongAdder::_VERUS_VERIFIED_mean, (&ladder, tracked_view, integer_words), out)
        implies binary64_integer_result(exact_sum(out.1@.0), out.1@.2.to_bits_spec())
            && binary64_integer_result(out.1@.0.len() as int, out.1@.3.to_bits_spec())
            && binary64_div_result(out.1@.2.to_bits_spec(), out.1@.3.to_bits_spec(), out.0.to_bits_spec()) by {}

    assert(call_requires(PaddedLongAdder::_VERUS_VERIFIED_sum_and_reset, (&ladder, tracked_view, integer_words)));
    assert forall|out: (i64, Ghost<(Seq<i64>, Seq<IntegerReset>)>)|
        #[trigger] call_ensures(PaddedLongAdder::_VERUS_VERIFIED_sum_and_reset, (&ladder, tracked_view, integer_words), out)
        implies out.0 == wrapping_sum(out.1@.0) by {}

    assert(call_requires(PaddedDoubleAdder::_VERUS_VERIFIED_sum, (&dadder, tracked_view, encoded_words)));
    assert forall|out: (f64, Ghost<(Seq<f64>, Seq<DoubleObservation>, Seq<f64>)>)|
        #[trigger] call_ensures(PaddedDoubleAdder::_VERUS_VERIFIED_sum, (&dadder, tracked_view, encoded_words), out)
        implies out.0 == out.1@.2.last() by {}

    assert(call_requires(PaddedDoubleAdder::_VERUS_VERIFIED_sum_and_reset, (&dadder, tracked_view, encoded_words)));
    assert forall|out: (f64, Ghost<(Seq<f64>, Seq<DoubleReset>, Seq<f64>)>)|
        #[trigger] call_ensures(PaddedDoubleAdder::_VERUS_VERIFIED_sum_and_reset, (&dadder, tracked_view, encoded_words), out)
        implies out.0 == out.1@.2.last() by {}

    // Name the remaining re-exported spec helpers from `crate::atomics`.
    let _b1: bool = binary64_add_result(0u64, 0u64, 0u64);
    let _b2: bool = binary64_div_result(0u64, 0u64, 0u64);
    let _b3: bool = binary64_integer_result(0int, 0u64);
    let _b4: bool = binary64_is_finite(0u64);
    let _b5: bool = binary64_min_result(0u64, 0u64, 0u64);
    let _b6: bool = binary64_max_result(0u64, 0u64, 0u64);
    let _s1: bool = sum_step(0.0f64, 0.0f64, 0.0f64);
    let _s2: bool = min_step(0.0f64, 0.0f64, 0.0f64);
    let _s3: bool = max_step(0.0f64, 0.0f64, 0.0f64);
    let _s4: nat = finite_count(Seq::empty());
}

} // verus!
