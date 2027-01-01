// verus: proven
//! Admission owns the input until the chain receives it and its reporter.

#[cfg(verus_keep_ghost)]
use super::admission::CLOSED;
use super::admission::{Admission, Credit};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../../tests/unit/ingest/pipeline_runner/submission.rs"]
mod clients;

verus! {
type Checkout<I, S, F> = (Result<(F, S), I>, Tracked<Credit>, Ghost<u64>);

#[inline]
pub(super) fn partition<I>(index: usize, partitions: usize, data: I) -> (out: Result<I, I>)
    ensures out == if index < partitions { Ok(data) } else { Err(data) },
{
    if index < partitions { Ok(data) } else { Err(data) }
}

#[inline(always)]
fn checkout<I, S, F>(
    gate: &Admission,
    data: I,
    reporter: S,
    prepare: impl FnOnce(I, S) -> (F, S),
    Tracked(space): Tracked<Credit>,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> (out: Checkout<I, S, F>)
    requires
        gate.capacity(space, 1),
        prepare.requires((data, reporter)),
        forall|f: F, s: S| #[trigger] prepare.ensures((data, reporter), (f, s)) ==> s == reporter,
    ensures
        final(view)@.contains(old(view)@),
        out.0.is_ok() == (out.2@ < CLOSED),
        out.0.is_err() ==> out.0 == Err(data) && out.1@ == space,
        out.0 matches Ok((root, handle)) ==> gate.active(out.1@) && handle == reporter
            && prepare.ensures((data, reporter), (root, handle)),
{
    let (open, credit, prior) = gate.try_enter(Tracked(space), Tracked(view));
    if !open { return (Err(data), credit, prior); }
    (Ok(prepare(data, reporter)), credit, prior)
}

#[inline(always)]
fn settle<F, S>(sent: Result<(), F>, handle: S, discard: impl FnOnce(F)) -> (out: S)
    requires sent matches Err(f) ==> discard.requires((f,)),
    ensures out == handle, sent matches Err(f) ==> discard.ensures((f,), ()),
{
    if sent.is_ok() { return handle; }
    discard(sent.unwrap_err());
    handle
}

} // verus!

#[inline(always)]
#[verus_spec(result =>
    with Tracked(space): Tracked<Credit>, Tracked(view): Tracked<&mut ViewSeen>
        -> receipt: (Tracked<Credit>, Ghost<u64>, Ghost<Option<(F, Result<(), F>)>>)
    requires
        gate.capacity(space, 1),
        prepare.requires((data, reporter)),
        forall|f: F, s: S| #[trigger] prepare.ensures((data, reporter), (f, s))
            ==> s == reporter && offer.requires((f,)) && discard.requires((f,)),
        forall|f: F, rejected: F| #[trigger] offer.ensures((f,), Err(rejected)) ==> rejected == f,
    ensures
        final(view)@.contains(old(view)@),
        result.is_ok() == (receipt.1@ < CLOSED),
        result.is_err() ==> result == Err(data) && receipt.0@ == space && receipt.2@.is_none(),
        result.is_ok() ==> result == Ok(reporter) && gate.active(receipt.0@) && receipt.2@.is_some(),
        receipt.2@ matches Some((root, sent)) ==> {
            &&& prepare.ensures((data, reporter), (root, reporter))
            &&& offer.ensures((root,), sent)
            &&& sent.is_err() ==> sent == Err(root) && discard.ensures((root,), ())
        },
)]
pub(super) fn start<I, S, F>(
    gate: &Admission,
    data: I,
    reporter: S,
    prepare: impl FnOnce(I, S) -> (F, S),
    offer: impl FnOnce(F) -> Result<(), F>,
    discard: impl FnOnce(F),
) -> Result<S, I> {
    let (accepted, _credit, _prior) = checkout(
        gate,
        data,
        reporter,
        prepare,
        verus_exec_expr! { Tracked(space) },
        verus_exec_expr! { Tracked(view) },
    );
    proof_decl! { let ghost offered; }
    let outcome = if accepted.is_err() {
        proof! { offered = None; }
        Err(accepted.err().unwrap())
    } else {
        let (root, handle) = accepted.ok().unwrap();
        let result = offer(root);
        proof! { offered = Some((root, result)); }
        Ok(settle(result, handle, discard))
    };
    proof_with! { |= (_credit, _prior, Ghost(offered)) }
    outcome
}
