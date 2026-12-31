# Frame ownership and defaults

Frame ownership is exclusive. Moving a frame transfers that ownership.
Borrowing the header or body leaves ownership with the frame handle.

## Default Frame methods

| Method | Default behavior |
| --- | --- |
| `execute` | Returns `Ok(())` without changing the body or header. |
| `do_finally` | Passes the same typed frame to `Self::recycle` once. |
| `do_finally_with_error` | Ignores the error and passes the same typed frame to `Self::recycle` once. |
| `recycle` | Consumes the typed frame and lets Rust drop it. |

Both default finalizers call the frame type's override of `recycle` if it
has one. The [default method proofs](../../src/frames/verus/defaults.rs)
check that the frame pointer and its exclusive permission move together
into that call. The checks stop there. Rust supplies drop semantics.
The proofs make no claim about the effects of a custom destructor.

## Moving a frame

The [pointer operations](../../src/frames/base/ownership.rs) preserve address
and provenance across type erasure, compact storage and typed recovery.
Given the type match decision, an owning downcast returns the same frame
in the success or refusal branch. Refusal preserves the permission for
the original type, so a later matching downcast can recover the frame.

The [proofs](../../src/frames/verus/ownership.rs) track a single
permission for the initialized allocation. Recovery requires that permission
and the matching typed pointer. Recovery consumes the permission, so it
cannot be used twice. The payload is preserved across moves with no
intervening mutation. The finalization and recycling operations preserve
the pointer and permission. The error form also preserves the error up to
the selected method.

## Compact execution result

Address zero decodes to success and address one to cancellation. Neither
requires a failure allocation. For any other address the decode and disposal
operations pass the original pointer to their respective callbacks.
Recovering the boxed failure on either path consumes the same kind of
exclusive permission. The alignment of the failure allocation rules out
the cancellation address.

## Native boundaries

The [Box adapter](../../src/frames/base/box_owner.rs) trusts `Box::into_raw` to
produce a non-null, aligned pointer and an initialized permission for the
boxed value. It trusts `Box::from_raw` to recover that value given the
matching pointer and permission. The permission exposes only a shared read.

The [frame handles](../../src/frames/mod.rs) supply the concrete type
check, vtable selection, layout, borrows and storage of the raw pointer.
The [compact result](../../src/frames/base/error.rs) selects between
decoding and dropping a result. Both suppress destruction when moving a
pointer out. Source checks guard these calls. Verus does not prove the
effects of native mutation, destruction or unwinding.
