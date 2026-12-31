# Frame ownership

A frame owner holds one allocation. Type erasure and compact-pointer storage retain its address
and provenance. Reconstructing the typed owner requires the original concrete frame type. A failed
owning downcast gives the caller the same owner, with the allocation still live.

## Checked operations

- The pointer casts used by frame allocation, erased access, compact-pointer conversion and
  typed unboxing preserve the address and provenance. After erasure, compact-pointer conversion,
  refusal, and a successful recovery, the client can use its original initialized typed
  permission to read the payload or consume the permission at the typed terminal handoff.
  The checked casts and downcast move the permission through the relevant branch.
- The owning downcast routes the original owner into either the success or refusal branch,
  according to the concrete-type decision. The refusal client requests a different type
  and keeps the permission for the original allocation. The normal, recycle, and error
  handoffs move the original permission to the modeled recipient before dispatch. The
  error handoff also preserves the supplied error.
- The success constructor used by the default execution of DummyFrame and BenchmarkFrame
  returns `Ok(())`.
- The compact execution result uses address zero for success and address one for
  cancellation. Every other address goes to the failure recovery callback. The destructor calls
  its release callback only for a failure address. Both paths pass the original pointer to
  the callback. The recovery and release endpoints require a supplied initialized permission
  for that exact failure pointer and consume it. Compact word storage and the branch that
  selects either endpoint remain native.

## Native boundaries

The trusted `box_owner` adapter covers only `Box::into_raw` and `Box::from_raw`.
Exposure produces the original non-null, aligned pointer and an initialized, sealed
`BoxOwner` for that allocation. Recovery consumes that token, requires the same typed
pointer, and returns the currently recorded payload. The tracked borrow only exposes
read permission. Native mutable borrows are outside this payload model. The proof clients
preserve a payload through moves with no intervening mutation. The frame round-trip
client starts from a Box, crosses the typed and
erased handles and compact word, then recovers that Box. A second recovery with the
same permission is rejected as a use after move.

The `repr(C)` prefix layout, frame-header and body borrows, and runtime ownership while
the raw word is stored remain native Rust boundaries.
The concrete type decision relies on `TypeId` and the immutable per-type vtable created
at allocation. Each vtable slot must point to the shim instantiated with the exact type used to allocate the
frame. Each consuming call selects its corresponding slot, suppresses the original owner's
destructor where needed, and passes its original pointer and error. The verifier checks
the handoff after slot selection. The proof recipient consumes the permission to recover
the matching Box. The native shim instead constructs the selected typed frame and calls
its lifecycle method. Vtable identity, `ManuallyDrop` and `forget` destructor suppression,
and unwinding remain native.
The verifier checks which result callback receives the failure pointer. The failure client starts from an aligned Box and uses its single permission in either
recovery path. The native destructor drops the recovered Box.

The shared operation bodies live in `src/frames/ownership.rs` and are called by
`src/frames/mod.rs`. The clients in `tests/unit/frames/ownership_proofs.rs` check composition.
Existing native tests exercise downcast, frame layout and cross-thread transfer,
boxing and recycling, unwind cleanup, and raw result round trips and disposal.
