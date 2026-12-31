# Frame ownership

A frame owner holds one allocation. Type erasure and compact-pointer storage retain its address
and provenance. Reconstructing the typed owner requires the original concrete frame type. A failed
owning downcast gives the caller the same owner, with the allocation still live.

## Checked operations

- The pointer casts used by frame allocation, erased access, compact-pointer conversion and
  typed unboxing preserve the address and provenance. After erasure, compact-pointer conversion,
  refusal, and a successful recovery, the client can use its original initialized typed
  permission to read the payload.
- The owning downcast routes the original owner into either the success or refusal branch,
  according to the concrete-type decision. Erased lifecycle shims and default finalizers
  pass the original typed owner once to their selected callback. The checked callback
  contract binds the callback's effects to that exact argument.
- The default execution shared by DummyFrame and BenchmarkFrame returns success without
  inspecting or changing the frame.
- The compact execution result uses address zero for success and address one for
  cancellation. Every other address goes to the failure recovery callback. The destructor calls
  its release callback only for a failure address. Both paths pass the original pointer to
  the callback. The client composes the decoder and release selector with callbacks that
  record the pointer they received.

## Native boundaries

The allocator, `Box::into_raw`, `Box::from_raw`, the `repr(C)` prefix layout, and typed
borrows remain native Rust boundaries. The typed pointer permission in the proof client
is supplied at entry. Native ownership rules still govern its creation and consumption.
The concrete type decision relies on `TypeId` and the immutable per-type vtable created
at allocation. The verifier checks transfer after that selection. The vtable identity,
`ManuallyDrop` and `forget` destructor suppression, and Rust unwinding remain native.
The verifier checks which result callback receives the failure pointer. The box
reconstruction and destruction inside those callbacks remain native.

The shared operation bodies live in `src/frames/ownership.rs` and are called by
`src/frames/mod.rs`. The clients in `src/frames/verus/ownership.rs` check composition.
Existing native tests exercise downcast, frame layout and cross-thread transfer,
boxing and recycling, unwind cleanup, and raw result round trips and disposal.
