# Owned state

A verified [`Owned`](../../src/sync/owned.rs) caller holds an [`OwnedPermission`](../../src/sync/mod.rs) for the cell
and a thread view. Each access requires the caller's view to include the prior
owner's access. Reads use a positive share and writes require the full
permission. A write callback's result and final mutable reference value agree
with the returned proof state. Each access supplies the view for the next handoff,
and `get` is proven `no_unwind`.

The [handoff proof](../../tests/unit/sync/owned/handoff.rs) starts with a
new cell. Its owner stores a value and splits permission between two readers.
Both the copy and callback reads return the stored value. Recombining the
shares requires a view covering both reads. The next write callback returns
the old value and the following read returns the replacement.

Plain Rust callers establish the ordering required by the safety contract.
During a write, access goes through the callback's reference, including access
on the same thread. The [raw cell boundary](../../src/sync/owned/trusted.rs) translates
permissions into Rust references. It relies on native `UnsafeCell` access,
Rust destruction and borrow lifetimes, and the [thread-view contracts](../../../euhedral-weak-memory/PROOFS.md).
The [runtime tests](../../tests/public_api.rs) exercise ordered handoff in both
directions, copy access, and destruction when a callback unwinds. Single-threaded
Miri runs the callback-unwind destruction case against the native cell.
