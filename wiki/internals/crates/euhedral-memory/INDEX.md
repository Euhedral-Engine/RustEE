# `euhedral-memory` (Layer 5)

[`euhedral-memory`](../../../../euhedral-memory/src/lib.rs) sits at Layer 5, building on `euhedral-core`, `euhedral-graph`, `euhedral-hardware-utils`, `euhedral-data-structures`, and `euhedral-hashing` (plus runtime `libc`/`windows-sys` dynamic loading under feature `cuda`). It cleanly separates **policy-free accounting and residency planning** (`Planner`, `admit`, `SlotArena`, `ScratchArena`, `TierPool`, `Mover` -- none of which touches an allocator or blocks) from **physical allocation backends and driver call deferral** (`Backend`, `Reaper`, `cuda::*`, `DeferredCalls`, `FakePinnedHost`) and **host-accessible DMA/I/O memory loans** (`IoMemory`, `HostSlotLease`, `HostAllocation`).

## Sub-pages

| Page | Coverage |
|---|---|
| [Planner, Admission, Arenas & Tiers](planner-admission-and-tiers.md) | Lock-free `Planner` (`LocationSpec`, generation-tagged `OwnerId`, `Scope`, RAII `Claim`, `Elastic` & `GiveBacks`), `admit` & `PlanItem::tiered` (`Reservation`), `SlotArena`/`ScratchArena`, and `TierPool`/`Mover` async copies (`Moves` pump key frame, dual-claim move invariant). |
| [Backends, CUDA Driver & `DeferredCalls`](backends-cuda-and-deferral.md) | `Backend` & single-consumer `Reaper`, shared runtime-loaded `cuda::Driver` & primary-context `Device`, `DeviceMemory` / `StreamPool` / `Vmm` / `PinnedHost`, CUDA context-stall measurements & `DeferredCalls` (`WeakDeferral`, `Bounds`, OOM `Ticket::run_through`), `FakePinnedHost`, and `IoMemory` host wrappers. |
