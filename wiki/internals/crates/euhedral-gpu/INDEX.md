# `euhedral-gpu` (Layer 6)

[`euhedral-gpu`](../../../../euhedral-gpu/src/lib.rs) is the highest library layer (`Layer 6`), building on `euhedral-core`, `euhedral-graph`, `euhedral-memory`, `euhedral-data-structures`, and `euhedral-hashing` (plus optional `euhedral-hardware-utils` under feature `fake`, and sharing `euhedral-memory::cuda`'s single loaded `Driver` and primary-context `Device` under feature `cuda`). It exposes backend-neutral traits (`Gpu`, `Stream`, `Lane`, `Module`, `Kernel`, `Sequence`, `Graph`) where host workers never wait for the GPU, exclusivity comes from Rust's borrow checker (`&mut Stream`) or lock-free CAS rings (`Lane`, `MarkerRing`, `SharedGraphCache`), and device faults surface as sticky values rather than panics or hung continuations.

## Sub-pages

| Page | Coverage |
|---|---|
| [Streams, Shared Lanes & `MarkerRing`](streams-lanes-and-markers.md) | `DeviceQueue` (`Sync`) vs. owned `Stream` (`Send + !Sync`, `&mut`) vs. shared `Lane` (`&self`, pre-work marker reservation), `MarkerRing` + `SlotPins` `SeqCst` Dekker handshake, `Kept` buffers, `Span` (`IndexPool`), and `DeviceAttributes`. |
| [Retirement, Sticky Faults & Device Reopen](retirement-faults-and-reopen.md) | Exact-once retirement error contract, why `cuStreamAddCallback` is mandatory over `cuLaunchHostFunc`, owned MPSC retirement queue (`UNPOLLED_RETIREMENTS = 252`) vs. shared `RetireCell`, sticky `Poison` rules, and the 6-step primary-context teardown & reopen order. |
| [Modules, Graph Capture/Cache & `FakeGpu`](modules-graphs-and-fake.md) | Runtime NVRTC search & 128-bit `ModuleCache`, `Args` / `KernelOptions` / `occupancy` / `TexObject` / Hopper+ `TensorMap`, 3-pass shadow-stream `Sequence`, `GraphCache` vs. 8-way lock-free `SharedGraphCache` (including private-stream fork/join for CUDA 13.4's `cuGraphLaunch` ordering bug), and `FakeGpu` / `FakeContext`. |
