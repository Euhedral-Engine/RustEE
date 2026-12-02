# Concurrency & Synchronization

RustEE bans mutexes, read-write locks, condition variables, channels, parks, sleeps, yields, and spin loops on every per-frame, per-offer, per-pull, per-request, per-completion, and periodic-tick path. Exclusivity and happens-before ordering come instead from three mechanisms: single-owner move types (`FrameBox`, `Stream`), try-claim cells paired with `SeqCst` Dekker wakeups (`SourceCell`, `ClaimCell`, `UpstreamInterceptor::wip`), and per-reader queue-fed thread-local views (`Cell<T>` / `Views`) that replace garbage-collected volatile references without read-side atomics or epoch barriers.

## Sub-pages

| Page | Coverage |
|---|---|
| [Lock Policy & HotScope](lock-policy-and-hot-scope.md) | Hot/tick/lifecycle classification, `LifecycleMutex` and `LifecycleRwLock`, `HotScope` debug abort guard, [`clippy.toml`](../../../clippy.toml) disallow lists, and [`lock_scanner.rs`](../../../euhedral-core/tests/lock_scanner.rs) audit rules. |
| [Synchronization Primitives](synchronization-primitives.md) | Implementation and memory-ordering contracts for `SourceCell`, `ClaimCell`, `DownstreamSlot`, `KeySlot` / `KeyPacing`, `Mailbox`, `TaskPool`, `TakeAllStack`, and `Owned<T>`. |
| [Cells & Views](cells-and-views.md) | How changing control-plane state (`RoutingState`, `CacheRef`, `ParentRef`, `Lake` generations) reaches workers with zero read-side locks or atomic RMWs. |
