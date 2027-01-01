# Interface guarantees

## Demand and delivery

A pull delivers up to its demand directly to the consumer and reports the
actual count. It takes ready frames only. It cannot wait for work, generate
frames to satisfy demand, push, or bank unused demand. It stops before the
first matching frame and leaves it in place. A partitioned source may
continue with other partitions.

A request signals demand. A source may bank, throttle or discard it,
including on reentry. Each source owns that choice.

These are contracts for implementations. The traits have no default pull
or request body. The [terminal](executors.md) requests unbounded demand.

## Shared defaults

The [default operations](../../src/generics/base/defaults.rs) share
[ownership transfers](../../src/frames/base/ownership.rs) and
[action invocation](../../src/frames/runnable/task.rs) with frames.
The [interface proof clients](../../src/generics/verus/interfaces.rs)
check the values passed to callbacks and returned to callers.

- Completion registration returns the supplied callback in `Err`. The
  default receiver runs the submitted serialization action immediately.
  Receivers coordinating source access must serialize actions outside
  active pulls and requests. That coordination belongs to the override.
  Neither endpoint advertises a direct handle by default.
- Default interceptor attachment consumes the supplied handle without
  invoking a hook. Lifecycle hooks that ignore input leave the receiver
  outside the operation. The default clone reports started, ready and
  drained, drops zero buffered frames on reset and exposes no optional
  output, placement or registry. Placement forwarding passes the original
  configuration to the clone hook and returns its result.
- The blanket pusher passes the original value to the supplied function.
  A sink supplies its own `offer` body. Given a sink that returns the
  original frame untouched on refusal, the [step settlement operation](../../src/frames/step/transfer.rs)
  passes that frame to its refusal handler.

## Native boundary

Rust owns the trait objects, reference counts, destructors and dynamic
calls. Callback contracts apply on normal return. Arbitrary overrides,
side effects inside callbacks, concurrent scheduling and the identity
guarantee required of a sink are outside these proofs.
