# Interface recommendations and proof scope

## Recommendations for pull implementations

Keep `pull` synchronous. Pass up to `demand` ready frames directly to the
consumer and return the number delivered. Do not wait for work, generate
frames to meet demand, push frames or bank unused demand.

Check `stop` before handing over each frame. Leave a matching frame in
place and stop that pull. A partitioned source may continue pulling from
other partitions.

## What implementations supply

`LatticeSource` has no default `pull` or `request`. The trait cannot enforce
the stop check. RustEE's sources honor it. The [single-use source](../ingest/single-use.md)
withholds the matching frame. The [queue](../ingest/queue.md) stops only
the affected partition.

A request signals demand for pushes. Each source may bank, throttle or
discard demand, including on reentry.

`FramePusher<T>` accepts every frame of type `T` passed to it.
`FrameSink::offer` allows refusal. The implementation must return the
same frame untouched on refusal. Receivers that coordinate source access
must provide their own serialization outside active pulls and requests.

These proofs exclude third-party implementations of methods without a
default and third-party overrides. They do not establish that a custom
source honors `stop`, a sink returns the original frame or a receiver
serializes actions.

## Checked defaults and forwarding

The [proof clients](../../src/generics/verus/interfaces.rs) check the
[shared operations](../../src/generics/base/defaults.rs) on normal return,
assuming the supplied callbacks meet their contracts.

- Default completion registration returns the supplied callback in `Err`.
  The default receiver runs the serialization action immediately.
  Neither endpoint advertises a direct handle by default.
- The default interceptor ignores attachment. Clone defaults report
  started, ready and drained, return zero on reset and expose no optional
  output, placement or registry. The forwarding operation passes the
  original configuration to the clone hook and returns its result.
- The blanket `FramePusher` implementation calls the supplied function
  with the original frame.
- Given a sink refusal containing the original frame, the
  [settlement operation](../../src/frames/base/ownership.rs) passes
  that frame to its refusal handler.

## Native boundary

Trait objects, reference counts, destructors, dynamic dispatch, callback
side effects and concurrent scheduling remain outside these proofs.
