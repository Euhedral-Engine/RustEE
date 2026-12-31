# Step and pipeline frames

A worker owns a step frame while deciding its next action. An accepted offer transfers
that ownership to the sink. Refusal returns ownership to the current worker, which
classifies the abandonment and retires the frame.

| Production operation | Release-used proof and guarantee |
| --- | --- |
| `StepFrame::do_finally` | `step/transfer.rs::dispatch` transfers the dead frame to abandonment or uses the live decision's returned frame and payload for the chosen advance, park or finish callback. |
| `StepFrame::advance` | `step/transfer.rs::settle_offer` passes the value carried by `Err` to the refusal handler. The `Ok` branch returns directly. |
| `StepFrame::finish` and `recycle` | `step/terminal.rs` passes the terminal value through extraction, calls recycle with the resulting frame, and delivers the extracted report payload after either represented recycle result. The native recycle callback yields the report payload together with the recycle result, including a caught panic. Recycle passes the reset callback's output to the pool callback. |
| `ChainStep::run` and `passes` | `pipeline/payload.rs` propagates a predecessor's error or rejection. It consults the receiving filter at the adjacent stage, passes present values to their filter, and passes the extracted input to the transform. A transform writes its successful output and leaves the output slot unchanged on a missing input or an error. |
| `PipelineStepper::next_step` | `pipeline/transition.rs::transition` prioritizes cancellation over filtering. An unfiltered, uncanceled final stage succeeds. An advance increments the stage once and stays in bounds. |
| `PipelineStepper::next_step`, `routing_hash_of`, `reset` and `PipelineBuilder::append` / `compose_reading` | `pipeline/routing.rs` preserves an explicit target policy, uses the default when leaving a routed stage, and maps a routed builder stage to unordered. Stage and builder seeds use wrapping offsets. Rewind calls the root-policy callback only away from stage zero, resets the stage, and returns the saved first hash. |
| `PipelineStepper::abandon` and `after_recycle` | `pipeline/report.rs::report` invokes completion using the receipt returned by publication. With no slot, completion uses the original value directly. Native abandonment supplies cancellation. |
| `PipelineStepper::reset` | The native path abandons any outstanding report, restores routing and clears the chain before `pipeline/transition.rs::clear_disposition` clears both flags. |

The transition requires an in-bounds current stage. Composition appends a consumer
stage, construction starts at stage zero, and reuse rewinds to zero. The Verus client
in `tests/unit/frames/pipeline_proof.rs` composes release-used operations across two
stages, checking payload transformation, filtering, bounded advance and final success.
Other clients check a represented recycle panic and completion without an outcome slot.

Reporting requires the receipt from the recycle or publication callback. Reversing
either order fails the receiving callback's precondition even when the test payload
implements `Copy`. When there is no outcome slot, the original completion satisfies
that precondition without a publication receipt.

Callback contracts cover sequencing through normal callback returns. Native boundaries
include erased sink calls and downcasts, user stage and callback bodies, recursive
chain access and clearing, header setters, hash mixing, topology reads, reporter and
pool internals, and unwind catching and resumption. The sink contract supplies refused
frame identity. The downcast checks the type. The native adapters supply the callbacks
that implement these effects. Their wiring is outside the
Verus root.
