# Task pool

## Admission

The high bit of the gate closes admission. The remaining bits count
submitters between the successful compare-exchange and retirement of
their offer. A failed attempt retries from the returned word. A refusal
returns the wrapped task to its caller. Inline fallback invokes the
returned task. A successful submission transfers that same task to the
unbounded multi-producer queue before posting a poll signal and retiring
one offer. Closing preserves the count. The first close and the last
retirement after close wake all workers.

Each concurrent submitter needs one transferable credit out of the
63-bit capacity. Startup provides the full capacity. A submitter can split
off one unit at a time and reuse it after refusal or retirement. The first
split combines the gate and queue views. The queue requires its live
session, a current observer and two units of cycle budget per accepted
offer. These are proof prerequisites. No counter, token or budget is
added to the native path.

## Dispatch

A worker clears the poll signal while holding the consumer. A successful
poll returns the item at the old consumer position and advances it by one.
The worker releases the claim before handing that item to the runner.
A nonzero size sample posts a chain wakeup. Otherwise the holder checks
for a concurrent signal after the release fence. On an empty poll, exit
requires a closed gate, zero in-flight submissions and a subsequent zero
size observation. Size observations are samples. Exact queue size at
quiescence additionally requires the queue's idle size witness.

A worker missing its first claim posts a poll signal, marks itself parked
and attempts one more claim before parking. After an empty poll, the
worker enters the idle check only if its first claim succeeded and
shutdown is not ready. If no signal is pending, it publishes its intent
to park and rechecks the gate and signal. The SC events identify the
corresponding flag, claim and release order.
When the retry observes a claim before its holder releases, the holder's
post-fence recheck must read the contender's signal or a later write.
The retry returns its publication and failed claim evidence before the
park call. Both signal receipts agree with the same flag history. A
false recheck therefore observes a strictly later write. Clearing the
parked flag is a separate obligation after the park call returns.

Each single wake advances a wrapping cursor by one. The prior cursor
value modulo the slot count starts the scan through the first successful
parked-flag claim or the whole array. A broadcast clears every parked flag
and calls every slot's notifier.

## Consumer handoff

Construction binds the producer and reader to one live queue session.
The claim cell requires this binding and reader attachment at each
publication view. Both the first attempt and the retry establish the
acquisition facts at the worker's current view. The first successful claim
uses the initial publication. Each later claim requires a receipt from
the immediately preceding holder of this cell, identified by timestamp.
The acquired view then contains the publication view, so the reader
remains attached when the worker polls it.

Both task and empty outcomes publish the updated reader and return the
release receipt for the next successful claim. A failed attempt consumes
no receipt. The handoff proof excludes a guard released by implicit drop
and a predecessor that never returned from the poll.

## Boundaries

The native loop passes each claim result to the worker step and repeats
until that step signals exit. The claim and step are verified separately.
The step requires the claim evidence, worker view and, for a successful
reclaim, the matching predecessor receipt. The native loop does not track
these erased receipts across threads. The checked step calls the queue
poll directly and retains its transfer evidence before dispatch, idle or
exit. A failed claim continues without polling.

The native adapter allocates worker slots, validates the thread name,
boxes one-shot closures, starts named threads, records thread handles,
parks and unparks, catches panics, logs and calls shutdown on drop.
For a task that unwinds, the native runner discards the captured payload
and attempts to log the panic. It also discards an unwind from the logger
and forgets any secondary payload from a panicking payload destructor.
The [logging regression](../../tests/executor_logging.rs) checks that the
same worker continues to the next queued task. The worker-step proof
assumes the runner returns normally.

Startup diagnostics use the same native unwind containment. An invalid
thread name or a failed spawn can therefore be reported without
interrupting startup. The proof counts successful starts and closes a
pool with none. It assumes
the slot array fits its allocation and that the native callbacks honor
their contracts. It provides no fairness or termination guarantee for
contended retry, scheduling, parking or arbitrary task code.

The five callback predicates need `verifier::prophetic` because Verus
classifies callback requirements and postconditions as prophetic.
`callable` covers notifier inputs. `awakened` and `polled` tie the
notification to a worker slot. `attempted` covers the park callback
after a lost retry. `stepped` ties the poll, runner, park and exit
notifications to the corresponding branch of one worker iteration.
