# Upstream queue scheduling

The live bucket planner divides positive demand by a positive target, clamps the
number of buckets to the available handle count, and rounds up the per-bucket
budget. Each successful acquisition consumes its assigned budget from the
remaining demand. A positive remaining budget and positive bucket make strict
progress on that acquisition.

Pull observations keep a stopped handle, or one with no delivered frames, for
the next request. An unknown result preserves the previous productivity
classification. Reclassification increments the nonproductive count when a
productive handle becomes nonproductive and decrements it toward zero for the
reverse transition. An empty pull without a stop takes its classification from
observed pushes. A reported positive pull classifies the handle as productive.
A pending stopped handle takes precedence over an incoming unstopped handle.

A contention sample is the floor of failed acquisitions times the scale divided
by attempts. With positive attempts and failures at most attempts, the sample
lies within the accumulator's scale.

Shuffle selects an in-range index for each nonempty window using the high word
of the seed and window-length product.

A service acquisition spends one bucket before calling the handle. The service
loop preserves the bound on delivered frames plus remaining demand across
retries and misses, and across successful iterations whose callback returns
at most its assigned budget. A successful acquisition strictly decreases a
positive remaining budget. The loop uses the worker's current handle count
for the miss limit. Exact diagnostic totals require representable sums.

Claim keys are allocated from the persistent claim identity allocator. Minting
preserves the key identity and ownership checks compare that identity exactly.
The built-in release validates and consumes the claim before giving back the
interceptor's hold. The queue finalizer passes the claim to the same entry's
release callback, then preserves or replaces the pending entry and returns the
exact displaced entry for shuffle. The claim identity describes origin. The
handle's acquisition and release protocol supplies exclusive access.

The queue constructor binds its worker's producer and consumer to the same
growing publication session. The worker keeps the session and both observation
views with the queue endpoints. A successful poll authenticates the received
entry in that session, and a return publication authenticates the offered
entry in the same session, spending two units of the publication budget.

The dequeued entry retains its receipt while held for a later request or
shuffled. Updating productivity preserves both the handle and the receipt.
Release preserves provenance for both the pending and returned entries.
Shuffle selection preserves provenance for the removed entry and the remaining
window. Return publication requires that provenance for the same session and
publishes the resulting entry with its updated productivity.

The checked selector takes the preferred entry for a request or polls the
queue, retires completed entries, and acquires a claim for the exact selected
handle. An acquisition failure keeps the selected entry in the shuffle window.
A full window or a poll that finds no entry flushes the current window. The
flush trace pairs each original entry with its authenticated publication.

Dispatch spends demand only on a successful acquisition. It records an
attempt on success or contention, and records a failure only on contention.
Return consumes the paired claim through the selected handle's release
callback and either holds or buffers the exact entry. The native unwind guard
runs the same return operation.

The service loop takes the dispatch return bound as a callback contract.
Native handle callbacks must preserve claim identity and return at most their
assigned demand. The interceptor's exclusion protocol and the finite
publication budget are separate obligations.
