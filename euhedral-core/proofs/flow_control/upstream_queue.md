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

The queue proves the session used by each endpoint. The worker's native
service dispatch still carries entry provenance through its pending and
shuffle storage. The loop proof takes the dispatch return bound as a callback
contract, and the built-in interceptor's exclusion protocol is a separate
obligation.
