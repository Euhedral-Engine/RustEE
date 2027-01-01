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

A service acquisition spends one bucket before calling the handle. The
successful-iteration contract preserves the bound on delivered frames plus
remaining demand when the service callback returns at most its assigned budget.
The remaining budget strictly decreases on each acquisition with positive
demand. Exact diagnostic totals require representable sums.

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
