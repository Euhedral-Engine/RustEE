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

The pull result remains a callback observation. A service-level demand bound
requires the handle to honor its documented limit and report a count at most its
assigned budget. Exact attempt and diagnostic arithmetic requires representable
sums. Queue ownership, callback execution, and release claims require separate
composition with the queue and atomic receipts.
