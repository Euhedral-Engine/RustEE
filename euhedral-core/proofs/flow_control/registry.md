# Upstream registry proofs

- The production registry owner stores the incarnation supplied by the shared
  checked allocator and one immutable view owner. Both projections return the
  fields installed by construction. Native construction supplies the allocator
  result and the initialized view Arc. TLS lookup, Arc allocation identity,
  and Weak upgrade remain native.
- Worker lookup returns the first matching queue ID, or proves that the ID is
  absent. Admission appends one worker after the absent-ID check. Withdrawal
  composes lookup with swap-removal and proves which record is removed and the
  resulting roster order. The native registry holds its lifecycle mutex across
  lookup, handoff, and roster update.
- Worker queue construction derives one growing MPSC session that matches the
  producer and consumer it returns. It supplies the initial observer, budget,
  consumer head, and the local views needed to start checked operations.
  Registry queue construction derives a peer observer and a disjoint credit
  share for registry offers. Each share retains the same session identity.
  The registry reserve is the lesser of the requested credits and total
  credits. Both constructor contracts expose the initial credit formula from
  the lower queue, including its rounded chunk size. Callers must prove enough
  credits for planned offers, including
  two credits per seeded or broadcast entry.
- The roster owns the worker vector and an erased map of publication
  witnesses. Construction starts with an empty matching map. Verified append
  stores the new worker's witness, withdrawal moves the last worker's witness
  alongside the worker, and fan-out updates the stored map in place. Each
  fan-out receipt identifies the entry and matching MPSC session. Each offer
  preserves that worker's session and observer, debits two credits, and
  advances its view. Registration publishes the compacted handle list before
  appending the worker. The seed loop requires two credits per retained handle,
  supplies one receipt per entry, and moves the remaining share into the
  roster. Native TLS and lock entry still need to deliver the constructor's
  witness to registration and establish the roster invariant across callers.
- Native registry callbacks prepare entries and sample completion outside the
  lifecycle lock. Queue IDs identify prepared fan-out entries. Retained
  registration objects identify seeds even when the same handle was added
  more than once. The roster publishes only to its current members, in roster
  order. Registration remains pending until its current seed list is ready.
  Each seed is checked for completion outside the lock, including when a
  different thread owns the compaction scan.
  Compaction excludes overlapping scans, removes only the completed entries
  in its captured prefix, and releases their ownership outside the lock. The
  stored witness proof starts at the prepared publication boundary.
- A wake call publishes one SC increment to its registry epoch. A drain
  iteration claims the slot, installs the exact snapshot removed from its
  mailbox, and evaluates the wake decision against the first epoch observation.
  The release is followed by an SC fence and an epoch recheck. If the epoch
  still equals the served value, the same thread checks the SC mailbox after
  both the fence and the epoch recheck. Mailbox publication and recheck identify
  that same mailbox location. The iteration stops on a failed claim or on an
  unchanged epoch and empty mailbox observation.
- Under the per-registry bound of at most `u64::MAX` wake calls, an observed
  epoch equals its modification timestamp minus the initial timestamp. If a
  publisher's failed claim observes the slot held before a later release,
  the trusted `recheck_after_publication` axiom in
  [full_fence/verus/proofs.rs](../../../euhedral-weak-memory/src/atomic_weak/full_fence/verus/proofs.rs#L83)
  requires that release's post-fence epoch
  recheck to observe the publication or a later increment. Equal bounded
  served and rechecked epoch values identify the same modification. The
  proof does not impose a runtime call limit. OS thread unparking and the
  cross-thread liveness of retrying drains remain outside this proof.
