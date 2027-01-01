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
- Registered handoff selects the producer directly from the worker on the
  registry roster. Given the matching growing MPSC session, observer, budget,
  and view, the lower offer supplies an accepted publication receipt for that
  queue and item. The native roster does not carry those witnesses across
  every offer in a traversal or worker removal.
- A wake drain installs the exact snapshot taken from its mailbox, or retains
  the current snapshot on an empty observation. The epoch decision advances
  the served epoch and selects a wake for a differing epoch or for a replaced
  snapshot at a nonzero epoch. Atomic observations, the claim and final
  recheck protocol, and operating-system thread unparking remain outside these
  registry proofs.
