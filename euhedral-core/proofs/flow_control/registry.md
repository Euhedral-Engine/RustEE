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
- A wake drain iteration claims the slot, installs the exact snapshot
  removed from its mailbox, and evaluates the wake decision against the first
  sampled epoch. The claim release is followed by an SC fence. If the second
  epoch sample still equals the served epoch, the same thread checks the
  mailbox after the fence. The iteration stops on a failed claim or on that
  empty mailbox observation. The receipt tracks the snapshot, both observed
  epochs, and the release, fence, and mailbox recheck events. Epoch loads are
  callback observations. Their SC event identities, wake publication ordering,
  and operating-system thread unparking remain outside this proof.
