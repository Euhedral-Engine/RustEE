# `euhedral-graph` Work Pool Lifecycle: The Waits in Between

See the crate's [architecture](architecture.md) for the parts named here.

```mermaid
sequenceDiagram
  participant R as WorkPool router
  participant S as WorkSource
  participant W as Lattice worker
  participant C as HostCell
  participant D as Host thread or<br/>timeline callback

  alt waits for a marker, a retirement or a deadline
    W->>R: offer_by_hash()
    R->>S: the queue
    S->>S: pop, not ready:<br/>into the lane's heap<br/>or the deadline heap
    Note over S: held until the marker is reached,<br/>the slot has arrived (the callback<br/>stores its status),<br/>or the time has come
    S-->>W: a later visit finds<br/>the heap top ready
  else waits for host work
    W->>C: frame parked<br/>in the HostCell
    D->>C: HostFire fire()
    C->>R: the resume closure:<br/>offer_by_hash()
    R->>S: the queue
    S-->>W: frame, at the next visit
  end
```

A frame waits for a **marker** when it follows a stage's timeline work, for a **retirement**
when a completion edge or the end of the quantum armed one (it waits in the lane's heap at the
stage's marker for a completion edge, or at the lane's last issued marker for the quantum's end,
and is ready once the callback has filled the slot), for a **deadline** when a stage asked to be
retried (it is also released when any lane makes progress), and for **host work** when a stage
returned a host completion. A host handle dropped without firing fails the quantum.

