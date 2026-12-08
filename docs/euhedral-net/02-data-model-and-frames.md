# Data model and frames

This page describes how `euhedral-net` represents payloads, headers, lattice frames, ready queues, and stream waiters. Arrows in the diagram show ownership movement and signal flow from producers to `ControlPlaneLattice` workers.

## Zero-copy payloads and headers

`Piece` wraps a reference-counted `bytes::Bytes` slice. Cloning, slicing, and splitting a `Piece` copy no payload bytes. `Piece::from_owned_memory` accepts any `euhedral_io::IoMemory` value through `OwnedSlice::from_io_memory`.

`PieceChain` stores up to two `Piece` values inline and spills extra segments into a `Vec<Piece>`. Pushing an empty `Piece` is a no-op so empty chunks never reach the wire. `PieceChain::drain_into_vectored` moves slices straight into `euhedral_io::VectoredBuf` for scatter-gather writes.

`BufferPool` carves frozen `Piece` slices from reusable `BytesMut` slabs inside a single-owner connection source.

`RequestHead`, `ResponseHead`, and `HeaderList` store standard headers as one-byte `KnownHeader` discriminants. Custom header names (`CustomHeaderName`) and values (`HeaderValue`) slice receive `Piece`s without copying. Sensitive values (`Authorization`, `Proxy-Authorization`, `Cookie`, `Set-Cookie`, or caller-marked fields) carry `is_sensitive()` so HPACK and QPACK never index them and redirects strip them.

## `HttpFrame` and `CommunicationMethod`

`CommunicationMethod` selects request and response cardinality across HTTP/1.1, HTTP/2, and HTTP/3:

- `SingleResponse`: complete request body to one response.
- `ClientStream`: incremental request pieces to one response.
- `ServerStream`: complete request body to incremental response pieces.
- `Bidi`: incremental request pieces and incremental response pieces.

`HttpFrame<C>` uses `#[repr(C)]` so `HttpFrameHot` (`method`, `inbound_tag`, `flags`, `consumed_bytes`, `stream_token`) and a thin context `C` sit in the first 64-byte cache line right after `FrameHead`. A compile-time `offset_of!` assertion enforces this layout.

Connection sources recycle `TypedFrame<HttpFrame<H>>` from a `FrameManager` via `FrameManager::get()`. Each checkout overwrites the full `FrameHeader` with `FrameHeader::with_kill_switch(stream_id_hash, Some(kill_switch))` and calls `randomize_hash` only when `!ordered`.

`StreamToken` packs a connection identifier and stream generation into 8 bytes so outbound commands and credit wakeups identify their target stream without hash maps.

## Ready queues, stations, and `ClaimCell` waiters

```mermaid
flowchart LR
    subgraph Producers["External and protocol producers"]
        Source["Source key execution (TcpConnSource / ClientConnSource / Station)"]
        Handles["Waiter handles (CancelHandle / DrainHandle / PeerEofHandle / StreamTxBudget)"]
        IoPost["IoFrame or Post completion"]
    end

    subgraph Queues["Per-source queues (station.rs / frame.rs)"]
        Inbox["ControlInbox / Station MpscQueue + Timeouts"]
        Slot["ClaimCell inline waiter slot + atomic flag"]
        Weak["WeakReadySink (weak ref to ReadyQueue)"]
        Ready["ReadyQueue (PointerMpscQueue + peeked in SourceCell + ClosableCount)"]
        Key["KeySlot (single reusable Key frame)"]
    end

    subgraph Workers["ControlPlaneLattice"]
        Pull["pull(consumer, stop, demand)"]
        Req["request(demand) via fast_receiver()"]
    end

    IoPost -->|"post event"| Inbox
    Source -->|"emit ready FrameBox"| Ready
    Handles -->|"register or trigger"| Slot
    Slot -->|"offer woken FrameBox"| Weak
    Weak -->|"upgrade and offer"| Ready
    Ready -->|"unordered frames until stop()"| Pull
    Ready -->|"ordered + unordered frames"| Req
    Inbox -.->|"if remaining demand > 0"| Key
    Key -->|"push when work or timer due"| Req
```

Solid arrows show frame or event handoff. The dashed arrow shows conditional key dispatch when inbox events or timeouts are due after ready frames drain.

## Data and waiter contracts

| Component | Storage | Thread safety and contract |
|---|---|---|
| `ReadyQueue` | `PointerMpscQueue<FrameBox>`, `SourceCell<ReadyFrames>` (`peeked`), `ClosableCount` | Multi-producer `offer` returns `Err(frame)` untouched once finishing. `pull` retains the first frame matching `stop(&frame)` in `peeked`. `finish` drains queued frames before completing downstream. |
| `WeakReadySink` | `Weak<ReadyQueue>` | Implements `FrameSink`. Breaks reference cycles between undrained frames in `ReadyQueue` and handles stored inside those frames. Returns `Err(frame)` once dropped. |
| `Station<T>` | `MpscQueue<T::Event>`, `Timeouts<T::Event>`, `ReadyQueue`, `KeySlot<Key<T>>` | Reusable actor `LatticeSource` backing `TcpListenerSource`, `ClientCoordinator`, and `DnsActor`. `Key::execute` checks `is_finishing()` before popping each event. `Post<T>::drop` posts its event if dropped unexecuted. |
| `FrameNotifySlot` | `Arc<AtomicBool>` + `ClaimCell<Option<FrameBox>>` + `Option<Arc<dyn FrameSink>>` | Backs `CancelHandle`, `DrainHandle`, and `PeerEofHandle` with zero heap queue allocation. Uses `SeqCst` Dekker handoff between `register` and `trigger`. |
| `StreamTxBudget` | `AtomicUsize` `unsent_bytes`, `AtomicBool` `closed`, `ClaimCell<Option<(usize, FrameBox)>>` | Enforces per-stream TX byte caps on `ServerStreamSender`. Stores threshold and wakeup frame atomically together so concurrent `release` and re-arm never mismatch. |
| `StreamCredit` | `AtomicU32` `recycled_bytes` + `AtomicBool` `credit_queued` | `HttpFrame::do_finally` credits consumed bytes. Crossing the window threshold sends `ControlEvent::StreamCreditReplenished { token }` to the non-refusable `ControlInbox`. |

## Implementation anchors

- [piece](../../euhedral-net/src/piece.rs): `Piece`, `PieceChain`, and `BufferPool`.
- [message](../../euhedral-net/src/message.rs): `KnownHeader`, `HeaderList`, `RequestHead`, `ResponseHead`, `ByteRange`, `ContentRange`, and `RetryAfter`.
- [frame](../../euhedral-net/src/frame.rs): `HttpFrame`, `CommunicationMethod`, `StreamToken`, `StreamCredit`, `FrameNotifySlot`, `CancelHandle`, `DrainHandle`, `PeerEofHandle`, `StreamTxBudget`, `ServerResponder`, `DetachedResponder`, `ServerStreamSender`, `ClientStreamHandle`, and `StreamSourceHandle`.
- [station](../../euhedral-net/src/station.rs): `ReadyQueue`, `WeakReadySink`, `Station<T>`, `Drive`, and `Post<T>`.
- [timeouts](../../euhedral-net/src/timeouts.rs): per-source `Timeouts<E>` min-heap and `Timer`.
- [error](../../euhedral-net/src/error.rs): `ProtocolError`, `Refused`, `RefuseReason`, and `ErrorReplyFormatter`.

This page omits server connection lifecycles, client pooling, and wire codec state machines. See [server architecture](03-server-architecture.md), [client architecture](04-client-architecture.md), and [protocols and TLS](05-protocols-and-tls.md).
