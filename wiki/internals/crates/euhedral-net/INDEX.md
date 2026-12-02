# `euhedral-net` (Layer 5)

[`euhedral-net`](../../../../euhedral-net/src/lib.rs) sits at Layer 5 with `#![forbid(unsafe_code)]` (`unsafe_code = "deny"` in `Cargo.toml` and `#![forbid(unsafe_code)]` in `src/lib.rs`), building on `euhedral-io`, `euhedral-graph`, `euhedral-core`, `euhedral-data-structures`, `euhedral-hashing`, `bytes`, `rustls` + `aws-lc-rs` (feature `tls`), and `quinn-proto` (feature `http3`). All OS `unsafe` socket, vectored, UDP, and Linux `SOL_TLS` operations live down in Layer 4 (`euhedral-io`), while `euhedral-net` implements pure sans-IO HTTP/1.1, HTTP/2 (HPACK), HTTP/3 (QPACK), and RFC 1035/EDNS0 DNS codecs plus lock-free server and client runtimes.

## Sub-pages

| Page | Coverage |
|---|---|
| [Pieces, `HttpFrame<C>` & `Station`](pieces-frames-and-station.md) | Zero-copy `Piece` (`from_owned_memory` bridge), `PieceChain`, `BufferPool`, `KnownHeader` & recycled `HeaderList`, 64-byte L1 `#[repr(C)] HttpFrame<C>` layout & `FrameManager::get()` checkout rule, 4 `CommunicationMethod` shapes, `OutboundCmd` vs. `ControlInbox`, `StreamCredit` cross-worker wakeup, and `Station` / `Post`. |
| [Protocol Engines & TLS / kTLS](protocol-engines-and-tls.md) | Sans-IO split-invariant HTTP/1.1 (`RequestParser`/`ResponseParser`, smuggling refusals, `ChunkedDecoder`, vectored writer), HTTP/2 (`Slab` + `U32SlotMap` + `ListHead`, HPACK, signed `i32` windows, decoupled recv windows, `H2FloodConfig`), HTTP/3 (`quinn-proto` handle sync, `poll_endpoint_events` pump, `IndexedHeap<Instant>` timer multiplexing, QPACK, `>=` `GOAWAY`), and 5-state Linux `SOL_TLS` cutover & `KeyUpdate` retirement. |
| [Server, Client & Async DNS](server-client-and-dns.md) | `EuhedralHttpServer<H>` (`ConnectionSharding`, `catch_unwind` `ErrorReplyFormatter`, 4-phase `StopPolicy`), `EuhedralHttpClient<P>` (`ConnectionPool` origin isolation, `CleanH1Conn` typestate, `RedirectSanitizer`, zero-policy `RetryPolicy`, `ByteRange` / `ContentRange`), and `AsyncDnsResolver` (`min_visited_offset` pointer-loop defense, `TC=1` TCP fallback). |
