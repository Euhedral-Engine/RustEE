# End-to-End Application Wiring

A complete RustEE service snaps together five components without helper threads, channels, or hot-path locks:

1. [`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs) pins one worker per CPU and schedules frames.
2. [`AsyncIo`](../../euhedral-io/src/lib.rs) and [`Completions`](../../euhedral-graph/src/completions.rs) attach as upstream `LatticeSource`s so workers reap OS and timer/device readiness as frames.
3. [`Lake`](../../euhedral-graph/src/lake.rs) gates frame admission by active work units (`UnitGuard`), while [`StageGraph`](../../euhedral-graph/src/stage_graph.rs) runs pooled per-request DAGs (`Quantum`) and hands `Quantum` by value to `retire`.
4. [`EuhedralHttpServer`](../../euhedral-net/src/server/mod.rs) accepts HTTP/1.1, HTTP/2, and HTTP/3 streams and dispatches `HttpService::execute_frame` on lattice workers.

## Complete Startup-to-Shutdown Skeleton

```rust,no_run
use std::{num::NonZeroUsize, sync::{Arc, atomic::{AtomicBool, Ordering}}, time::Duration};
use euhedral_core::{config::LatticeConfig, control_plane::ControlPlaneLattice, generics::LatticeSource};
use euhedral_core::frames::{FrameError, FrameHeader, RunnableFrame};
use euhedral_graph::{
    Completions, DEFAULT_RETRY_BACKSTOP, DeviceQueue, GraphRuntime, Lake, LanePool, QuantumOutcome,
    QueueId, RetryCounts, Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageSpec,
    Submitted, UnitGuard,
};
use euhedral_io::AsyncIo;
use euhedral_net::{
    CommunicationMethod, EuhedralHttpServer, HttpServerConfig, HttpService, PieceChain,
    ProtocolError, RequestHead, ResponseHead, RouteDecision, ServerInbound, ServerResponder,
    ServerStreamSender,
};

#[derive(Debug)]
struct HostLane(QueueId);
impl DeviceQueue for HostLane {
    fn id(&self) -> QueueId { self.0 }
    fn completed(&self) -> u64 { 0 }
    fn name(&self) -> &str { "host" }
}

struct Quantum { _unit: UnitGuard, sender: ServerStreamSender, body: PieceChain }
struct EchoStage;
impl Stage<Quantum> for EchoStage {
    fn run(&self, _q: &Quantum, _cx: &StageCx<'_>) -> Result<Submitted, StageError> { Ok(Submitted::done()) }
}

#[derive(Clone)]
struct AppService { lake: Arc<Lake>, graph: Arc<StageGraph<Quantum>> }
impl HttpService for AppService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle { method: CommunicationMethod::ServerStream, ordered: false, max_body_bytes: Some(64 << 10) }
    }
    fn execute_frame(&self, _h: &mut FrameHeader, _m: CommunicationMethod, inbound: &mut ServerInbound, resp: &mut ServerResponder) -> Result<(), FrameError> {
        if let ServerInbound::Request { body, .. } = inbound {
            let unit = self.lake.admit().map_err(FrameError::failed)?;
            let sender = resp.open_stream(ResponseHead::new(200)).map_err(|r| FrameError::failed(r.reason))?;
            let kill = sender.cancel_handle().kill_switch().clone();
            let q = Quantum { _unit: unit, sender, body: std::mem::take(body) };
            drop(self.graph.start(q, kill, None).map_err(|e| FrameError::failed(e.error))?);
        }
        Ok(())
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let lattice = ControlPlaneLattice::new(LatticeConfig::default()).map_err(|e| format!("{e:?}"))?;
    let (io, lanes) = (AsyncIo::open()?, Arc::new(LanePool::new(vec![Arc::new(HostLane(QueueId::next()))])));
    let completions = Completions::new(&lanes);
    lattice.add_upstream(io.clone()).map_err(|e| format!("{e:?}"))?;
    lattice.add_upstream(completions.clone()).map_err(|e| format!("{e:?}"))?;

    let lake = Lake::new(lattice.clone(), NonZeroUsize::new(4).unwrap(), Duration::from_secs(1));
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec { name: "echo", ordered: None, lanes: vec![] });
    let runtime = GraphRuntime { stages: lake.clone(), completions: completions.clone(), lanes: lanes.clone(), retries: Arc::new(RetryCounts::default()), retry_backstop: DEFAULT_RETRY_BACKSTOP };
    let graph = StageGraph::new(spec, vec![Arc::new(EchoStage)], runtime, |q: Quantum, out| {
        if out == QuantumOutcome::Completed && q.sender.send_pieces(q.body).is_ok() { let _ = q.sender.complete(); }
        else { let _ = q.sender.reset(ProtocolError::InternalError); }
    })?;

    let cfg = HttpServerConfig { tcp_bind: Some("127.0.0.1:0".parse()?), ..HttpServerConfig::default() };
    let server = EuhedralHttpServer::serve(cfg, &lattice, &io, &completions, AppService { lake: lake.clone(), graph: graph.clone() })?;

    let (stopped, done) = { let f = Arc::new(AtomicBool::new(false)); (f.clone(), f) };
    server.stop(RunnableFrame::new(1, Arc::new(move || done.store(true, Ordering::Release))).into_box());
    while !stopped.load(Ordering::Acquire) { std::thread::sleep(Duration::from_millis(1)); }
    lake.complete_gracefully();
    while graph.live() > 0 || completions.pending() > 0 || io.pending() > 0 { std::thread::sleep(Duration::from_millis(1)); }
    completions.complete();
    io.complete();
    while !lattice.is_drained() { std::thread::sleep(Duration::from_millis(1)); }
    lattice.close();
    drop((graph, lanes));
    Ok(())
}
```

## Wiring Invariants to Preserve

- **Attach `io` and `completions` before `serve()`:** `EuhedralHttpServer::serve` assumes `AsyncIo` and `Completions` are already polled by `lattice` workers.
- **Keep `lanes` alive until `completions.complete()`:** `Completions::new(&lanes)` holds `Weak<LanePool>`. If using a GPU pool (`euhedral_gpu::open_shared_lanes`), pass `&shared.queues` and keep `shared` alive past step 2 of shutdown (see [`memory-and-gpu/device-lifecycle-and-testing.md`](memory-and-gpu/device-lifecycle-and-testing.md)).
- **Bind stream cancellation to quantum `kill`:** Passing `sender.cancel_handle().kill_switch().clone()` into `StageGraph::start` aborts unrun stages automatically if the client disconnects or sends `RST_STREAM` / `STOP_SENDING`, while dropping the returned `QuantumRef` immediately lets the quantum retire as soon as its stages finish.
- **Drain outward-in on shutdown:** Stop intake at the edge (`server.stop`), close `lake` admission and wait for `graph.live() == 0`, `completions.pending() == 0`, and `io.pending() == 0`, complete `completions` and `io`, await `lattice.is_drained()`, and only then call `lattice.close()` and drop `lanes`.
