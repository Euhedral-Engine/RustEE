# End-to-End Application Wiring

A complete RustEE service snaps together these components without helper threads, channels, or hot-path locks:

1. [`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs) pins one worker per CPU and schedules frames.
2. [`AsyncIo`](../../euhedral-io/src/lib.rs) and [`Completions`](../../euhedral-graph/src/completions.rs) attach as upstream `LatticeSource`s so workers reap OS and timer/device readiness as frames.
3. [`StageGraph`](../../euhedral-graph/src/stage_graph.rs) runs pooled per-request DAGs (`Quantum`) on a lake of its own (each quantum is one admitted unit, counted in by `start` and out when it retires) and hands `Quantum` by value to `retire`.
4. [`EuhedralHttpServer`](../../euhedral-net/src/server/mod.rs) accepts HTTP/1.1, HTTP/2, and HTTP/3 streams and dispatches `HttpService::execute_frame` on lattice workers.

## Complete Startup-to-Shutdown Skeleton

```rust,no_run
use std::{
    num::NonZeroUsize,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::Duration,
};

use euhedral_core::{
    config::LatticeConfig,
    control_plane::ControlPlaneLattice,
    frames::{FrameError, FrameHeader, RunnableFrame},
    generics::LatticeSource,
};
use euhedral_graph::{
    Completions, DEFAULT_RETRY_BACKSTOP, DeviceQueue, GraphRuntime, LanePool, QuantumOutcome,
    QueueId, RetryCounts, Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageSpec,
    Submitted,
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
    fn id(&self) -> QueueId {
        self.0
    }

    fn completed(&self) -> u64 {
        0
    }

    fn name(&self) -> &str {
        "host"
    }
}

struct Quantum {
    sender: ServerStreamSender,
    body: PieceChain,
}

struct EchoStage;

impl Stage<Quantum> for EchoStage {
    fn run(&self, _quantum: &Quantum, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        Ok(Submitted::done())
    }
}

// HTTP Server handler: open the stream and launch a Quantum.
#[derive(Clone)]
struct AppService {
    graph: Arc<StageGraph<Quantum>>,
}

impl HttpService for AppService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::ServerStream,
            ordered: false,
            max_body_bytes: Some(64 << 10),
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::Request { body, .. } = inbound {
            let sender = responder
                .open_stream(ResponseHead::new(200))
                .map_err(|rej| FrameError::failed(rej.reason))?;
            let kill = sender.cancel_handle().kill_switch().clone();
            let quantum = Quantum {
                sender,
                body: std::mem::take(body),
            };
            let qref = self
                .graph
                .start(quantum, kill, None)
                .map_err(|err| FrameError::failed(err.error))?;
            drop(qref);
        }
        Ok(())
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // 1. Lattice & I/O: start pinned worker threads and attach OS readiness.
    let lattice =
        ControlPlaneLattice::new(LatticeConfig::default()).map_err(|err| format!("{err:?}"))?;
    let io = AsyncIo::open()?;
    lattice
        .add_upstream(io.clone())
        .map_err(|err| format!("{err:?}"))?;

    // 2. Completions: wire lane readiness.
    let lanes = Arc::new(LanePool::new(vec![Arc::new(HostLane(QueueId::next()))]));
    let completions = Completions::new(&lanes);
    lattice
        .add_upstream(completions.clone())
        .map_err(|err| format!("{err:?}"))?;

    // 3. StageGraph: assemble the per-request DAG and retirement callback.
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "echo",
        ordered: None,
        lanes: vec![],
    });
    let runtime = GraphRuntime {
        completions: completions.clone(),
        lanes: lanes.clone(),
        retries: Arc::new(RetryCounts::default()),
        retry_backstop: DEFAULT_RETRY_BACKSTOP,
    };
    let graph = StageGraph::new(
        spec,
        vec![Arc::new(EchoStage)],
        runtime,
        lattice.clone(),
        NonZeroUsize::new(4).unwrap(),
        Duration::from_secs(1),
        |quantum: Quantum, outcome| {
            if outcome == QuantumOutcome::Completed
                && quantum.sender.send_pieces(quantum.body).is_ok()
            {
                let _ = quantum.sender.complete();
            } else {
                let _ = quantum.sender.reset(ProtocolError::InternalError);
            }
        },
    )?;

    // 4. HTTP Server: bind listeners and dispatch frames to AppService.
    let cfg = HttpServerConfig {
        tcp_bind: Some("127.0.0.1:0".parse()?),
        ..HttpServerConfig::default()
    };
    let service = AppService {
        graph: graph.clone(),
    };
    let server = EuhedralHttpServer::serve(cfg, &lattice, &io, &completions, service)?;

    // 5. Outward-in shutdown: stop intake, drain work, complete sources, close lattice.
    let stopped = Arc::new(AtomicBool::new(false));
    let stopped_flag = stopped.clone();
    let on_stop = RunnableFrame::new(
        1,
        Arc::new(move || stopped_flag.store(true, Ordering::Release)),
    )
    .into_box();
    server.stop(on_stop);
    while !stopped.load(Ordering::Acquire) {
        std::thread::sleep(Duration::from_millis(1));
    }

    graph.complete_gracefully();
    while graph.live() > 0 || completions.pending() > 0 || io.pending() > 0 {
        std::thread::sleep(Duration::from_millis(1));
    }

    completions.complete();
    io.complete();
    while !lattice.is_drained() {
        std::thread::sleep(Duration::from_millis(1));
    }

    lattice.close();
    drop((graph, lanes));
    Ok(())
}
```

## Wiring Invariants to Preserve

- **Attach `io` and `completions` before `serve()`:** `EuhedralHttpServer::serve` assumes `AsyncIo` and `Completions` are already polled by `lattice` workers.
- **Keep `lanes` alive until `completions.complete()`:** `Completions::new(&lanes)` holds `Weak<LanePool>`. If using a GPU pool (`euhedral_gpu::open_shared_lanes`), pass `&shared.queues` and keep `shared` alive past step 2 of shutdown (see [`memory-and-gpu/device-lifecycle-and-testing.md`](memory-and-gpu/device-lifecycle-and-testing.md)).
- **Bind stream cancellation to quantum `kill`:** Passing `sender.cancel_handle().kill_switch().clone()` into `StageGraph::start` aborts unrun stages automatically if the client disconnects or sends `RST_STREAM` / `STOP_SENDING`, while dropping the returned `QuantumRef` immediately lets the quantum retire as soon as its stages finish.
- **Drain outward-in on shutdown:** Stop intake at the edge (`server.stop`), close the graph's admission (`graph.complete_gracefully()`) and wait for `graph.live() == 0`, `completions.pending() == 0`, and `io.pending() == 0`, complete `completions` and `io`, await `lattice.is_drained()`, and only then call `lattice.close()` and drop `lanes`.
