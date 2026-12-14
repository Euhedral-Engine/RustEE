//! Public-API integration tests for `euhedral-gpu` submodules, helpers, custom-backend
//! constructors, and feature-gated backend paths.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_gpu::api::{
    CompileOptions, RawStream, RetireTicket, check_pitched, over_shared_limit,
    validate_occupancy_block_threads,
};
use euhedral_gpu::args::{Args, Dim3, Launch};
use euhedral_gpu::error::GpuError;
use euhedral_gpu::event_pool::pool::EventPool;
use euhedral_gpu::graph_cache::eviction::lfu::LfuEviction;
use euhedral_gpu::graph_cache::eviction::lru::LruEviction;
use euhedral_gpu::lanes::kept::Kept;
use euhedral_gpu::module_cache::{KeyMaterial, cache_key};
use euhedral_gpu::shape::{CopyKind, ShapeHasher};
use euhedral_gpu::tensor_map::{Interleave, L2Promotion, MapDataType, OobFill, Swizzle, TiledMap};
use euhedral_gpu::{Kept as RootKept, POISONED_STATUS};
use euhedral_graph::{LaneId, QueueId};

struct DropCounter(Arc<AtomicUsize>);

impl Drop for DropCounter {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn core_submodules_and_tensor_map_codes_are_public() {
    let mut args = Args::new().arg(42u32).device(0x1000);
    assert_eq!(args.len(), 2);
    assert_eq!(args.read::<u32>(0), Some(42));
    assert!(args.set(0, 99u32).is_ok());

    let launch = Launch::linear(256, 64);
    assert_eq!(launch.grid, Dim3::x(4));

    let mut hasher = ShapeHasher::default();
    hasher.copy(0, CopyKind::OnDevice, 0x100, 0x200, 128);
    let fp = hasher.finish();
    assert_ne!(fp.0, 0);

    let compile_opts = CompileOptions::default();
    let key = cache_key(&KeyMaterial {
        source: "extern \"C\" __global__ void k() {}",
        options: &compile_opts,
        target: "sm_90",
        compiler_version: (13, 1),
        compiler_build: "test",
    });
    assert_ne!((key.0, key.1), (0, 0));

    let pool = EventPool::new(4).unwrap();
    assert_eq!(pool.capacity(), 4);

    let _lru = LruEviction::<u64>::with_capacity(4);
    let _lfu = LfuEviction::<u64>::with_capacity(4);

    const {
        assert!(MapDataType::U8.code() == 0);
        assert!(MapDataType::F32.code() == 7);
        assert!(MapDataType::U6x16Align16.code() == 15);
        assert!(Interleave::None.code() == 0);
        assert!(Interleave::B32.code() == 2);
        assert!(Swizzle::None.code() == 0);
        assert!(Swizzle::B128Atom64.code() == 6);
        assert!(L2Promotion::None.code() == 0);
        assert!(L2Promotion::B256.code() == 3);
        assert!(OobFill::Zero.code() == 0);
        assert!(OobFill::NanRequestZeroFma.code() == 1);
    }

    let bad_map = TiledMap {
        address: 0,
        data_type: MapDataType::F32,
        rank: 0,
        dims: [1; 5],
        strides: [16; 4],
        box_dims: [1; 5],
        element_strides: [1; 5],
        interleave: Interleave::None,
        swizzle: Swizzle::None,
        l2_promotion: L2Promotion::None,
        oob_fill: OobFill::Zero,
    };
    assert!(matches!(bad_map.check(), Err(GpuError::Invalid(_))));
}

#[test]
fn kept_queue_retains_releases_in_order_and_clears() {
    let drops = Arc::new(AtomicUsize::new(0));
    let mut kept: RootKept = Kept::new();
    assert!(kept.is_empty());
    assert_eq!(kept.len(), 0);

    kept.push(1, Box::new(DropCounter(drops.clone())));
    kept.push(2, Box::new(DropCounter(drops.clone())));
    kept.push(2, Box::new(DropCounter(drops.clone())));
    kept.push(5, Box::new(DropCounter(drops.clone())));
    assert!(!kept.is_empty());
    assert_eq!(kept.len(), 4);
    assert_eq!(drops.load(Ordering::Relaxed), 0);

    kept.release_through(0);
    assert_eq!(kept.len(), 4);
    assert_eq!(drops.load(Ordering::Relaxed), 0);

    kept.release_through(2);
    assert_eq!(kept.len(), 1);
    assert_eq!(drops.load(Ordering::Relaxed), 3);

    kept.clear();
    assert!(kept.is_empty());
    assert_eq!(kept.len(), 0);
    assert_eq!(drops.load(Ordering::Relaxed), 4);
}

#[test]
fn api_helpers_and_custom_backend_constructors_work() {
    let err = over_shared_limit("matmul", 65_536, 49_152);
    assert!(matches!(err, GpuError::Invalid(ref msg) if msg.contains("matmul")));

    assert_eq!(
        validate_occupancy_block_threads("matmul", 256).unwrap(),
        256
    );
    assert!(matches!(
        validate_occupancy_block_threads("matmul", 0),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        validate_occupancy_block_threads("matmul", u32::MAX),
        Err(GpuError::Invalid(_))
    ));

    assert_eq!(check_pitched(64, 64, 32, 4).unwrap(), (224, 224));
    assert_eq!(check_pitched(64, 64, 32, 0).unwrap(), (0, 0));
    assert!(matches!(
        check_pitched(16, 64, 32, 4),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        check_pitched(usize::MAX, usize::MAX, 32, 4),
        Err(GpuError::Invalid(_))
    ));

    let raw = RawStream::new(0x1234usize);
    assert_eq!(raw.as_raw(), 0x1234usize);

    let queue = QueueId::next();
    let ok_ticket = RetireTicket::new(queue, LaneId(2), 9, 0);
    assert_eq!(ok_ticket.stream(), queue);
    assert_eq!(ok_ticket.lane(), LaneId(2));
    assert_eq!(ok_ticket.seq(), 9);
    assert_eq!(ok_ticket.status(), 0);
    assert!(ok_ticket.ok());

    let poisoned_ticket = RetireTicket::new(queue, LaneId(2), 10, POISONED_STATUS);
    assert!(!poisoned_ticket.ok());
    assert_eq!(poisoned_ticket.status(), POISONED_STATUS);
}

#[cfg(feature = "fake")]
#[test]
fn fake_and_graph_cache_submodules_are_public() {
    use euhedral_gpu::fake::FakeGpu;
    use euhedral_gpu::fake::enqueue::FakeEnqueue;
    use euhedral_gpu::fake::graph::{FakeGraph, FakeSequence};
    use euhedral_gpu::fake::lane::{FakeLaneEnqueue, FakeRawStream};
    use euhedral_gpu::fake::module::{FakeKernel, FakeModule};
    use euhedral_gpu::fake::stream::{FakeQueue, FakeStream};
    use euhedral_gpu::graph_cache::owned::GraphCache;
    use euhedral_gpu::graph_cache::shared::SharedGraphCache;

    let owned = GraphCache::<FakeGpu, u64>::with_capacity(8);
    let shared = SharedGraphCache::<FakeGpu, u64>::with_capacity(8);
    assert_eq!(owned.capacity(), 8);
    assert_eq!(shared.capacity(), 8);

    let names = [
        std::any::type_name::<FakeEnqueue<'_>>(),
        std::any::type_name::<FakeGraph>(),
        std::any::type_name::<FakeSequence<'_>>(),
        std::any::type_name::<FakeLaneEnqueue<'_>>(),
        std::any::type_name::<FakeRawStream>(),
        std::any::type_name::<FakeKernel>(),
        std::any::type_name::<FakeModule>(),
        std::any::type_name::<FakeQueue>(),
        std::any::type_name::<FakeStream>(),
    ];
    assert!(names.iter().all(|name| !name.is_empty()));
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_submodules_nvrtc_helpers_and_fault_classification_are_public() {
    use std::path::{Path, PathBuf};

    use euhedral_gpu::cuda::enqueue::CudaEnqueue;
    use euhedral_gpu::cuda::graph::{CudaGraph, CudaSequence};
    use euhedral_gpu::cuda::lane::CudaLaneEnqueue;
    use euhedral_gpu::cuda::module::{CudaKernel, CudaModule};
    use euhedral_gpu::cuda::nvrtc::{
        Candidate, Target, candidates, pick_arch_specific_target, pick_target,
    };
    use euhedral_gpu::cuda::stream::{CudaQueue, CudaStream};
    use euhedral_gpu::cuda::{FAULT_CALL, classify, from_cuda, is_fault};
    use euhedral_memory::cuda::CudaError;

    // Pure stateless NVRTC target selection.
    assert_eq!(pick_target(&[80, 89, 90], 89), Some(Target::Cubin(89)));
    assert_eq!(pick_target(&[80, 89, 90], 100), Some(Target::Ptx(90)));
    assert_eq!(pick_target(&[80, 89], 75), None);

    assert_eq!(
        pick_arch_specific_target(&[80, 90, 100], 90),
        Some(Target::CubinSpecific(90))
    );
    assert_eq!(pick_arch_specific_target(&[80, 90], 80), None);
    assert_eq!(pick_arch_specific_target(&[90], 100), None);

    let explicit = Path::new("/opt/nvrtc/libnvrtc.so");
    let found = candidates(Some(explicit), &|_| None, &|_| Vec::<PathBuf>::new());
    assert_eq!(found, vec![Candidate::File(explicit.to_path_buf())]);

    // Pure fault classification.
    assert_eq!(FAULT_CALL, "device work");
    assert!(is_fault(700));
    assert!(!is_fault(2));

    assert!(matches!(
        classify("cuLaunchKernel", 700, "CUDA_ERROR_ILLEGAL_ADDRESS".into()),
        GpuError::Fault { code: 700, .. }
    ));
    assert!(matches!(
        from_cuda(CudaError {
            call: "cuMemAlloc",
            code: 2,
            name: "CUDA_ERROR_OUT_OF_MEMORY".into(),
        }),
        GpuError::Call { code: 2, .. }
    ));

    // Verify all CUDA submodules are reachable.
    let names = [
        std::any::type_name::<CudaEnqueue<'_>>(),
        std::any::type_name::<CudaGraph>(),
        std::any::type_name::<CudaSequence<'_>>(),
        std::any::type_name::<CudaLaneEnqueue<'_>>(),
        std::any::type_name::<CudaKernel>(),
        std::any::type_name::<CudaModule>(),
        std::any::type_name::<CudaQueue>(),
        std::any::type_name::<CudaStream>(),
    ];
    assert!(names.iter().all(|name| !name.is_empty()));
    // Verify `cuda::launch`, `cuda::retire`, and `cuda::tensor_map` are public modules.
    #[allow(unused_imports)]
    use euhedral_gpu::cuda::{launch, retire, tensor_map};
    let _tiled: fn(
        &euhedral_gpu::cuda::CudaGpu,
        &TiledMap,
    ) -> Result<euhedral_gpu::TensorMap, GpuError> = euhedral_gpu::TensorMap::tiled;
}
