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
    assert_eq!(args.bytes().len(), 16);
    assert_eq!(args.read::<u32>(0), Some(42));
    assert!(args.set(0, 99u32).is_ok());
    assert_eq!(&args.bytes()[..4], &99u32.to_ne_bytes());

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
    let mut book = euhedral_gpu::SpanBook::new(queue, 1);
    let span = book.begin().unwrap();
    assert_eq!(book.open(span).unwrap(), span.slot());
    assert_eq!(book.end(span).unwrap(), span.slot());
    assert!(matches!(book.open(span), Err(GpuError::Invalid(_))));
    book.release(span).unwrap();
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

    // Pin `LaneEnqueue::barrier` default no-op on owned and shared fake lanes.
    use euhedral_gpu::{Gpu, Lane, LaneEnqueue, Stream, StreamOptions, open_shared_lanes};
    let _barrier_fn: fn(&mut FakeEnqueue<'static>) -> Result<(), GpuError> = LaneEnqueue::barrier;
    let gpu = FakeGpu::new();
    let (_pool, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    streams[0].submit(|q| q.barrier()).unwrap();
    let shared = open_shared_lanes(&gpu, &[("b", StreamOptions::default())]).unwrap();
    shared
        .pool
        .lane(LaneId(0))
        .unwrap()
        .submit(|q| q.barrier())
        .unwrap();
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

#[cfg(feature = "vulkan")]
#[test]
fn vulkan_submodules_barriers_options_and_fault_classification_are_public() {
    use euhedral_gpu::vulkan::barrier::{MemoryBarrier, record_barrier};
    use euhedral_gpu::vulkan::device::{
        DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE, VulkanGpu, VulkanGpuOptions,
    };
    use euhedral_gpu::vulkan::error::{FAULT_CALL, classify, from_vulkan, is_fault};
    use euhedral_gpu::vulkan::graph::{VulkanGraph, VulkanSeqEnqueue, VulkanSequence};
    use euhedral_gpu::vulkan::module::{
        SPIRV_MAGIC, VulkanArgsMode, VulkanKernel, VulkanKernelOptions, VulkanModule,
        VulkanSpecializationEntry, parse_compute_entry_points, validate_spirv,
    };
    use euhedral_gpu::vulkan::retire::{PendingRetire, RetireQueue, RetireTarget};
    use euhedral_gpu::vulkan::stream::{
        VulkanEnqueue, VulkanLaneEnqueue, VulkanQueue, VulkanStream,
    };
    use euhedral_gpu::vulkan::transfer::{
        COPY_REGION_BATCH, CopyBackChunk, CopyBackProducer, CopyBackQueue, CopyBackSource,
        FILL_PATTERN_LUT_BYTES, FillPatternLut, MemsetPlan, MemsetSpan, PendingCopyBack,
        plan_memset,
    };
    use euhedral_gpu::vulkan::vk;
    use euhedral_memory::vulkan::VulkanError;

    assert_eq!(DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE, 8);
    assert_eq!(COPY_REGION_BATCH, 64);
    assert_eq!(FILL_PATTERN_LUT_BYTES, 1024);
    assert_eq!(
        plan_memset(0, 4).unwrap(),
        MemsetPlan {
            head: None,
            body: Some(MemsetSpan { offset: 0, size: 4 }),
            tail: None,
        }
    );
    let opts = VulkanGpuOptions::default();
    assert!(opts.validate().is_ok());
    assert!(
        VulkanGpuOptions::default()
            .with_initial_command_buffers_per_lane(0)
            .validate()
            .is_err()
    );

    assert_eq!(FAULT_CALL, "device work");
    assert!(is_fault(vk::Result::ERROR_DEVICE_LOST));
    assert!(!is_fault(vk::Result::ERROR_OUT_OF_DEVICE_MEMORY));
    assert!(matches!(
        classify("vkQueueSubmit2", vk::Result::ERROR_DEVICE_LOST),
        GpuError::Fault { .. }
    ));
    assert!(matches!(
        from_vulkan(VulkanError::Invalid("bad".into())),
        GpuError::Invalid(_)
    ));

    let barrier = MemoryBarrier::compute_to_compute();
    assert_eq!(barrier.src_stage, vk::PipelineStageFlags2::COMPUTE_SHADER);
    let _record: unsafe fn(&VulkanGpu, vk::CommandBuffer, MemoryBarrier) = record_barrier;

    let queue = RetireQueue::new();
    queue.drain_completed(0);

    let _submit_gate: fn(&VulkanGpu, vk::Queue) -> Option<&Arc<euhedral_gpu::SubmitGate>> =
        VulkanGpu::submit_gate;
    let _is_device_lost: fn(&VulkanGpu) -> bool = VulkanGpu::is_device_lost;
    let _fill_lut: fn(&VulkanGpu) -> vk::Buffer = VulkanGpu::fill_lut_buffer;
    let _pipeline_cache: fn(&VulkanGpu) -> vk::PipelineCache = VulkanGpu::raw_pipeline_cache;
    let _pipeline_layout: fn(&VulkanGpu) -> vk::PipelineLayout = VulkanGpu::raw_pipeline_layout;
    let _max_push: fn(&VulkanGpu) -> u32 = VulkanGpu::max_push_constants_size;

    assert_eq!(SPIRV_MAGIC, 0x0723_0203);
    assert!(matches!(validate_spirv(&[]), Err(GpuError::Invalid(_))));
    assert!(
        parse_compute_entry_points(&[SPIRV_MAGIC, 0x0001_0500, 0, 1, 0])
            .unwrap()
            .is_empty()
    );
    assert_eq!(VulkanArgsMode::PushConstants.code(), 0);
    assert_eq!(VulkanArgsMode::IndirectBuffer.code(), 1);
    assert_eq!(
        VulkanArgsMode::from_code(1),
        Some(VulkanArgsMode::IndirectBuffer)
    );
    let k_opts = VulkanKernelOptions::default()
        .with_args_mode(VulkanArgsMode::IndirectBuffer)
        .with_local_size(Dim3::x(64))
        .with_local_size_spec_ids(0, 1, 2)
        .with_specialization(VulkanSpecializationEntry::from_u32(3, 7));
    assert!(k_opts.validate().is_ok());
    let _raw_shader: fn(&VulkanModule) -> vk::ShaderModule = VulkanModule::raw_shader_module;
    let _mod_gpu: fn(&VulkanModule) -> &Arc<VulkanGpu> = VulkanModule::gpu;
    let _mod_entries: fn(&VulkanModule) -> &[String] = VulkanModule::entry_points;
    let _kernel_vulkan: fn(
        &VulkanModule,
        &str,
        &VulkanKernelOptions,
    ) -> Result<VulkanKernel, GpuError> = VulkanModule::kernel_vulkan;
    let _raw_pipeline: fn(&VulkanKernel) -> vk::Pipeline = VulkanKernel::raw_pipeline;
    let _raw_kernel_layout: fn(&VulkanKernel) -> vk::PipelineLayout =
        VulkanKernel::raw_pipeline_layout;
    let _args_mode: fn(&VulkanKernel) -> VulkanArgsMode = VulkanKernel::args_mode;
    let _local_size: fn(&VulkanKernel) -> Option<Dim3> = VulkanKernel::local_size;
    let _kernel_gpu: fn(&VulkanKernel) -> &Arc<VulkanGpu> = VulkanKernel::gpu;

    let _graph_gpu: fn(&VulkanGraph) -> &Arc<VulkanGpu> = VulkanGraph::gpu;
    let _graph_streams: fn(&VulkanGraph) -> usize = VulkanGraph::stream_count;
    let _graph_pooled: fn(&VulkanGraph) -> usize = VulkanGraph::pooled_instances;
    let _graph_in_flight: fn(&VulkanGraph) -> usize = VulkanGraph::in_flight_instances;
    let _seq_barrier: fn(&mut VulkanSeqEnqueue<'static>, MemoryBarrier) -> Result<(), GpuError> =
        VulkanSeqEnqueue::memory_barrier;

    let vk_lru = euhedral_gpu::GraphCache::<VulkanGpu, u64>::with_capacity(4);
    let vk_lfu = euhedral_gpu::GraphCache::<VulkanGpu, u64, _>::with_capacity_and_eviction(
        4,
        LfuEviction::with_capacity(4),
    )
    .unwrap();
    let vk_shared_lru = euhedral_gpu::SharedGraphCache::<VulkanGpu, u64>::with_capacity(4);
    let vk_shared_lfu =
        euhedral_gpu::SharedGraphCache::<VulkanGpu, u64, _>::with_capacity_and_eviction(
            4,
            LfuEviction::with_capacity(4),
        )
        .unwrap();
    assert_eq!(vk_lru.capacity(), 4);
    assert_eq!(vk_lfu.capacity(), 4);
    assert_eq!(vk_shared_lru.capacity(), 4);
    assert_eq!(vk_shared_lfu.capacity(), 4);

    struct DummyChunk;
    impl CopyBackSource for DummyChunk {
        fn as_bytes(&self) -> &[u8] {
            &[]
        }
    }
    let (mut producer, copy_backs, _rx) = CopyBackQueue::<DummyChunk>::new();
    assert_eq!(copy_backs.visible_completed(), 0);
    // SAFETY: zero-length chunk accesses no destination bytes.
    let seg = unsafe { CopyBackChunk::new(DummyChunk, std::ptr::null_mut(), 0) }.unwrap();
    assert_eq!(seg.len(), 0);
    assert!(seg.is_empty());
    assert!(seg.dst().is_null());
    let _ = seg.chunk();
    let _ = seg.into_chunk();
    // SAFETY: empty chunks list accesses no destination memory.
    unsafe {
        producer.push(PendingCopyBack {
            seq: 1,
            chunks: Vec::new(),
        });
    }
    assert_eq!(copy_backs.drain_through(1), 1);

    let names = [
        std::any::type_name::<VulkanGpu>(),
        std::any::type_name::<VulkanStream>(),
        std::any::type_name::<VulkanQueue>(),
        std::any::type_name::<VulkanEnqueue<'_>>(),
        std::any::type_name::<VulkanLaneEnqueue<'_>>(),
        std::any::type_name::<VulkanModule>(),
        std::any::type_name::<VulkanKernel>(),
        std::any::type_name::<VulkanGraph>(),
        std::any::type_name::<VulkanSequence<'_>>(),
        std::any::type_name::<VulkanSeqEnqueue<'_>>(),
        std::any::type_name::<PendingRetire>(),
        std::any::type_name::<RetireTarget>(),
        std::any::type_name::<FillPatternLut>(),
        std::any::type_name::<CopyBackProducer<DummyChunk>>(),
        std::any::type_name::<CopyBackChunk<DummyChunk>>(),
        std::any::type_name::<PendingCopyBack<DummyChunk>>(),
    ];
    assert!(names.iter().all(|name| !name.is_empty()));
}
