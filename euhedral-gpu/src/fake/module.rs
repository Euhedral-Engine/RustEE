//! Fake modules and kernels.

use std::collections::HashMap;
use std::fmt;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use euhedral_hashing::hasher_api::{hash_bytes, hash_bytes_with_seed};

use crate::api::{over_shared_limit, validate_occupancy_block_threads};
use crate::{Args, CompileOptions, Gpu, GpuError, Kernel, KernelOptions, Launch, Module};

use super::{FakeGpu, FakeKernelFn, FakeOccupancyFn, QOp};

/// The dynamic shared memory, in bytes, a fake kernel allows a launch without an opt-in: what the fake device
/// models, not a fact about any real one.
pub const DEFAULT_DYNAMIC_SHARED_BYTES: u32 = 48 * 1024;

/// The most dynamic shared memory, in bytes, a new fake device lets a kernel be opted in to (its
/// [`DEFAULT_ATTRIBUTES`](super::DEFAULT_ATTRIBUTES) opt-in limit; [`FakeGpu::set_attributes`] changes it): what the fake
/// device models.
pub const MAX_DYNAMIC_SHARED_BYTES: u32 = 227 * 1024;

/// A fake module: its kernels resolve by name in the device's registry.
#[derive(Debug)]
pub struct FakeModule {
    gpu: Arc<FakeGpu>,
    id: u64,
    image_bytes: u64,
    /// The dynamic shared limit of each kernel looked up so far, shared by every handle of it.
    limits: Mutex<HashMap<String, Arc<AtomicU32>>>,
    arch_specific: bool,
}

impl FakeModule {
    /// Whether the module was asked for with `CompileOptions::arch_specific`.
    pub fn arch_specific(&self) -> bool {
        self.arch_specific
    }
}

/// A fake kernel.
#[derive(Clone)]
pub struct FakeKernel {
    gpu: Arc<FakeGpu>,
    name: Arc<str>,
    id: u64,
    local_bytes_per_thread: u64,
    limit: Arc<AtomicU32>,
    occupancy: Option<FakeOccupancyFn>,
    pub(crate) f: FakeKernelFn,
}

impl FakeKernel {
    /// The most dynamic shared memory, in bytes, a launch of this kernel may ask for: the default, or the largest
    /// value any lookup of the kernel in its module opted in to.
    pub fn max_dynamic_shared_bytes(&self) -> u32 {
        self.limit.load(Ordering::Acquire)
    }

    /// `Invalid` if `launch` asks for more dynamic shared memory than the kernel allows.
    pub(crate) fn check_shared(&self, launch: &Launch) -> Result<(), GpuError> {
        let limit = self.max_dynamic_shared_bytes();
        if launch.shared_bytes > limit {
            return Err(over_shared_limit(&self.name, launch.shared_bytes, limit));
        }
        Ok(())
    }

    /// Builds a queued launch holding only the kernel name and body so `FakeGpu::state` never
    /// retains a strong `Arc<FakeGpu>` reference cycle.
    pub(crate) fn queued_launch(&self, launch: Launch, args: Args) -> QOp {
        QOp::Launch {
            name: Arc::clone(&self.name),
            f: Arc::clone(&self.f),
            launch,
            args,
        }
    }
}

impl fmt::Debug for FakeKernel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FakeKernel")
            .field("name", &self.name)
            .finish_non_exhaustive()
    }
}

impl Kernel for FakeKernel {
    fn name(&self) -> &str {
        &self.name
    }

    fn id(&self) -> u64 {
        self.id
    }

    fn local_bytes_per_thread(&self) -> u64 {
        self.local_bytes_per_thread
    }

    fn occupancy(&self, block_threads: u32, dynamic_shared_bytes: usize) -> Result<u32, GpuError> {
        let _ = validate_occupancy_block_threads(&self.name, block_threads)?;
        self.gpu.alive()?;
        if let Some(f) = &self.occupancy {
            return Ok(f(block_threads, dynamic_shared_bytes));
        }
        let attrs = self.gpu.attributes();
        let kernel_shared_limit = self.max_dynamic_shared_bytes();
        let max_shared = usize::try_from(kernel_shared_limit).unwrap_or(usize::MAX);
        if block_threads > 1024
            || block_threads > attrs.max_threads_per_multiprocessor
            || dynamic_shared_bytes > max_shared
        {
            return Ok(0);
        }
        let by_threads = attrs.max_threads_per_multiprocessor / block_threads;
        let sm_shared =
            usize::try_from(attrs.max_shared_memory_per_block_optin).unwrap_or(usize::MAX);
        match sm_shared.checked_div(dynamic_shared_bytes) {
            Some(blocks) => Ok(by_threads.min(u32::try_from(blocks).unwrap_or(u32::MAX))),
            None => Ok(by_threads),
        }
    }
}

impl Module for FakeModule {
    type Gpu = FakeGpu;

    fn from_source(
        gpu: &Arc<FakeGpu>,
        source: &str,
        options: &CompileOptions,
    ) -> Result<Self, GpuError> {
        gpu.check_module_load()?;
        Ok(Self {
            gpu: gpu.clone(),
            id: hash_bytes(source.as_bytes()),
            image_bytes: source.len() as u64,
            limits: Mutex::default(),
            arch_specific: options.arch_specific,
        })
    }

    fn from_image(gpu: &Arc<FakeGpu>, image: &[u8]) -> Result<Self, GpuError> {
        gpu.check_module_load()?;
        Ok(Self {
            gpu: gpu.clone(),
            id: hash_bytes(image),
            image_bytes: image.len() as u64,
            limits: Mutex::default(),
            arch_specific: false,
        })
    }

    fn image_bytes(&self) -> u64 {
        self.image_bytes
    }

    fn kernel(&self, name: &str) -> Result<<FakeGpu as Gpu>::Kernel, GpuError> {
        self.kernel_with(name, KernelOptions::default())
    }

    fn kernel_with(
        &self,
        name: &str,
        options: KernelOptions,
    ) -> Result<<FakeGpu as Gpu>::Kernel, GpuError> {
        let most = self.gpu.attributes().max_shared_memory_per_block_optin;
        if options.max_dynamic_shared_bytes > most {
            return Err(GpuError::Invalid(format!(
                "{name}: the device refused {} bytes of dynamic shared memory (at most {most})",
                options.max_dynamic_shared_bytes
            )));
        }
        let def = self
            .gpu
            .kernel_def(name)
            .ok_or_else(|| GpuError::NotFound(name.to_owned()))?;
        let limit = Arc::clone(
            self.limits
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .entry(name.to_owned())
                .or_insert_with(|| Arc::new(AtomicU32::new(DEFAULT_DYNAMIC_SHARED_BYTES))),
        );
        limit.fetch_max(options.max_dynamic_shared_bytes, Ordering::AcqRel);
        let occupancy = self.gpu.kernel_occupancy(name);
        Ok(FakeKernel {
            gpu: self.gpu.clone(),
            name: name.into(),
            id: hash_bytes_with_seed(name.as_bytes(), self.id),
            local_bytes_per_thread: def.local_bytes_per_thread,
            limit,
            occupancy,
            f: def.f,
        })
    }
}
