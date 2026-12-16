//! Vulkan SPIR-V shader modules, compute pipeline options, specialization constants, and kernels.
//!
//! Thread safety: [`VulkanModule`] and [`VulkanKernel`] are `Send + Sync` (`VulkanKernel` is also
//! `Clone`). [`VulkanArgsMode`] is `Copy + Send + Sync`; [`VulkanSpecializationEntry`] and
//! [`VulkanKernelOptions`] are `Send + Sync`.

use std::ffi::CString;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use euhedral_memory::vulkan::{VulkanDevice, vk};

use crate::{CompileOptions, Dim3, GpuError, Kernel, KernelOptions, Module};

use super::VulkanGpu;

/// Little-endian SPIR-V binary magic number (`0x07230203`).
pub const SPIRV_MAGIC: u32 = 0x0723_0203;

/// Minimum byte length of a SPIR-V binary (the 5-word header).
const SPIRV_HEADER_BYTES: usize = 20;
/// SPIR-V `OpEntryPoint` opcode.
const SPIRV_OP_ENTRY_POINT: u32 = 15;
/// SPIR-V `ExecutionModel::GLCompute`.
const SPIRV_EXEC_MODEL_GL_COMPUTE: u32 = 5;

static NEXT_KERNEL_ID: AtomicU64 = AtomicU64::new(1);

/// Validates a SPIR-V binary image (at least the 20-byte header, 4-byte-aligned byte length, and
/// little-endian [`SPIRV_MAGIC`]) and unpacks it into `u32` words.
///
/// Returns `Err(GpuError::Invalid)` if `image` is shorter than 20 bytes, not a multiple of 4
/// bytes, or does not begin with [`SPIRV_MAGIC`].
pub fn validate_spirv(image: &[u8]) -> Result<Vec<u32>, GpuError> {
    if image.len() < SPIRV_HEADER_BYTES {
        return Err(GpuError::Invalid(format!(
            "SPIR-V image must be at least {SPIRV_HEADER_BYTES} bytes (5-word header), got {} bytes",
            image.len()
        )));
    }
    if (image.len() & 3) != 0 {
        return Err(GpuError::Invalid(format!(
            "SPIR-V image length must be a multiple of 4 bytes, got {} bytes",
            image.len()
        )));
    }
    let (chunks, _) = image.as_chunks::<4>();
    let magic = u32::from_le_bytes(chunks[0]);
    if magic != SPIRV_MAGIC {
        return Err(GpuError::Invalid(format!(
            "invalid SPIR-V magic: expected {SPIRV_MAGIC:#010x}, got {magic:#010x}"
        )));
    }
    Ok(chunks
        .iter()
        .map(|&word| u32::from_le_bytes(word))
        .collect())
}

/// Extracts all `GLCompute` `OpEntryPoint` names from a SPIR-V word stream while checking header
/// length, instruction word framing, and entry-point name uniqueness.
///
/// Returns `Err(GpuError::Invalid)` if `words` has fewer than 5 words, contains malformed or
/// truncated instructions, has an unterminated or non-UTF-8 entry-point name, or declares
/// duplicate `GLCompute` entry-point names.
pub fn parse_compute_entry_points(words: &[u32]) -> Result<Vec<String>, GpuError> {
    if words.len() < 5 {
        return Err(GpuError::Invalid(format!(
            "SPIR-V word stream must contain at least the 5-word header, got {} words",
            words.len()
        )));
    }
    let mut entry_points: Vec<String> = Vec::new();
    let mut cursor = 5usize;
    while cursor < words.len() {
        let head = words[cursor];
        let word_count = (head >> 16) as usize;
        let opcode = head & 0xFFFF;
        if word_count == 0 || cursor.saturating_add(word_count) > words.len() {
            return Err(GpuError::Invalid(format!(
                "malformed SPIR-V instruction at word {cursor}: word_count={word_count}, total_words={}",
                words.len()
            )));
        }
        if opcode == SPIRV_OP_ENTRY_POINT {
            if word_count < 4 {
                return Err(GpuError::Invalid(format!(
                    "malformed SPIR-V OpEntryPoint at word {cursor}: word_count={word_count}"
                )));
            }
            let exec_model = words[cursor + 1];
            if exec_model == SPIRV_EXEC_MODEL_GL_COMPUTE {
                let mut name_bytes = Vec::new();
                let mut terminated = false;
                'words: for &word in &words[cursor + 3..cursor + word_count] {
                    for byte in word.to_le_bytes() {
                        if byte == 0 {
                            terminated = true;
                            break 'words;
                        }
                        name_bytes.push(byte);
                    }
                }
                if !terminated {
                    return Err(GpuError::Invalid(format!(
                        "unterminated SPIR-V OpEntryPoint name at word {cursor}"
                    )));
                }
                let name = String::from_utf8(name_bytes).map_err(|_| {
                    GpuError::Invalid(format!(
                        "SPIR-V OpEntryPoint name at word {cursor} is not valid UTF-8"
                    ))
                })?;
                if entry_points.iter().any(|existing| existing == &name) {
                    return Err(GpuError::Invalid(format!(
                        "duplicate GLCompute OpEntryPoint name {name:?} at word {cursor}"
                    )));
                }
                entry_points.push(name);
            }
        }
        cursor += word_count;
    }
    Ok(entry_points)
}

/// How packed [`Args`](crate::Args) bytes are passed to a [`VulkanKernel`] on launch.
///
/// Precompiled SPIR-V shaders declare one fixed `PushConstant` block layout, so callers pick the
/// mode matching their shader rather than switching dynamically on hardware push-constant limits.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum VulkanArgsMode {
    /// Pass packed argument bytes directly via `vkCmdPushConstants`; refuse arguments whose
    /// 4-byte-padded size exceeds
    /// [`VulkanGpu::max_push_constants_size`](super::VulkanGpu::max_push_constants_size) with
    /// [`GpuError::Args`].
    #[default]
    PushConstants = 0,
    /// Always copy non-empty packed argument bytes into a lane
    /// [`StagingRing`](euhedral_memory::vulkan::StagingRing) chunk and push its 8-byte 64-bit GPU
    /// virtual address via `vkCmdPushConstants` regardless of `max_push_constants_size` (pushing
    /// `0u64` without allocating a chunk when `Args` is empty); refuse arguments larger than
    /// `StagingRingOptions::chunk_bytes` with [`GpuError::Args`].
    IndirectBuffer = 1,
}

impl VulkanArgsMode {
    /// Returns the stable numeric discriminant for this mode.
    pub const fn code(self) -> u8 {
        self as u8
    }

    /// Reconstructs a [`VulkanArgsMode`] from its numeric discriminant.
    pub const fn from_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::PushConstants),
            1 => Some(Self::IndirectBuffer),
            _ => None,
        }
    }
}

/// One SPIR-V specialization constant binding for compute pipeline creation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VulkanSpecializationEntry {
    /// SPIR-V `SpecId` decoration value.
    pub constant_id: u32,
    /// Raw host-endian bytes for this specialization constant (must be non-empty).
    pub bytes: Vec<u8>,
}

impl VulkanSpecializationEntry {
    /// Creates a specialization entry from raw bytes.
    pub fn from_bytes(constant_id: u32, bytes: Vec<u8>) -> Self {
        Self { constant_id, bytes }
    }

    /// Creates a 32-bit unsigned integer specialization entry.
    pub fn from_u32(constant_id: u32, value: u32) -> Self {
        Self {
            constant_id,
            bytes: value.to_ne_bytes().to_vec(),
        }
    }

    /// Creates a 32-bit signed integer specialization entry.
    pub fn from_i32(constant_id: u32, value: i32) -> Self {
        Self {
            constant_id,
            bytes: value.to_ne_bytes().to_vec(),
        }
    }

    /// Creates a 32-bit floating-point specialization entry.
    pub fn from_f32(constant_id: u32, value: f32) -> Self {
        Self {
            constant_id,
            bytes: value.to_ne_bytes().to_vec(),
        }
    }
}

/// Compute pipeline creation options for [`VulkanModule::kernel_vulkan`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VulkanKernelOptions {
    /// Argument passing strategy for [`LaneEnqueue::launch`](crate::LaneEnqueue::launch).
    pub args_mode: VulkanArgsMode,
    /// Optional workgroup size expected on every [`Launch::block`](crate::Launch::block).
    pub local_size: Option<Dim3>,
    /// Optional SPIR-V `SpecId` triplet `(x, y, z)` for `LocalSizeId` / `WorkgroupSize`
    /// specialization constants, populated automatically from [`local_size`](Self::local_size).
    pub local_size_spec_ids: Option<[u32; 3]>,
    /// Explicit SPIR-V specialization constant bindings.
    pub specializations: Vec<VulkanSpecializationEntry>,
}

impl VulkanKernelOptions {
    /// Sets the argument passing mode (`PushConstants` or `IndirectBuffer`).
    pub fn with_args_mode(mut self, mode: VulkanArgsMode) -> Self {
        self.args_mode = mode;
        self
    }

    /// Sets the expected workgroup dimensions checked against [`Launch::block`](crate::Launch::block).
    pub fn with_local_size(mut self, local_size: Dim3) -> Self {
        self.local_size = Some(local_size);
        self
    }

    /// Appends three `u32` specialization constants `(x_id, y_id, z_id)` populated from
    /// [`local_size`](Self::local_size). Requires [`with_local_size`](Self::with_local_size).
    pub fn with_local_size_spec_ids(mut self, x_id: u32, y_id: u32, z_id: u32) -> Self {
        self.local_size_spec_ids = Some([x_id, y_id, z_id]);
        self
    }

    /// Appends a SPIR-V specialization constant binding.
    pub fn with_specialization(mut self, entry: VulkanSpecializationEntry) -> Self {
        self.specializations.push(entry);
        self
    }

    /// Validates options at entry, returning [`GpuError::Invalid`] on inconsistent or out-of-range
    /// settings.
    pub fn validate(&self) -> Result<(), GpuError> {
        let _ = self.build_specialization_data()?;
        Ok(())
    }

    /// Validates options and packs all specialization constants into Vulkan map entries and one
    /// contiguous data buffer.
    pub(crate) fn build_specialization_data(
        &self,
    ) -> Result<(Vec<vk::SpecializationMapEntry>, Vec<u8>), GpuError> {
        if let Some(local) = self.local_size
            && (local.x == 0 || local.y == 0 || local.z == 0)
        {
            return Err(GpuError::Invalid(format!(
                "local_size dimensions must all be > 0, got ({}, {}, {})",
                local.x, local.y, local.z
            )));
        }
        if self.local_size_spec_ids.is_some() && self.local_size.is_none() {
            return Err(GpuError::Invalid(
                "local_size_spec_ids requires local_size to be set".into(),
            ));
        }

        let extra = if self.local_size_spec_ids.is_some() {
            3
        } else {
            0
        };
        let mut map_entries: Vec<vk::SpecializationMapEntry> =
            Vec::with_capacity(self.specializations.len() + extra);
        let mut data: Vec<u8> = Vec::new();

        let mut push_entry = |constant_id: u32, bytes: &[u8]| -> Result<(), GpuError> {
            if bytes.is_empty() {
                return Err(GpuError::Invalid(format!(
                    "specialization constant {constant_id} has an empty byte payload"
                )));
            }
            if map_entries.iter().any(|e| e.constant_id == constant_id) {
                return Err(GpuError::Invalid(format!(
                    "duplicate specialization constant_id {constant_id}"
                )));
            }
            let offset = u32::try_from(data.len()).map_err(|_| {
                GpuError::Invalid(format!(
                    "specialization data offset {} exceeds u32::MAX",
                    data.len()
                ))
            })?;
            data.extend_from_slice(bytes);
            map_entries.push(
                vk::SpecializationMapEntry::default()
                    .constant_id(constant_id)
                    .offset(offset)
                    .size(bytes.len()),
            );
            Ok(())
        };

        for entry in &self.specializations {
            push_entry(entry.constant_id, &entry.bytes)?;
        }
        if let (Some([x_id, y_id, z_id]), Some(local)) = (self.local_size_spec_ids, self.local_size)
        {
            push_entry(x_id, &local.x.to_ne_bytes())?;
            push_entry(y_id, &local.y.to_ne_bytes())?;
            push_entry(z_id, &local.z.to_ne_bytes())?;
        }

        Ok((map_entries, data))
    }
}

/// Reference-counted owner of a `vk::Pipeline` handle held by both [`VulkanKernel`] and in-flight
/// command submissions so `vkDestroyPipeline` never runs while GPU commands referencing it are
/// still executing (`VUID-vkDestroyPipeline-pipeline-00765`).
///
/// Holds `Arc<VulkanDevice>` rather than `Arc<VulkanGpu>` so deferred destruction entries on
/// `VulkanGpu` never form a reference cycle.
pub(crate) struct PipelineHandle {
    device: Arc<VulkanDevice>,
    pipeline: vk::Pipeline,
}

// SAFETY: `vk::Pipeline` is immutable after creation and destroyed once when the last `Arc` drops;
// `VulkanDevice` is `Send + Sync`.
unsafe impl Send for PipelineHandle {}
// SAFETY: as above.
unsafe impl Sync for PipelineHandle {}

impl fmt::Debug for PipelineHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PipelineHandle")
            .field("pipeline", &self.pipeline)
            .finish()
    }
}

impl PipelineHandle {
    pub(crate) fn raw(&self) -> vk::Pipeline {
        self.pipeline
    }
}

impl Drop for PipelineHandle {
    fn drop(&mut self) {
        // SAFETY: last reference to this pipeline across both user `VulkanKernel` handles and all
        // in-flight submissions; `self.device` is live and `vkDestroyPipeline` runs once.
        unsafe {
            self.device
                .raw_device()
                .destroy_pipeline(self.pipeline, None);
        }
    }
}

struct VulkanKernelInner {
    gpu: Arc<VulkanGpu>,
    handle: Arc<PipelineHandle>,
    layout: vk::PipelineLayout,
    name: String,
    id: u64,
    args_mode: VulkanArgsMode,
    local_size: Option<Dim3>,
}

// SAFETY: `vk::PipelineLayout` is immutable and owned by `gpu`; all other fields are `Send + Sync`.
unsafe impl Send for VulkanKernelInner {}
// SAFETY: as above.
unsafe impl Sync for VulkanKernelInner {}

impl fmt::Debug for VulkanKernelInner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanKernel")
            .field("name", &self.name)
            .field("id", &self.id)
            .field("pipeline", &self.handle.pipeline)
            .field("layout", &self.layout)
            .field("args_mode", &self.args_mode)
            .field("local_size", &self.local_size)
            .finish()
    }
}

/// A compiled Vulkan compute pipeline entry point.
///
/// Thread safe (`Clone + Send + Sync`). Dropping a `VulkanKernel` while dispatches referencing it
/// are still in flight is safe: each active lane submission retains the underlying pipeline until
/// its timeline sequence retires.
#[derive(Clone)]
pub struct VulkanKernel {
    inner: Arc<VulkanKernelInner>,
}

impl fmt::Debug for VulkanKernel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.inner, f)
    }
}

impl VulkanKernel {
    /// Returns the underlying `vk::Pipeline` handle.
    pub fn raw_pipeline(&self) -> vk::Pipeline {
        self.inner.handle.raw()
    }

    /// Returns the `vk::PipelineLayout` handle used to bind push constants for this kernel.
    pub fn raw_pipeline_layout(&self) -> vk::PipelineLayout {
        self.inner.layout
    }

    /// Returns the [`VulkanArgsMode`] configured for this kernel.
    pub fn args_mode(&self) -> VulkanArgsMode {
        self.inner.args_mode
    }

    /// Returns the optional expected workgroup size validated against [`Launch::block`](crate::Launch::block).
    pub fn local_size(&self) -> Option<Dim3> {
        self.inner.local_size
    }

    /// Returns the [`VulkanGpu`] this kernel was created on.
    pub fn gpu(&self) -> &Arc<VulkanGpu> {
        &self.inner.gpu
    }

    pub(crate) fn pipeline_handle(&self) -> &Arc<PipelineHandle> {
        &self.inner.handle
    }
}

impl Kernel for VulkanKernel {
    fn name(&self) -> &str {
        &self.inner.name
    }

    fn id(&self) -> u64 {
        self.inner.id
    }
}

/// A precompiled SPIR-V shader module loaded on a [`VulkanGpu`].
///
/// Thread safe (`Send + Sync`). Dropping a `VulkanModule` destroys its `VkShaderModule`
/// immediately; Vulkan allows pipelines created from the module to continue executing after the
/// shader module is destroyed.
pub struct VulkanModule {
    gpu: Arc<VulkanGpu>,
    shader_module: vk::ShaderModule,
    image_bytes: u64,
    compute_entry_points: Vec<String>,
}

// SAFETY: `vk::ShaderModule` is immutable after creation and safe for concurrent compute pipeline
// creation; destroyed once in `&mut self` drop; `Arc<VulkanGpu>` is `Send + Sync`.
unsafe impl Send for VulkanModule {}
// SAFETY: as above.
unsafe impl Sync for VulkanModule {}

impl fmt::Debug for VulkanModule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanModule")
            .field("shader_module", &self.shader_module)
            .field("image_bytes", &self.image_bytes)
            .field("compute_entry_points", &self.compute_entry_points)
            .finish()
    }
}

impl Drop for VulkanModule {
    fn drop(&mut self) {
        // SAFETY: `shader_module` belongs to `self.gpu.raw_device()` and is destroyed once;
        // Vulkan allows destroying `VkShaderModule` while pipelines built from it remain in use.
        unsafe {
            self.gpu
                .raw_device()
                .destroy_shader_module(self.shader_module, None);
        }
    }
}

impl VulkanModule {
    /// Returns the underlying `vk::ShaderModule` handle.
    pub fn raw_shader_module(&self) -> vk::ShaderModule {
        self.shader_module
    }

    /// Returns the [`VulkanGpu`] this module was loaded on.
    pub fn gpu(&self) -> &Arc<VulkanGpu> {
        &self.gpu
    }

    /// Returns the `GLCompute` `OpEntryPoint` names discovered in this SPIR-V module.
    pub fn entry_points(&self) -> &[String] {
        &self.compute_entry_points
    }

    /// Creates a compute pipeline for `GLCompute` entry point `name` with Vulkan-specific
    /// `options` (argument spill mode, optional `Launch::block` validation, and specialization
    /// constants).
    ///
    /// Pipeline creation may compile shader bytecode in the driver; call during setup rather than
    /// on hot submission paths.
    pub fn kernel_vulkan(
        &self,
        name: &str,
        options: &VulkanKernelOptions,
    ) -> Result<VulkanKernel, GpuError> {
        self.gpu.poison.check()?;
        if name.is_empty() {
            return Err(GpuError::Invalid(
                "kernel entry point name must not be empty".into(),
            ));
        }
        let c_name = CString::new(name).map_err(|_| {
            GpuError::Invalid(format!(
                "kernel entry point name contains an interior NUL byte: {name:?}"
            ))
        })?;
        let (spec_entries, spec_data) = options.build_specialization_data()?;

        if let Some(local) = options.local_size {
            let props = self.gpu.device().properties();
            let max_size = props.max_compute_work_group_size;
            if local.x > max_size[0] || local.y > max_size[1] || local.z > max_size[2] {
                return Err(GpuError::Invalid(format!(
                    "{name}: local_size ({}, {}, {}) exceeds device maxComputeWorkGroupSize ({}, {}, {})",
                    local.x, local.y, local.z, max_size[0], max_size[1], max_size[2]
                )));
            }
            let invocations = u64::from(local.x)
                .saturating_mul(u64::from(local.y))
                .saturating_mul(u64::from(local.z));
            if invocations > u64::from(props.max_compute_work_group_invocations) {
                return Err(GpuError::Invalid(format!(
                    "{name}: local_size ({}, {}, {}) has {invocations} invocations, exceeding device \
                     maxComputeWorkGroupInvocations ({})",
                    local.x, local.y, local.z, props.max_compute_work_group_invocations
                )));
            }
        }

        if !self.compute_entry_points.iter().any(|ep| ep == name) {
            return Err(GpuError::NotFound(format!(
                "GLCompute entry point {name:?} not found in SPIR-V module"
            )));
        }

        let spec_info = vk::SpecializationInfo::default()
            .map_entries(&spec_entries)
            .data(&spec_data);
        let mut stage_info = vk::PipelineShaderStageCreateInfo::default()
            .stage(vk::ShaderStageFlags::COMPUTE)
            .module(self.shader_module)
            .name(&c_name);
        if !spec_entries.is_empty() {
            stage_info = stage_info.specialization_info(&spec_info);
        }

        let layout = self.gpu.raw_pipeline_layout();
        let create_info = vk::ComputePipelineCreateInfo::default()
            .stage(stage_info)
            .layout(layout);

        // SAFETY: `self.shader_module`, `layout`, and `raw_pipeline_cache()` belong to
        // `self.gpu.raw_device()`; `name` was verified as a `GLCompute` `OpEntryPoint` in this
        // module, and `c_name`/`spec_entries`/`spec_data` stay live across the call.
        let pipelines = match unsafe {
            self.gpu.raw_device().create_compute_pipelines(
                self.gpu.raw_pipeline_cache(),
                &[create_info],
                None,
            )
        } {
            Ok(pipelines) => pipelines,
            Err((partial, code)) => {
                for pipeline in partial {
                    if pipeline != vk::Pipeline::null() {
                        // SAFETY: partially created pipeline was never submitted and belongs to
                        // `self.gpu.raw_device()`.
                        unsafe { self.gpu.raw_device().destroy_pipeline(pipeline, None) };
                    }
                }
                return Err(self
                    .gpu
                    .check("vkCreateComputePipelines", code)
                    .unwrap_err());
            }
        };

        let Some(&pipeline) = pipelines.first() else {
            return Err(GpuError::Load(format!(
                "{name}: vkCreateComputePipelines returned no pipeline handle"
            )));
        };
        if pipeline == vk::Pipeline::null() {
            return Err(GpuError::Load(format!(
                "{name}: vkCreateComputePipelines returned a null pipeline handle"
            )));
        }

        let id = NEXT_KERNEL_ID.fetch_add(1, Ordering::Relaxed);
        let handle = Arc::new(PipelineHandle {
            device: self.gpu.device().clone(),
            pipeline,
        });
        Ok(VulkanKernel {
            inner: Arc::new(VulkanKernelInner {
                gpu: self.gpu.clone(),
                handle,
                layout,
                name: name.to_owned(),
                id,
                args_mode: options.args_mode,
                local_size: options.local_size,
            }),
        })
    }
}

impl Module for VulkanModule {
    type Gpu = VulkanGpu;

    fn from_source(
        _gpu: &Arc<VulkanGpu>,
        _source: &str,
        _options: &CompileOptions,
    ) -> Result<Self, GpuError> {
        Err(GpuError::Invalid(
            "Vulkan backend requires precompiled SPIR-V via Module::from_image; runtime shader compilation is not bundled"
                .into(),
        ))
    }

    fn from_image(gpu: &Arc<VulkanGpu>, image: &[u8]) -> Result<Self, GpuError> {
        gpu.poison.check()?;
        let words = validate_spirv(image)?;
        let compute_entry_points = parse_compute_entry_points(&words)?;

        let create_info = vk::ShaderModuleCreateInfo::default().code(&words);
        // SAFETY: `words` is a live aligned slice of validated SPIR-V words and `gpu.raw_device()`
        // is live.
        let shader_module = unsafe { gpu.raw_device().create_shader_module(&create_info, None) }
            .map_err(|code| gpu.check("vkCreateShaderModule", code).unwrap_err())?;

        Ok(Self {
            gpu: gpu.clone(),
            shader_module,
            image_bytes: image.len() as u64,
            compute_entry_points,
        })
    }

    fn image_bytes(&self) -> u64 {
        self.image_bytes
    }

    fn kernel(&self, name: &str) -> Result<VulkanKernel, GpuError> {
        self.kernel_vulkan(name, &VulkanKernelOptions::default())
    }

    fn kernel_with(&self, name: &str, options: KernelOptions) -> Result<VulkanKernel, GpuError> {
        if options != KernelOptions::default() {
            return Err(GpuError::Invalid(format!(
                "{name}: CUDA-specific KernelOptions ({options:?}) are not supported on Vulkan; \
                 use VulkanModule::kernel_vulkan for Vulkan pipeline options"
            )));
        }
        self.kernel(name)
    }
}
