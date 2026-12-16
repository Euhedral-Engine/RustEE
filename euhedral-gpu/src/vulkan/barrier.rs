//! Synchronization2 memory barrier presets and recording helper.

use euhedral_memory::vulkan::vk;

use super::VulkanGpu;

/// Pipeline stage and access masks for a Vulkan synchronization2 global memory barrier.
///
/// Thread safe (`Copy + Send + Sync`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryBarrier {
    pub src_stage: vk::PipelineStageFlags2,
    pub src_access: vk::AccessFlags2,
    pub dst_stage: vk::PipelineStageFlags2,
    pub dst_access: vk::AccessFlags2,
}

impl MemoryBarrier {
    /// Full memory barrier across all commands (all writes visible to all subsequent reads and writes).
    pub const fn full() -> Self {
        Self {
            src_stage: vk::PipelineStageFlags2::ALL_COMMANDS,
            src_access: vk::AccessFlags2::MEMORY_WRITE,
            dst_stage: vk::PipelineStageFlags2::ALL_COMMANDS,
            dst_access: vk::AccessFlags2::from_raw(
                vk::AccessFlags2::MEMORY_READ.as_raw() | vk::AccessFlags2::MEMORY_WRITE.as_raw(),
            ),
        }
    }

    /// Compute-shader writes visible to subsequent compute-shader reads and writes.
    pub const fn compute_to_compute() -> Self {
        Self {
            src_stage: vk::PipelineStageFlags2::COMPUTE_SHADER,
            src_access: vk::AccessFlags2::SHADER_WRITE,
            dst_stage: vk::PipelineStageFlags2::COMPUTE_SHADER,
            dst_access: vk::AccessFlags2::from_raw(
                vk::AccessFlags2::SHADER_READ.as_raw() | vk::AccessFlags2::SHADER_WRITE.as_raw(),
            ),
        }
    }

    /// Transfer writes visible to subsequent compute-shader reads and writes.
    pub const fn transfer_to_compute() -> Self {
        Self {
            src_stage: vk::PipelineStageFlags2::ALL_TRANSFER,
            src_access: vk::AccessFlags2::TRANSFER_WRITE,
            dst_stage: vk::PipelineStageFlags2::COMPUTE_SHADER,
            dst_access: vk::AccessFlags2::from_raw(
                vk::AccessFlags2::SHADER_READ.as_raw() | vk::AccessFlags2::SHADER_WRITE.as_raw(),
            ),
        }
    }

    /// Compute-shader writes visible to subsequent transfer reads and writes.
    pub const fn compute_to_transfer() -> Self {
        Self {
            src_stage: vk::PipelineStageFlags2::COMPUTE_SHADER,
            src_access: vk::AccessFlags2::SHADER_WRITE,
            dst_stage: vk::PipelineStageFlags2::ALL_TRANSFER,
            dst_access: vk::AccessFlags2::from_raw(
                vk::AccessFlags2::TRANSFER_READ.as_raw()
                    | vk::AccessFlags2::TRANSFER_WRITE.as_raw(),
            ),
        }
    }

    /// Transfer writes visible to subsequent transfer reads and writes.
    pub const fn transfer_to_transfer() -> Self {
        Self {
            src_stage: vk::PipelineStageFlags2::ALL_TRANSFER,
            src_access: vk::AccessFlags2::TRANSFER_WRITE,
            dst_stage: vk::PipelineStageFlags2::ALL_TRANSFER,
            dst_access: vk::AccessFlags2::from_raw(
                vk::AccessFlags2::TRANSFER_READ.as_raw()
                    | vk::AccessFlags2::TRANSFER_WRITE.as_raw(),
            ),
        }
    }

    /// Custom stage and access masks.
    pub const fn custom(
        src_stage: vk::PipelineStageFlags2,
        src_access: vk::AccessFlags2,
        dst_stage: vk::PipelineStageFlags2,
        dst_access: vk::AccessFlags2,
    ) -> Self {
        Self {
            src_stage,
            src_access,
            dst_stage,
            dst_access,
        }
    }

    /// Converts this barrier into a `vk::MemoryBarrier2`.
    pub fn as_vk(&self) -> vk::MemoryBarrier2<'static> {
        vk::MemoryBarrier2::default()
            .src_stage_mask(self.src_stage)
            .src_access_mask(self.src_access)
            .dst_stage_mask(self.dst_stage)
            .dst_access_mask(self.dst_access)
    }
}

/// Records `barrier` onto recording command buffer `cmd` via `vkCmdPipelineBarrier2` (core 1.3 or
/// `VK_KHR_synchronization2`).
///
/// # Safety
/// `cmd` must be a valid command buffer belonging to `gpu`'s logical device in the recording state.
pub unsafe fn record_barrier(gpu: &VulkanGpu, cmd: vk::CommandBuffer, barrier: MemoryBarrier) {
    let mem_barrier = [barrier.as_vk()];
    let dep_info = vk::DependencyInfo::default().memory_barriers(&mem_barrier);
    // SAFETY: caller guarantees `cmd` belongs to `gpu` and is in the recording state;
    // `mem_barrier` lives across the call.
    unsafe { gpu.cmd_pipeline_barrier2(cmd, &dep_info) };
}
