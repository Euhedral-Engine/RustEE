//! Placeholder Vulkan module and kernel types implementing [`Module`] and [`Kernel`].

use std::sync::Arc;

use crate::{CompileOptions, GpuError, Kernel, Module};

use super::VulkanGpu;

/// A Vulkan compute kernel entry point.
///
/// Thread safe (`Clone + Send + Sync`).
#[derive(Clone, Debug)]
pub struct VulkanKernel {
    name: String,
    id: u64,
}

impl Kernel for VulkanKernel {
    fn name(&self) -> &str {
        &self.name
    }

    fn id(&self) -> u64 {
        self.id
    }
}

/// A Vulkan shader module loaded on a [`VulkanGpu`].
///
/// Thread safe (`Send + Sync`).
#[derive(Debug)]
pub struct VulkanModule {
    _private: (),
}

impl Module for VulkanModule {
    type Gpu = VulkanGpu;

    fn from_source(
        _gpu: &Arc<VulkanGpu>,
        _source: &str,
        _options: &CompileOptions,
    ) -> Result<Self, GpuError> {
        Err(GpuError::Invalid(
            "Vulkan modules are not implemented yet".into(),
        ))
    }

    fn from_image(_gpu: &Arc<VulkanGpu>, _image: &[u8]) -> Result<Self, GpuError> {
        Err(GpuError::Invalid(
            "Vulkan modules are not implemented yet".into(),
        ))
    }

    fn kernel(&self, _name: &str) -> Result<VulkanKernel, GpuError> {
        Err(GpuError::Invalid(
            "Vulkan modules are not implemented yet".into(),
        ))
    }
}
