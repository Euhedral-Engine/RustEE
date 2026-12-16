//! Placeholder Vulkan graph and sequence types implementing [`Graph`] and [`Sequence`].

use std::marker::PhantomData;

use euhedral_graph::Marker;

use crate::{Fingerprint, GpuError, Graph, GraphHold, Sequence};

use super::{VulkanEnqueue, VulkanGpu, VulkanKernel, VulkanQueue, VulkanStream};

/// Recurring submission sequence over Vulkan streams.
#[derive(Debug)]
pub struct VulkanSequence<'a> {
    _marker: PhantomData<&'a ()>,
}

impl Sequence for VulkanSequence<'_> {
    type Kernel = VulkanKernel;
    type Enqueue<'a> = VulkanEnqueue<'a>;

    fn submit(
        &mut self,
        _stream: usize,
        _f: impl FnOnce(&mut VulkanEnqueue<'_>) -> Result<(), GpuError>,
    ) -> Result<(), GpuError> {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn order(&mut self, _after: usize, _before: usize) -> Result<(), GpuError> {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn library_stream_requested(&self) -> bool {
        false
    }
}

/// Recorded executable sequence of Vulkan operations.
///
/// `Send` and not `Sync`.
#[derive(Debug)]
pub struct VulkanGraph {
    _private: (),
}

impl Graph for VulkanGraph {
    type Gpu = VulkanGpu;

    fn fingerprint(&self) -> Fingerprint {
        Fingerprint(0, 0)
    }

    fn launches(&self) -> usize {
        0
    }

    fn replay(&mut self, _stream: &mut VulkanStream) -> Result<(), GpuError> {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }

    fn replay_on(
        &mut self,
        _lane: &VulkanQueue,
        _waits: &[Marker],
        _hold: &mut GraphHold,
    ) -> Result<(), GpuError> {
        Err(GpuError::Invalid(
            "Vulkan graphs are not implemented yet".into(),
        ))
    }
}
