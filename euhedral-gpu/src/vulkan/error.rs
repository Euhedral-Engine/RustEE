//! Vulkan error classification and sticky fault helpers.

use euhedral_graph::ControlError;
use euhedral_memory::vulkan::{VulkanError, vk};

use crate::{GpuError, Poison};

/// Normalized call label recorded on a poisoned device's first sticky fault.
pub const FAULT_CALL: &str = "device work";

/// Returns `true` when `result` represents a sticky Vulkan device fault (`VK_ERROR_DEVICE_LOST`).
pub fn is_fault(result: vk::Result) -> bool {
    result == vk::Result::ERROR_DEVICE_LOST
}

/// Classifies a non-success Vulkan `result` from `call` into [`GpuError::Fault`] or [`GpuError::Call`].
pub fn classify(call: &'static str, result: vk::Result) -> GpuError {
    let code = result.as_raw();
    let name = format!("{result:?}");
    if is_fault(result) {
        GpuError::Fault { call, code, name }
    } else {
        GpuError::Call { call, code, name }
    }
}

/// Converts a `euhedral-memory` [`VulkanError`] into a [`GpuError`].
pub fn from_vulkan(err: VulkanError) -> GpuError {
    match err {
        VulkanError::Load(msg) => GpuError::Load(msg),
        VulkanError::Unsupported(msg) => {
            GpuError::Load(format!("unsupported Vulkan capability: {msg}"))
        }
        VulkanError::NoDevice { .. } => GpuError::NotFound(err.to_string()),
        VulkanError::Invalid(msg) => GpuError::Invalid(msg),
        VulkanError::Call { call, code } => classify(call, code),
    }
}

fn cause_of(err: &GpuError) -> GpuError {
    match err {
        GpuError::Fault { code, name, .. } => GpuError::Fault {
            call: FAULT_CALL,
            code: *code,
            name: name.clone(),
        },
        other => other.clone(),
    }
}

/// Records `err` as the device's sticky cause when it is a device fault.
pub(crate) fn note_fault(poison: &Poison, err: &GpuError) {
    if matches!(err, GpuError::Fault { .. }) {
        poison.set(cause_of(err));
    }
}

/// Records `err` as the device's sticky cause regardless of error variant.
pub(crate) fn note_unrecoverable(poison: &Poison, err: &GpuError) {
    poison.set(cause_of(err));
}

/// Maps a [`GpuError`] into a [`ControlError`] for [`euhedral_graph::LaneControl`].
pub(crate) fn control_error(err: GpuError) -> ControlError {
    match err {
        GpuError::Busy => ControlError::Busy,
        GpuError::Invalid(what) => ControlError::Invalid(what),
        other => ControlError::Failed(other.to_string()),
    }
}
