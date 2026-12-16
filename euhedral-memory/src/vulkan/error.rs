//! Error types for the dynamically loaded Vulkan backend.

use std::error::Error;
use std::fmt;

use ash::vk;

/// Error returned by Vulkan device discovery, creation, or API calls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VulkanError {
    /// Dynamic loading of the Vulkan loader library failed.
    Load(String),
    /// A Vulkan API call returned a non-success `vk::Result`.
    Call {
        call: &'static str,
        code: vk::Result,
    },
    /// The requested physical device ordinal is outside `0..count`.
    NoDevice { ordinal: usize, count: usize },
    /// A required Vulkan API version, feature, queue capability, or requested extension is missing.
    Unsupported(String),
    /// A caller-supplied argument or configuration value is invalid.
    Invalid(String),
}

impl VulkanError {
    /// Classifies a failed Vulkan API call `code` into a [`VulkanError::Call`].
    pub fn classify(call: &'static str, result: vk::Result) -> Self {
        Self::Call { call, code: result }
    }

    /// Returns `true` when this error is `VK_ERROR_DEVICE_LOST`.
    pub fn is_device_lost(&self) -> bool {
        matches!(
            self,
            Self::Call {
                code: vk::Result::ERROR_DEVICE_LOST,
                ..
            }
        )
    }
}

/// Classifies a failed Vulkan API call `result` into a [`VulkanError`].
pub fn classify(call: &'static str, result: vk::Result) -> VulkanError {
    VulkanError::classify(call, result)
}

impl fmt::Display for VulkanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Load(msg) => write!(f, "vulkan load: {msg}"),
            Self::Call { call, code } => write!(f, "{call}: {code:?} ({})", code.as_raw()),
            Self::NoDevice { ordinal, count } => {
                write!(f, "no Vulkan device at ordinal {ordinal} (found {count})")
            }
            Self::Unsupported(msg) => write!(f, "unsupported Vulkan capability: {msg}"),
            Self::Invalid(msg) => write!(f, "invalid Vulkan argument: {msg}"),
        }
    }
}

impl Error for VulkanError {}
