//! Opaque library calls on the stepped fake device.

use std::fmt;
use std::sync::{Arc, Weak};

use crate::GpuError;

use super::{FakeFault, FakeGpu, FakeMemory, QOp};

/// A range on one open fake device. Keeping a range does not keep its allocation live.
#[derive(Clone, Debug)]
pub struct FakeBuffer {
    device: Weak<FakeGpu>,
    addr: u64,
    bytes: usize,
}

/// The declared read and write bindings of a running fake library call.
pub struct FakeLibraryMemory<'a> {
    call: &'a FakeLibraryCall,
    memory: &'a mut FakeMemory,
}

impl fmt::Debug for FakeLibraryMemory<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FakeLibraryMemory")
            .field("call", self.call)
            .finish_non_exhaustive()
    }
}

impl FakeLibraryMemory<'_> {
    /// Reads the named input range.
    pub fn read(&self, name: &str) -> Result<&[u8], FakeFault> {
        let range = binding(&self.call.reads, name)?;
        self.memory.bytes(range.addr, range.bytes)
    }

    /// Writes the named output range.
    pub fn write(&mut self, name: &str) -> Result<&mut [u8], FakeFault> {
        let range = binding(&self.call.writes, name)?;
        self.memory.bytes_mut(range.addr, range.bytes)
    }
}

fn binding<'a>(
    bindings: &'a [(&'static str, FakeBuffer)],
    name: &str,
) -> Result<&'a FakeBuffer, FakeFault> {
    bindings
        .iter()
        .find(|(key, _)| *key == name)
        .map(|(_, range)| range)
        .ok_or(FakeFault::IllegalAddress)
}

type Action = dyn Fn(&mut FakeLibraryMemory<'_>) -> Result<(), FakeFault> + Send + Sync;

/// A reusable fake library operation with named device ranges and a scripted result.
/// The action runs during a device step. It must not reenter or retain the device.
#[derive(Clone)]
pub struct FakeLibraryCall {
    name: &'static str,
    reads: Arc<[(&'static str, FakeBuffer)]>,
    writes: Arc<[(&'static str, FakeBuffer)]>,
    action: Arc<Action>,
}

impl fmt::Debug for FakeLibraryCall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FakeLibraryCall")
            .field("name", &self.name)
            .field("reads", &self.reads)
            .field("writes", &self.writes)
            .finish_non_exhaustive()
    }
}

impl FakeLibraryCall {
    /// Creates a call. Names must be unique within the read list and within the write list.
    /// A read and a write may name the same range.
    pub fn new(
        name: &'static str,
        reads: &[(&'static str, FakeBuffer)],
        writes: &[(&'static str, FakeBuffer)],
        action: impl Fn(&mut FakeLibraryMemory<'_>) -> Result<(), FakeFault> + Send + Sync + 'static,
    ) -> Result<Self, GpuError> {
        for bindings in [reads, writes] {
            for (index, (key, _)) in bindings.iter().enumerate() {
                if bindings[..index]
                    .iter()
                    .any(|(existing, _)| existing == key)
                {
                    return Err(GpuError::Invalid(format!(
                        "duplicate library binding {key}"
                    )));
                }
            }
        }
        Ok(Self {
            name,
            reads: Arc::from(reads),
            writes: Arc::from(writes),
            action: Arc::new(action),
        })
    }

    pub(super) fn name(&self) -> &'static str {
        self.name
    }

    fn bindings(&self) -> impl Iterator<Item = &(&'static str, FakeBuffer)> {
        self.reads.iter().chain(self.writes.iter())
    }

    pub(super) fn run(&self, memory: &mut FakeMemory) -> Result<(), GpuError> {
        for (_, range) in self.bindings() {
            memory
                .range(range.addr, range.bytes)
                .map_err(|fault| fault.error_at(self.name))?;
        }
        (self.action)(&mut FakeLibraryMemory { call: self, memory })
            .map_err(|fault| fault.error_at(self.name))
    }
}

impl FakeGpu {
    /// Names a live buffer range for a fake library call. The caller keeps the allocation
    /// live through execution.
    pub fn buffer(self: &Arc<Self>, addr: u64, bytes: usize) -> Result<FakeBuffer, GpuError> {
        self.lock().memory.range(addr, bytes).map_err(|_| {
            GpuError::Invalid(format!(
                "library buffer at {addr:#x} ({bytes} bytes) is outside a live allocation"
            ))
        })?;
        Ok(FakeBuffer {
            device: Arc::downgrade(self),
            addr,
            bytes,
        })
    }

    pub(super) fn push_library(
        &self,
        index: usize,
        lane: u16,
        call: &FakeLibraryCall,
    ) -> Result<(), GpuError> {
        let caller = super::FakeCaller::here();
        let mut state = self.lock();
        for (key, range) in call.bindings() {
            let FakeBuffer {
                device,
                addr,
                bytes,
            } = range;
            if !std::ptr::eq(device.as_ptr(), self) {
                return Err(GpuError::Invalid(format!(
                    "library binding {key} at {addr:#x} ({bytes} bytes) belongs to another device"
                )));
            }
            state
                .memory
                .range(*addr, *bytes)
                .map_err(|_| GpuError::Invalid(format!(
                    "library binding {key} at {addr:#x} ({bytes} bytes) is outside a live allocation"
                )))?;
        }
        state.push(index, lane, QOp::LibraryCall(call.clone()), caller);
        Ok(())
    }
}
