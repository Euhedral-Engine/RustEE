//! The CUDA backend (feature `cuda`).
//!
//! It takes `euhedral-memory`'s shared [`Driver`] and [`Device`], so there is one loaded driver and one primary
//! context, and looks up its extra entry points ([`fns::GpuFns`]) in the same library.

mod enqueue;
pub mod fns;
mod graph;
mod lane;
mod launch;
mod module;
pub mod nvrtc;
mod retire;
mod stream;
mod tensor_map;
pub mod texture;

pub use enqueue::CudaEnqueue;
pub use graph::{CudaGraph, CudaSequence};
pub use lane::CudaLaneEnqueue;
pub use module::{CudaKernel, CudaModule};
pub use nvrtc::{Nvrtc, Target};
#[cfg(feature = "test-hooks")]
pub use stream::leaked_shared_sides;
pub use stream::{CudaQueue, CudaStream};
pub use texture::{Address, Filter, Format, TexObject, View};

use std::sync::Arc;

use euhedral_memory::cuda::{CudaError, Device, Driver};

use euhedral_graph::{DeviceHealth, LaneId};

use enqueue::Mode;

use crate::{
    DeviceAttributes, Fingerprint, Gpu, GpuError, GraphHold, Poison, Rerecorded, StreamOptions,
};

use fns::{
    ATTR_CC_MAJOR, ATTR_CC_MINOR, ATTR_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
    ATTR_MAX_THREADS_PER_MULTIPROCESSOR, ATTR_MULTIPROCESSOR_COUNT, GpuFns,
};

/// Device faults: the context is lost and the device is poisoned. These are the codes for which the driver says
/// further work returns the same error or the process must be relaunched:
/// - 214 uncorrectable ECC error, 220 uncorrectable NVLink error, 226 contained error (an error contained to the
///   context);
/// - 700 illegal address, 702 launch timeout, 709 destroyed context, 710 assert;
/// - 714 hardware stack error, 715 illegal instruction, 716 misaligned address, 717 invalid address space, 718
///   invalid program counter, 719 launch failed;
/// - 721 tensor memory leak, and 999 unknown.
pub(crate) fn is_fault(code: i32) -> bool {
    matches!(
        code,
        214 | 220 | 226 | 700 | 702 | 709 | 710 | 714..=719 | 721 | 999
    )
}

/// The `call` of a device fault recorded as the device's cause. The cause says what failed (the code and its name), not
/// which call noticed: the callback that reports the faulting work and the look at the device that finds the fault
/// first are two routes to the same fault, and the cause must not depend on which came first.
pub(crate) const FAULT_CALL: &str = "device work";

/// What the device records for `err`: a device fault without the observing call, anything else as it is.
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

/// Records `err` as the device's cause when it is a device fault.
pub(crate) fn note_fault(poison: &Poison, err: &GpuError) {
    if matches!(err, GpuError::Fault { .. }) {
        poison.set(cause_of(err));
    }
}

/// Records `err` as the device's cause whatever it is: for a query that fails in a way nobody can recover from, where
/// carrying on would strand the continuations behind it.
pub(crate) fn note_unrecoverable(poison: &Poison, err: &GpuError) {
    poison.set(cause_of(err));
}

/// The error for driver `code` of `call`: a [`GpuError::Fault`] for a device fault, else a [`GpuError::Call`].
pub(crate) fn classify(call: &'static str, code: i32, name: String) -> GpuError {
    if is_fault(code) {
        GpuError::Fault { call, code, name }
    } else {
        GpuError::Call { call, code, name }
    }
}

pub(crate) fn from_cuda(e: CudaError) -> GpuError {
    classify(e.call, e.code, e.name)
}

/// A CUDA device: `euhedral-memory`'s device, plus the entry points this crate adds.
#[derive(Debug)]
pub struct CudaGpu {
    device: Arc<Device>,
    pub(crate) fns: GpuFns,
    pub(crate) poison: Poison,
    /// The device's dead flag, shared by every pool over its streams.
    pub(crate) health: Arc<DeviceHealth>,
    arch: (i32, i32),
    attributes: DeviceAttributes,
    driver_version: i32,
}

impl CudaGpu {
    /// Opens device `ordinal` on the process's shared driver.
    pub fn open(ordinal: i32) -> Result<Arc<Self>, GpuError> {
        let driver = Driver::shared().map_err(GpuError::Load)?;
        let device = Device::open(driver, ordinal).map_err(from_cuda)?;
        Self::from_device(device)
    }

    /// A GPU over the exact [`Device`] (and so the same primary context) that `euhedral-memory`'s backends use.
    pub fn from_device(device: Arc<Device>) -> Result<Arc<Self>, GpuError> {
        let fns = GpuFns::load(&device.driver)?;
        let attribute = |attr| -> Result<i32, GpuError> {
            let mut value = 0;
            // SAFETY: an out pointer; the attribute and the device handle are plain integers.
            let code = unsafe { (fns.device_get_attribute)(&mut value, attr, device.ordinal) };
            device
                .driver
                .check("cuDeviceGetAttribute", code)
                .map_err(from_cuda)?;
            Ok(value)
        };
        let arch = (attribute(ATTR_CC_MAJOR)?, attribute(ATTR_CC_MINOR)?);
        // A count or a limit that is not positive is a driver that does not know the attribute (or a broken one): a planner
        // would divide by it, so the open fails.
        let positive = |name: &str, attr| -> Result<u32, GpuError> {
            u32::try_from(attribute(attr)?)
                .ok()
                .filter(|&v| v > 0)
                .ok_or_else(|| {
                    GpuError::Invalid(format!(
                        "the driver reports no positive {name} for the device"
                    ))
                })
        };
        let attributes = DeviceAttributes {
            multiprocessors: positive("multiprocessor count", ATTR_MULTIPROCESSOR_COUNT)?,
            max_shared_memory_per_block_optin: positive(
                "per-block shared-memory opt-in limit",
                ATTR_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
            )?,
            max_threads_per_multiprocessor: positive(
                "max threads per multiprocessor",
                ATTR_MAX_THREADS_PER_MULTIPROCESSOR,
            )?,
        };
        let mut driver_version = 0;
        // SAFETY: an out pointer.
        let code = unsafe { (fns.driver_get_version)(&mut driver_version) };
        device
            .driver
            .check("cuDriverGetVersion", code)
            .map_err(from_cuda)?;
        Ok(Arc::new(Self {
            device,
            fns,
            poison: Poison::new(),
            health: DeviceHealth::new(),
            arch,
            attributes,
            driver_version,
        }))
    }

    pub fn device(&self) -> &Arc<Device> {
        &self.device
    }

    /// The device's compute capability.
    pub fn arch(&self) -> (i32, i32) {
        self.arch
    }

    /// The driver's CUDA version, for example 13040.
    pub fn driver_version(&self) -> i32 {
        self.driver_version
    }

    /// `Ok` for `CUDA_SUCCESS`; else the error, and a device fault poisons the device.
    pub(crate) fn check(&self, call: &'static str, code: i32) -> Result<(), GpuError> {
        match self.device.driver.check(call, code) {
            Ok(()) => Ok(()),
            Err(e) => {
                let err = from_cuda(e);
                note_fault(&self.poison, &err);
                Err(err)
            }
        }
    }

    /// A test hook (feature `test-hooks`): poisons the device as an observed fault would.
    #[cfg(feature = "test-hooks")]
    pub fn poison_for_test(&self, what: &str) {
        self.fail_invalid(what);
    }

    /// Poisons the device with a misuse that desynchronizes its bookkeeping, which must never pass silently.
    pub(crate) fn fail_invalid(&self, what: &str) {
        note_unrecoverable(&self.poison, &GpuError::Invalid(what.into()));
    }

    /// As [`check`](Self::check), for a call whose failure leaves the device unusable whatever the code: the device
    /// is poisoned with it.
    pub(crate) fn fail(&self, call: &'static str, code: i32) -> GpuError {
        let err = match self.device.driver.check(call, code) {
            Ok(()) => classify(call, code, "unknown".into()),
            Err(e) => from_cuda(e),
        };
        note_unrecoverable(&self.poison, &err);
        err
    }
}

impl Gpu for CudaGpu {
    type Stream = CudaStream;
    type Module = CudaModule;
    type Kernel = CudaKernel;
    type Graph = CudaGraph;
    type Sequence<'a> = CudaSequence<'a>;

    fn open_lanes_at(
        self: &Arc<Self>,
        first: LaneId,
        names: &[&str],
        options: &[StreamOptions],
    ) -> Result<Vec<CudaStream>, GpuError> {
        CudaStream::open(self, first, names, options)
    }

    fn attributes(&self) -> DeviceAttributes {
        self.attributes
    }

    fn poisoned(&self) -> Option<GpuError> {
        self.poison.get()
    }

    fn record<F>(&self, streams: &mut [&mut CudaStream], f: F) -> Result<CudaGraph, GpuError>
    where
        F: FnOnce(&mut CudaSequence<'_>) -> Result<(), GpuError>,
    {
        // The graph keeps its device alive: the streams hold the `Arc`.
        let gpu = streams
            .first()
            .ok_or_else(|| GpuError::Invalid("a recording needs a stream".into()))?
            .gpu
            .clone();
        let count = streams.len();
        let dests = streams
            .iter_mut()
            .map(|s| enqueue::Dest::Stream(s))
            .collect();
        let (rec, graph) = gpu.capture(dests, None, f)?;
        gpu.instantiate(rec, graph, count)
    }

    fn record_on<F>(
        &self,
        lanes: &[&CudaQueue],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<CudaGraph, GpuError>
    where
        F: FnOnce(&mut CudaSequence<'_>) -> Result<(), GpuError>,
    {
        let gpu = lanes
            .first()
            .ok_or_else(|| GpuError::Invalid("a recording needs a lane".into()))?
            .gpu
            .clone();
        let dests = lanes.iter().map(|l| enqueue::Dest::Lane(l)).collect();
        let (rec, graph) = gpu.capture(dests, Some(hold), f)?;
        gpu.instantiate(rec, graph, lanes.len())
    }

    fn rerecord_on<F>(
        &self,
        graph: &mut CudaGraph,
        lanes: &[&CudaQueue],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut CudaSequence<'_>) -> Result<(), GpuError>,
    {
        let gpu = graph.gpu().clone();
        let dests = lanes.iter().map(|l| enqueue::Dest::Lane(l)).collect();
        let (rec, new) = gpu.capture(dests, Some(hold), f)?;
        graph.replace(rec, new, lanes.len())
    }

    fn rerecord<F>(
        &self,
        graph: &mut CudaGraph,
        streams: &mut [&mut CudaStream],
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut CudaSequence<'_>) -> Result<(), GpuError>,
    {
        let gpu = graph.gpu().clone();
        let count = streams.len();
        let dests = streams
            .iter_mut()
            .map(|s| enqueue::Dest::Stream(s))
            .collect();
        let (rec, new) = gpu.capture(dests, None, f)?;
        graph.replace(rec, new, count)
    }

    fn fingerprint<F>(&self, streams: usize, f: F) -> Result<Fingerprint, GpuError>
    where
        F: FnOnce(&mut CudaSequence<'_>) -> Result<(), GpuError>,
    {
        Ok(self.probe(Mode::Probe, streams, f)?.hasher.finish())
    }

    fn update<F>(&self, graph: &mut CudaGraph, f: F) -> Result<(), GpuError>
    where
        F: FnOnce(&mut CudaSequence<'_>) -> Result<(), GpuError>,
    {
        graph.update(f)
    }

    fn unchanged<F>(&self, graph: &mut CudaGraph, f: F) -> Result<Option<bool>, GpuError>
    where
        F: FnOnce(&mut CudaSequence<'_>) -> Result<(), GpuError>,
    {
        graph.unchanged(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fault_codes_are_classified() {
        assert!(is_fault(700) && is_fault(719) && is_fault(710));
        for sticky in [214, 220, 226, 702, 709, 714, 715, 716, 717, 718, 721, 999] {
            assert!(is_fault(sticky), "{sticky}");
        }
        assert!(!is_fault(1) && !is_fault(600) && !is_fault(0) && !is_fault(101) && !is_fault(222));
        assert!(matches!(
            classify("k", 700, "X".into()),
            GpuError::Fault { code: 700, .. }
        ));
        assert!(matches!(
            classify("k", 1, "X".into()),
            GpuError::Call { code: 1, .. }
        ));
    }

    #[test]
    fn only_faults_poison_by_default_but_an_unrecoverable_failure_always_does() {
        let poison = Poison::new();
        note_fault(&poison, &classify("k", 101, "INVALID_DEVICE".into()));
        assert_eq!(
            poison.get(),
            None,
            "an ordinary error leaves the device usable"
        );
        note_fault(&poison, &classify("k", 700, "ILLEGAL_ADDRESS".into()));
        let cause = Some(GpuError::Fault {
            call: FAULT_CALL,
            code: 700,
            name: "ILLEGAL_ADDRESS".into(),
        });
        assert_eq!(poison.get(), cause);
        // The cause does not name the call that noticed: the same fault from another call records the same value.
        let again = Poison::new();
        note_unrecoverable(
            &again,
            &classify("cuEventQuery", 700, "ILLEGAL_ADDRESS".into()),
        );
        assert_eq!(again.get(), cause);
        let other = Poison::new();
        note_unrecoverable(
            &other,
            &classify("cuEventQuery", 101, "INVALID_DEVICE".into()),
        );
        assert!(matches!(
            other.get(),
            Some(GpuError::Call { code: 101, .. })
        ));
    }
}
