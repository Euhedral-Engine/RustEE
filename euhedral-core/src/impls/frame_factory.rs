use crate::frames::{Frame, TypedFrame};
use crate::internal::random;
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::topology::CpuInfo;
use euhedral_hashing::hasher_api;
use std::fmt;

type Create<D, F> = Box<dyn FnMut(u64, D) -> TypedFrame<F> + Send>;
type Replace<D, F> = Box<dyn FnMut(D, &mut TypedFrame<F>) + Send>;

/// Makes frames from data, or refills a recycled frame with new data. Usually owned by a
/// [`FrameManager`](super::FrameManager).
///
/// Every frame a factory made by [`new`](Self::new) touches gets the factory's id hash and the CPU the
/// factory was made on as its origin. A factory made by [`without_origin`](Self::without_origin)
/// reads no CPU topology and leaves the origin as its closures wrote it. A frame that comes out unordered gets a fresh routing seed each time, so frames of one
/// factory spread out unless they are ordered.
pub struct FrameFactory<D, F> {
    id_hash: u64,
    seed: u64,
    /// What every frame is stamped with: `None` stamps nothing (`without_origin`), `Some(None)`
    /// stamps no origin (a CPU `new` could not read).
    stamp: Option<Option<CpuInfo>>,
    create: Create<D, F>,
    replace: Replace<D, F>,
}

impl<D, F: Frame> FrameFactory<D, F> {
    /// `create` builds a frame from the factory's id hash and the data; `replace` puts new data into
    /// a recycled frame.
    pub fn new(
        create: impl FnMut(u64, D) -> TypedFrame<F> + Send + 'static,
        replace: impl FnMut(D, &mut TypedFrame<F>) + Send + 'static,
    ) -> Self {
        Self::with_origin(affinity::current_cpu_info().copied(), create, replace)
    }

    /// Like [`new`](Self::new), but stamps `origin` instead of reading the CPU.
    pub(crate) fn with_origin(
        origin: Option<CpuInfo>,
        create: impl FnMut(u64, D) -> TypedFrame<F> + Send + 'static,
        replace: impl FnMut(D, &mut TypedFrame<F>) + Send + 'static,
    ) -> Self {
        Self::with_stamp(Some(origin), create, replace)
    }

    fn with_stamp(
        stamp: Option<Option<CpuInfo>>,
        create: impl FnMut(u64, D) -> TypedFrame<F> + Send + 'static,
        replace: impl FnMut(D, &mut TypedFrame<F>) + Send + 'static,
    ) -> Self {
        Self {
            id_hash: hasher_api::mix(random::next_u64()),
            seed: random::next_u64(),
            stamp,
            create: Box::new(create),
            replace: Box::new(replace),
        }
    }

    /// Like [`new`](Self::new), but reads no CPU topology and never overwrites a frame's origin: the
    /// frame keeps what `create` and `replace` wrote. [`origin`](Self::origin) is `None`.
    pub fn without_origin(
        create: impl FnMut(u64, D) -> TypedFrame<F> + Send + 'static,
        replace: impl FnMut(D, &mut TypedFrame<F>) + Send + 'static,
    ) -> Self {
        Self::with_stamp(None, create, replace)
    }

    /// The id hash given to every frame this factory creates.
    pub fn id_hash(&self) -> u64 {
        self.id_hash
    }

    /// The CPU this factory was made on, stamped on every frame as its origin. `None` for a factory
    /// made by [`without_origin`](Self::without_origin).
    pub fn origin(&self) -> Option<CpuInfo> {
        self.stamp.flatten()
    }

    /// A new frame holding `data`.
    pub fn create(&mut self, data: D) -> TypedFrame<F> {
        let mut frame = (self.create)(self.id_hash, data);
        if !frame.header().is_ordered() {
            let seed = self.next_seed();
            frame.header_mut().randomize_hash(seed);
        }
        self.stamp_origin(&mut frame);
        frame
    }

    /// Puts `data` into a recycled `frame`. A frame that was, or becomes, unordered gets a fresh
    /// routing seed.
    pub fn replace(&mut self, data: D, frame: &mut TypedFrame<F>) {
        let was_parallel = !frame.header().is_ordered();
        frame.header_mut().reset_hash();
        (self.replace)(data, frame);
        if was_parallel || !frame.header().is_ordered() {
            let seed = self.next_seed();
            frame.header_mut().randomize_hash(seed);
        }
        self.stamp_origin(frame);
    }

    fn stamp_origin(&self, frame: &mut TypedFrame<F>) {
        if let Some(origin) = self.stamp {
            frame.header_mut().set_origin(origin);
        }
    }

    fn next_seed(&mut self) -> u64 {
        let seed = self.seed;
        self.seed = seed.wrapping_add(1);
        seed
    }
}

impl<D, F> fmt::Debug for FrameFactory<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrameFactory")
            .field("id_hash", &self.id_hash)
            .field("origin", &self.stamp.flatten())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/impls/frame_factory/tests.rs"]
mod tests;
