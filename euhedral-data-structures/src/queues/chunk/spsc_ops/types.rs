// verus: proven
//! Internal linear invariant context types for unified SPSC slot publication and growth linking.

use crate::queues::verus::bounded_physical::live::WriterProgress;
use crate::queues::verus::bounded_physical::parked::ParkedSlot;
use crate::queues::verus::bounded_physical::publications::ActivePublications;
use crate::queues::verus::bounded_physical::{Cells, LoanedCell, ReaderProgress};
use crate::queues::verus::bounded_spsc::{RearReservation, WindowParts};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_physical::life::{Life, Reader};
use crate::queues::verus::growing_physical::parts::LifeParts;
use crate::queues::verus::growing_spsc::GrowingSpscParts;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub(super) type BoundedCommitCtx<R, E, V> = (
    WindowParts<R>,
    Cells<V>,
    Ghost<Map<usize, (int, FrontMessage<V>)>>,
    GhostVarAuth<ReaderProgress>,
    Ghost<LoanedCell<V>>,
    Map<usize, E>,
    GhostVarAuth<WriterProgress>,
    ParkedSlot,
    ActivePublications<R, V>,
    RearReservation,
    Ghost<(nat, ThreadView)>,
    Ghost<Cells<V>>,
);

pub(super) type GrowingCommitCtx<R, E, V> = (
    GrowingSpscParts<R, E, V>,
    Life<Option<R>, E, V>,
    GhostVar<Reader<Option<R>, E>>,
    Ghost<LifeParts<Option<R>, E, V>>,
    Ghost<Life<Option<R>, E, V>>,
);

} // verus!
