// verus: proven
//! Per-slot terminal permissions and their native disposal dispatch.

#[cfg(verus_keep_ghost)]
pub(super) mod packet;
pub(super) mod slots;
#[cfg(verus_keep_ghost)]
pub(super) mod verus;

pub(in crate::queues) mod sealed {
    use crate::cleanup::Dropped;
    #[cfg(verus_keep_ghost)]
    use euhedral_weak_memory::thread_view::ThreadView;
    use euhedral_weak_memory::thread_view::ViewSeen;
    use vstd::prelude::*;

    verus! {

    pub struct CleanupKey {
        _private: (),
    }

    #[inline(always)]
    pub(in crate::queues::chunk) fn key() -> CleanupKey
        opens_invariants none
        no_unwind
    { CleanupKey { _private: () } }

    pub trait SlotRetirement: Sized {
        type Terminal;

        /// The payload type each remaining publication holds.
        type Item;

        spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool;
        spec fn drained(terminal: Self::Terminal) -> bool;

        /// The item of each remaining publication, by ticket.
        spec fn items(terminal: Self::Terminal) -> Map<int, Self::Item>;

        /// The ticket of the publication in the cell, when it holds one.
        spec fn slot_ticket(terminal: Self::Terminal, index: int) -> Option<int>;

        proof fn finish(original: Seq<Self>, terminal: Self::Terminal, seen: ThreadView)
            requires Self::suffix(original, terminal, original.len() as int, seen),
            ensures Self::drained(terminal), Self::items(terminal).dom().is_empty();
    }

    pub trait SlotDrop: SlotRetirement {
        fn drop_terminal_slice(
            slots: &mut [Self],
            key: CleanupKey,
            state: Tracked<Self::Terminal>,
            view: Tracked<ViewSeen>,
        ) -> (dropped: Tracked<Map<int, Dropped<Self::Item>>>)
            requires
                old(slots)@.len() <= usize::MAX,
                Self::suffix(old(slots)@, state@, 0, view@@),
            ensures
                dropped@.dom() == Self::items(state@).dom(),
                forall |ticket: int| #[trigger] dropped@.contains_key(ticket)
                    ==> dropped@[ticket].value() == Self::items(state@)[ticket],
            opens_invariants any
            no_unwind;
    }

    } // verus!
}
