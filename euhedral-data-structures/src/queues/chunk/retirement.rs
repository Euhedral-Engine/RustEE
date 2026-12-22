// verus: proven
//! Per-slot terminal permissions and their native disposal dispatch.

#[cfg(verus_keep_ghost)]
pub(super) mod packet;
pub(super) mod slots;

pub(in crate::queues) mod sealed {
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

        spec fn suffix(original: Seq<Self>, terminal: Self::Terminal, first: int, seen: ThreadView) -> bool;
        spec fn drained(terminal: Self::Terminal) -> bool;

        proof fn finish(original: Seq<Self>, terminal: Self::Terminal, seen: ThreadView)
            requires Self::suffix(original, terminal, original.len() as int, seen),
            ensures Self::drained(terminal);

        fn drop_terminal(
            &mut self, key: CleanupKey, slots: Ghost<Seq<Self>>, index: Ghost<usize>,
            state: Tracked<Self::Terminal>, view: Tracked<ViewSeen>,
        ) -> (rest: Tracked<Self::Terminal>)
            requires
                index@ < slots@.len(), *old(self) == slots@[index@ as int],
                Self::suffix(slots@, state@, index@ as int, view@@),
            ensures Self::suffix(slots@, rest@, index@ + 1, view@@),
            opens_invariants any
            no_unwind;
    }

    } // verus!
}
