// verus: trusted
//! Public [`Sink`] trait erasure bridge and one-line dispatch to verified sink push methods.
//!
//! Verus's `#[verus_spec(with ...)]` cannot be overridden on a trait method, while native Rust
//! requires an unsealed `Sink::push(&mut self, item: T) -> Result<(), T>` with no extra supertrait.
//! Under `verus_keep_ghost`, `Sink::push` delegates to `SinkPush::push_with_view`, and every
//! built-in verified sink (`Vec`, `VecDeque`, `PlainQueue`, `Producer<Single>`) delegates directly
//! to the exact same verified function in both builds.

use super::{push_vec, push_vec_deque};
use crate::queues::plain_queue::PlainQueue;
use crate::queues::queue::{Producer, Single, SlotStorage};
use std::collections::VecDeque;

#[cfg(verus_keep_ghost)]
use super::SinkSpec;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::Multi;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
/// Somewhere a [`Consumer`](crate::queues::Consumer) can move elements to: a queue's producer, or a
/// collection.
pub trait Sink<T> {
    /// Takes `item`, or hands it back on refusal.
    /// A bounded queue may refuse when its producer sees no free slot.
    fn push(&mut self, item: T) -> Result<(), T>;
}

#[cfg(not(verus_keep_ghost))]
impl<T> Sink<T> for Vec<T> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        push_vec(self, item)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Sink<T> for VecDeque<T> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        push_vec_deque(self, item)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Sink<T> for PlainQueue<T> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Single, S> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Verus-checked push implementation paired with [`Sink`].
pub trait SinkPush<T>: SinkSpec<T> {
    fn push_with_view(
        &mut self,
        item: T,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (result: Result<(), T>)
        requires
            old(self).sink_ready(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            final(self).sink_ready(final(view)@),
            old(self).sink_always_accepts() ==> result.is_ok(),
            match result {
                Ok(()) => Self::sink_accepted(old(self), final(self), item, old(view)@, final(view)@),
                Err(returned) => returned == item
                    && Self::sink_refused(old(self), final(self), item, old(view)@, final(view)@),
            },
        opens_invariants any;
}

} // verus!

#[cfg(verus_keep_ghost)]
/// Somewhere a [`Consumer`](crate::queues::Consumer) can move elements to: a queue's producer, or a
/// collection.
#[verus_verify]
pub trait Sink<T>: SinkPush<T> {
    /// Takes `item`, or hands it back on refusal.
    /// A bounded queue may refuse when its producer sees no free slot.
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            old(self).sink_ready(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            final(self).sink_ready(final(view)@),
            old(self).sink_always_accepts() ==> result.is_ok(),
            match result {
                Ok(()) => Self::sink_accepted(old(self), final(self), item, old(view)@, final(view)@),
                Err(returned) => returned == item
                    && Self::sink_refused(old(self), final(self), item, old(view)@, final(view)@),
            },
        opens_invariants any
    )]
    fn push(&mut self, item: T) -> Result<(), T> {
        verus_exec_expr! { self.push_with_view(item, Tracked(view)) }
    }
}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T> SinkPush<T> for Vec<T> {
    #[inline]
    fn push_with_view(&mut self, item: T, view: Tracked<&mut ViewSeen>) -> Result<(), T> {
        proof! { ThreadView::contains_refl(view@@); }
        push_vec(self, item)
    }
}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T> Sink<T> for Vec<T> {}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T> SinkPush<T> for VecDeque<T> {
    #[inline]
    fn push_with_view(&mut self, item: T, view: Tracked<&mut ViewSeen>) -> Result<(), T> {
        proof! { ThreadView::contains_refl(view@@); }
        push_vec_deque(self, item)
    }
}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T> Sink<T> for VecDeque<T> {}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T> SinkPush<T> for PlainQueue<T> {
    #[inline]
    fn push_with_view(&mut self, item: T, view: Tracked<&mut ViewSeen>) -> Result<(), T> {
        proof! {
            ThreadView::contains_refl(view@@);
        }
        self.offer(item)
    }
}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T> Sink<T> for PlainQueue<T> {}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T, S: SlotStorage<T>> SinkPush<T> for Producer<T, Single, S> {
    #[inline]
    fn push_with_view(&mut self, item: T, view: Tracked<&mut ViewSeen>) -> Result<(), T> {
        proof_decl! {
            let tracked view = view.get();
            let tracked _receipt;
        }
        proof_with! { Tracked(&mut *view) => Tracked(_receipt) }
        self.offer(item)
    }
}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Single, S> {}

#[cfg(verus_keep_ghost)]
#[verus_verify]
impl<T, S: SlotStorage<T>> SinkPush<T> for Producer<T, Multi, S> {
    #[inline]
    #[verifier::external_body]
    fn push_with_view(&mut self, item: T, _view: Tracked<&mut ViewSeen>) -> Result<(), T> {
        self.offer(item)
    }
}
