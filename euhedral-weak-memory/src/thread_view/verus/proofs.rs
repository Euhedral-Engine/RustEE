// verus: proven
// Derived from source/vstd/thread_view.rs in the Verus project (https://github.com/verus-lang/verus), branch `irc11`, commit d2b273e8.
// License: MIT, Copyright (c) 2021 The Verus Contributors (see LICENSE-MIT in this crate).
// Changes: the three proof functions of `ViewAt` whose bodies Verus checks, moved here from `thread_view.rs` unchanged.
//! The proved lemmas of [`ViewAt`], from the axioms in `thread_view`.
use crate::thread_view::*;

verus! {

impl<T> ViewAt<T> {
    /// Creates a new [`ViewAt`] from the given permission and lower bound on the synchronizing view.
    /// This permission will be safe to start using at some view that is larger than the given view `sn`,
    /// represented by the [`ViewSeen`] returned by this operation.
    pub proof fn new_incl(tracked t: T, tracked vs_0: ViewSeen) -> (tracked (va, vs): (
        Self,
        ViewSeen,
    ))
        ensures
            va.value() == t,
            va.thread_view() == vs@,
            va.thread_view().contains(vs_0@),
    {
        broadcast use group_thread_view_axioms;

        let tracked (va, vs) = ViewAt::new(t);
        let tracked vs = vs.join(vs_0);
        let tracked va = va.weaken(vs@);
        (va, vs)
    }

    /// Given two [`ViewAt`] permissions, they can be joined into a single [`ViewAt`] permission,
    /// whose inner permission a tuple of the original inner permissions,
    /// and whose synchronizing view is the join of the original synchronizing views.
    pub proof fn join_tup<U>(tracked v0: ViewAt<T>, tracked v1: ViewAt<U>) -> (tracked out: ViewAt<
        (T, U),
    >)
        ensures
            out.thread_view() == v0.thread_view().join(v1.thread_view()),
            out.value().0 == v0.value(),
            out.value().1 == v1.value(),
    {
        let view0 = v0.thread_view();
        let view1 = v1.thread_view();
        let view_join = view0.join(view1);
        assert(view_join.contains(view0)) by {
            ThreadView::join_contains(view0, view1);
        }
        assert(view_join.contains(view1)) by {
            ThreadView::join_comm(view0, view1);
            ThreadView::join_contains(view1, view0);
        }
        let tracked v0 = v0.weaken(view_join);
        let tracked v1 = v1.weaken(view_join);
        ViewAt::join_tup_inner(v0, v1)
    }

    /// Given a proof closure `f`, it can be applied to a resource `self` which is ``under" a [`ViewAt`].
    /// The resulting resource will be returned under a [`ViewAt`] at some larger view than the original resource.
    pub proof fn apply_fn<U>(
        tracked self,
        tracked f: proof_fn[Once](tracked v1: T) -> tracked U,
    ) -> (tracked out: ViewAt<U>)
        requires
            f.requires((self.value(),)),
        ensures
            f.ensures((self.value(),), out.value()),
            out.thread_view().contains(self.thread_view()),
    {
        let tracked va_f = ViewAt::new(f).0;
        let view1 = va_f.thread_view();
        let view2 = self.thread_view();
        let view_join = view1.join(view2);
        assert(view_join.contains(view1)) by {
            ThreadView::join_contains(view1, view2);
        }
        assert(view_join.contains(view2)) by {
            ThreadView::join_comm(view1, view2);
            ThreadView::join_contains(view2, view1);
        }
        let tracked va_f = va_f.weaken(view_join);
        let tracked va_t = self.weaken(view_join);
        va_t.apply_fn_inner(va_f)
    }
}

} // verus!
