// verus: proven
use super::super::*;

verus! {
/// Permission to access a particular cell at or after the view published by its owner.
pub tracked struct OwnedPermission<T> {
    held: ViewAt<FracGhost<T>>,
}

impl<T> OwnedPermission<T> {
    pub closed spec fn id(&self) -> Loc {
        self.held.value().id()
    }

    pub closed spec fn fraction(&self) -> real {
        self.held.value().frac()
    }

    pub closed spec fn value(&self) -> T {
        self.held.value()@
    }

    pub closed spec fn thread_view(&self) -> ThreadView {
        self.held.thread_view()
    }

    pub(in crate::sync) proof fn freeze(tracked self) -> (tracked held: ViewAt<FracGhost<T>>)
        ensures
            held.value().id() == self.id(),
            held.value().frac() == self.fraction(),
            held.value()@ == self.value(),
            held.thread_view() == self.thread_view(),
    {
        self.held
    }

    pub(in crate::sync) proof fn from_frozen(tracked held: ViewAt<FracGhost<T>>) -> (tracked permission: Self)
        ensures
            permission.id() == held.value().id(),
            permission.fraction() == held.value().frac(),
            permission.value() == held.value()@,
            permission.thread_view() == held.thread_view(),
    {
        Self { held }
    }

    pub(in crate::sync::owned) proof fn acquire(tracked self, tracked seen: ViewSeen)
        -> (tracked held: FracGhost<T>)
        requires seen@.contains(self.thread_view()),
        ensures
            held.id() == self.id(),
            held.frac() == self.fraction(),
            held@ == self.value(),
    {
        self.held.into_inner(seen)
    }

    pub(in crate::sync::owned) proof fn publish(tracked resource: FracGhost<T>, tracked seen: ViewSeen)
        -> (tracked (permission, after): (Self, ViewSeen))
        ensures
            permission.id() == resource.id(),
            permission.fraction() == resource.frac(),
            permission.value() == resource@,
            permission.thread_view() == after@,
            after@.contains(seen@),
    {
        let tracked (held, after) = ViewAt::new_incl(resource, seen);
        (Self { held }, after)
    }

    /// Shares a read permission between two readers.
    pub proof fn split(tracked self, tracked seen: ViewSeen)
        -> (tracked (left, right, after): (Self, Self, ViewSeen))
        requires seen@.contains(self.thread_view()),
        ensures
            left.id() == self.id(),
            right.id() == self.id(),
            left.value() == self.value(),
            right.value() == self.value(),
            left.fraction() == self.fraction() / 2real,
            right.fraction() == self.fraction() / 2real,
            after@.contains(left.thread_view()),
            after@.contains(right.thread_view()),
            left.thread_view().contains(seen@),
            right.thread_view().contains(seen@),
            after@.contains(seen@),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;

        let tracked mut left = self.held.into_inner(seen);
        let tracked right = left.split();
        let tracked (left, left_seen) = ViewAt::new_incl(left, seen);
        let tracked (right, right_seen) = ViewAt::new_incl(right, seen);
        (Self { held: left }, Self { held: right }, left_seen.join(right_seen))
    }

    /// Combines read permissions after seeing both readers' last accesses.
    pub proof fn combine(tracked self, tracked other: Self, tracked seen: ViewSeen)
        -> (tracked (combined, after): (Self, ViewSeen))
        requires
            self.id() == other.id(),
            seen@.contains(self.thread_view()),
            seen@.contains(other.thread_view()),
        ensures
            combined.id() == self.id(),
            combined.value() == self.value(), combined.value() == other.value(),
            combined.fraction() == self.fraction() + other.fraction(),
            combined.thread_view() == after@,
            after@.contains(seen@),
            after@.contains(self.thread_view()), after@.contains(other.thread_view()),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;

        let tracked mut permission = self.held.into_inner(seen);
        let tracked other = other.held.into_inner(seen);
        permission.combine(other);
        let tracked (held, after) = ViewAt::new_incl(permission, seen);
        (Self { held }, after)
    }

}
} // verus!
