// verus: proven
//! Acquisition and transfer of a counted record's reference units.

use super::super::super::references::ReferenceCount;
use super::super::lemma_multiset_empty_len;
use super::super::metadata::MetadataKey;
use super::{RefUnit, ReferenceUnits, carries_raw, ref_model, view_covers};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::multiset::Multiset;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_multiset_axioms, group_view_history, group_thread_view_axioms};

impl ReferenceUnits {
    pub closed spec fn occupation(self) -> OccupationId { self.publication.value().binding.occupation }

    pub(in crate::pool::banked_lifo) proof fn project_occupation(self)
        ensures self.occupation() == self.publication.value().binding.occupation,
    {}

    pub(in crate::pool::banked_lifo) open spec fn ordinary(self) -> bool {
        carries_raw(self.token.multiset(), None)
    }

    pub(in crate::pool::banked_lifo) open spec fn epoch_registered(self, allocator: InstanceId) -> bool {
        let epoch = self.publication.value().epoch;
        &&& self.epoch_directory.is_some() == epoch.birth.is_some()
        &&& self.epoch_directory.is_some() ==> {
            let ready = self.epoch_directory.unwrap();
            &&& ready.instance_id() == allocator && epoch.key.registry == allocator
            &&& epoch.index() < ready.value().0
            &&& ready.value().2.get(epoch.index() as nat) == Some(epoch.key)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn raw_actor(self) -> Option<nat> {
        self.token.multiset().choose().raw
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired(self, cell: &ReferenceCount, view: ThreadView, count: u64) -> bool {
        &&& self.acquired_for(cell.key(), view, count)
        &&& cell.key().refs == (cell.loc(), cell.id())
        &&& self.publication.value().backed_by(cell.backing_id())
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired_for(self, key: MetadataKey, view: ThreadView, count: u64) -> bool {
        &&& self.token.instance_id() == key.refs.1
        &&& self.publication.instance_id() == key.refs.1
        &&& self.publication.key() == self.birth
        &&& self.publication.value().view == self.publication_view
        &&& self.publication.value().binding.key == key
        &&& self.publication.value().binding.registered_by(self.registry)
        &&& self.epoch_registered(self.publication.value().epoch.key.registry)
        &&& {
            let published = self.publication.value();
            published.fields.epoch.point.hist().value(published.fields.epoch.last) == published.epoch.index() as u64
        }
        &&& view_covers(self.token.multiset(), self.birth, view)
        &&& self.token.multiset().len() == count
        &&& count > 0
        &&& self.point.loc() == key.refs.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.birth
        &&& self.point.hist().contains_timestamp(self.birth)
        &&& self.point.hist().thread_view(self.birth) == self.publication_view
        &&& view.contains(self.publication_view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, cell: &ReferenceCount, before: ThreadView, after: ThreadView, count: u64,
    )
        requires self.acquired(cell, before, count), after.contains(before),
        ensures self.acquired(cell, after, count),
    {
        self.forward_for(cell.key(), before, after, count);
    }

    pub(in crate::pool::banked_lifo) proof fn forward_for(
        &self, key: MetadataKey, before: ThreadView, after: ThreadView, count: u64,
    )
        requires self.acquired_for(key, before, count), after.contains(before),
        ensures self.acquired_for(key, after, count),
    {
        self.point.get_timestamp_monotonic(after, before);
        assert forall|unit: RefUnit| #[trigger] self.token.multiset().count(unit) > 0 implies
            unit.birth == self.birth && after.contains(unit.view) by {}
    }
}

proof fn move_units(
    tracked source: &mut ref_model::refs_multiset,
    tracked target: &mut ref_model::refs_multiset,
    count: nat,
)
    requires
        old(source).instance_id() == old(target).instance_id(),
        old(source).multiset().len() >= count,
    ensures
        final(source).instance_id() == old(source).instance_id(),
        final(target).instance_id() == old(target).instance_id(),
        final(source).multiset().len() + count == old(source).multiset().len(),
        final(target).multiset().len() == old(target).multiset().len() + count,
        final(source).multiset().add(final(target).multiset()) == old(source).multiset().add(old(target).multiset()),
    decreases count,
{
    if count > 0 {
        let unit = source.multiset().choose();
        let tracked one = source.remove(unit);
        target.insert(one);
        move_units(source, target, (count - 1) as nat);
        assert(final(source).multiset().add(final(target).multiset()) =~= old(source).multiset().add(old(target).multiset()));
    }
}

proof fn keep_coverage(
    left: Multiset<RefUnit>, right: Multiset<RefUnit>, have: Multiset<RefUnit>, birth: nat, view: ThreadView,
)
    requires
        have.subset_of(left.add(right)),
        view_covers(left, birth, view), view_covers(right, birth, view),
    ensures view_covers(have, birth, view),
{
    assert forall|unit: RefUnit| #[trigger] have.count(unit) > 0 implies
        unit.birth == birth && view.contains(unit.view) by {
        assert(left.add(right).count(unit) > 0);
        assert(left.count(unit) > 0 || right.count(unit) > 0);
    }
}

impl ReferenceUnits {
    pub(in crate::pool::banked_lifo) proof fn split(
        tracked &mut self, cell: &ReferenceCount, view: ThreadView, total: u64, moved: u64,
    ) -> (tracked part: Self)
        requires old(self).acquired(cell, view, total), 0 < moved < total,
        ensures final(self).acquired(cell, view, (total - moved) as u64),
            part.acquired(cell, view, moved),
            final(self).birth == old(self).birth, part.birth == old(self).birth,
            final(self).publication == old(self).publication, part.publication == old(self).publication,
            old(self).ordinary() ==> final(self).ordinary() && part.ordinary(),
    {
        self.split_for(cell.key(), view, total, moved)
    }

    pub(in crate::pool::banked_lifo) proof fn split_for(
        tracked &mut self, key: MetadataKey, view: ThreadView, total: u64, moved: u64,
    ) -> (tracked part: Self)
        requires old(self).acquired_for(key, view, total), 0 < moved < total,
        ensures final(self).acquired_for(key, view, (total - moved) as u64),
            part.acquired_for(key, view, moved),
            final(self).birth == old(self).birth, part.birth == old(self).birth,
            final(self).publication == old(self).publication, part.publication == old(self).publication,
            old(self).ordinary() ==> final(self).ordinary() && part.ordinary(),
    {
        let birth = self.birth;
        let old_units = self.token.multiset();
        let tracked mut token = ref_model::refs_multiset::empty(key.refs.1);
        move_units(&mut self.token, &mut token, moved as nat);
        assert(self.token.multiset().add(token.multiset()) =~= old_units);
        if carries_raw(old_units, None) {
            assert forall|unit: RefUnit| #[trigger] self.token.multiset().count(unit) > 0 implies
                unit.raw.is_none() by {
                assert(old_units.count(unit) > 0);
            }
            assert forall|unit: RefUnit| #[trigger] token.multiset().count(unit) > 0 implies
                unit.raw.is_none() by {
                assert(old_units.count(unit) > 0);
            }
        }
        keep_coverage(old_units, Multiset::empty(), token.multiset(), birth, view);
        keep_coverage(old_units, Multiset::empty(), self.token.multiset(), birth, view);
        let tracked epoch_directory = if self.epoch_directory.is_some() {
            Some(self.epoch_directory.tracked_borrow().clone())
        } else { None };
        Self { token, publication: self.publication.clone(), registry: self.registry.clone(), epoch_directory, birth, publication_view: self.publication_view, point: self.point }
    }

    pub(in crate::pool::banked_lifo) proof fn join(
        tracked &mut self, tracked other: Self, cell: &ReferenceCount, view: ThreadView, left: u64, right: u64,
    )
        requires old(self).acquired(cell, view, left), other.acquired(cell, view, right),
            old(self).birth == other.birth, left + right <= u64::MAX,
        ensures final(self).acquired(cell, view, (left + right) as u64),
            final(self).birth == old(self).birth, final(self).publication == old(self).publication,
            final(self).token.multiset() == old(self).token.multiset().add(other.token.multiset()),
            old(self).ordinary() && other.ordinary() ==> final(self).ordinary(),
    {
        self.join_for(other, cell.key(), view, left, right);
    }

    pub(in crate::pool::banked_lifo) proof fn join_for(
        tracked &mut self, tracked other: Self, key: MetadataKey, view: ThreadView, left: u64, right: u64,
    )
        requires old(self).acquired_for(key, view, left), other.acquired_for(key, view, right),
            old(self).birth == other.birth, left + right <= u64::MAX,
        ensures final(self).acquired_for(key, view, (left + right) as u64),
            final(self).birth == old(self).birth, final(self).publication == old(self).publication,
            final(self).token.multiset() == old(self).token.multiset().add(other.token.multiset()),
            old(self).ordinary() && other.ordinary() ==> final(self).ordinary(),
    {
        let birth = self.birth;
        let earlier = self.token.multiset();
        let incoming = other.token.multiset();
        let tracked mut source = other.token;
        move_units(&mut source, &mut self.token, right as nat);
        assert(source.multiset().len() == 0);
        lemma_multiset_empty_len(source.multiset());
        assert(source.multiset() == Multiset::empty());
        assert(self.token.multiset() =~= incoming.add(earlier));
        assert(incoming.add(earlier) =~= earlier.add(incoming));
        keep_coverage(earlier, incoming, self.token.multiset(), birth, view);
    }
}

} // verus!
