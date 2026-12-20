// verus: proven
use super::FracGhost;
#[cfg(verus_keep_ghost)]
use super::Loc;
use super::notification::unpark;
#[cfg(verus_keep_ghost)]
use super::specifications::same_thread_spec;
use super::{Registration, Waiters, same_live_registration, same_thread};
#[cfg(verus_keep_ghost)]
use crate::sync::lifecycle::mutex_value;
#[cfg(verus_keep_ghost)]
use progress::WakeProgress;
pub use progress::WakeReceipt;
use std::sync::{Arc, MutexGuard};
use std::thread::Thread;
use vstd::prelude::*;

mod progress {
    #[cfg(verus_keep_ghost)]
    use super::super::notification::UnparkObservation;
    use super::{DrainReceipt, Registration};
    use std::sync::Arc;
    use vstd::prelude::*;

    verus! {

    #[allow(dead_code, reason = "only the proof reads the completed notifications")]
    pub(super) tracked struct WakeProgress {
        ghost notified: Seq<Arc<Registration>>,
    }

    impl WakeProgress {
        pub(super) closed spec fn entries(&self) -> Seq<Arc<Registration>> {
            self.notified
        }

        pub(super) proof fn new() -> (tracked result: Self)
            ensures result.entries().len() == 0,
        {
            Self { notified: Seq::empty() }
        }

        pub(super) proof fn record(tracked &mut self, tracked observed: UnparkObservation)
            ensures final(self).entries() == old(self).entries().push(observed.entry()),
        {
            self.notified = self.notified.push(observed.entry());
        }

        pub(super) proof fn finish(tracked self, drain: DrainReceipt) -> (receipt: WakeReceipt)
            requires self.entries() == drain.entries(),
            ensures receipt.drain() == drain, receipt.notified() == drain.before(),
        {
            drain.identify_entries(self.notified);
            WakeReceipt { drain, notified: self.notified }
        }
    }

    #[allow(dead_code, reason = "the wake receipt exists only in the proof")]
    pub ghost struct WakeReceipt {
        drain: DrainReceipt,
        notified: Seq<Arc<Registration>>,
    }

    impl WakeReceipt {
        pub closed spec fn drain(&self) -> DrainReceipt {
            self.drain
        }

        pub closed spec fn notified(&self) -> Seq<usize> {
            self.notified.map_values(|entry: Arc<Registration>| entry.id())
        }
    }

    } // verus!
}

verus! {

pub(super) closed spec fn same_registration(left: Arc<Registration>, right: Arc<Registration>) -> bool {
    left.generation() == right.generation() && left.id() == right.id()
        && same_thread_spec(left.thread, right.thread)
}

#[allow(dead_code, reason = "the drain receipt exists only in the proof")]
pub ghost struct DrainReceipt {
    owner: Waiters,
    before: Seq<Arc<Registration>>,
}

impl DrainReceipt {
    pub closed spec fn owner(&self) -> Waiters {
        self.owner
    }

    pub closed spec fn unique_threads(&self) -> bool {
        Registrations::unique(self.before)
    }

    pub(super) closed spec fn entries(&self) -> Seq<Arc<Registration>> {
        self.before
    }

    pub closed spec fn before(&self) -> Seq<usize> {
        self.before.map_values(|entry: Arc<Registration>| entry.id())
    }

    pub(super) proof fn identify_entries(&self, entries: Seq<Arc<Registration>>)
        requires entries == self.entries(),
        ensures self.before() == entries.map_values(|entry: Arc<Registration>| entry.id()),
    {}
}

#[allow(dead_code, reason = "only the proof consumes each wake obligation")]
pub(super) tracked struct WakeOne {
    ghost entry: Arc<Registration>,
}

impl WakeOne {
    pub(super) closed spec fn entry(&self) -> Arc<Registration> {
        self.entry
    }
}

#[allow(dead_code, reason = "only the proof reads the remaining wake obligations")]
pub(super) tracked struct WakeRemaining {
    ghost entries: Seq<Arc<Registration>>,
}

impl WakeRemaining {
    pub(super) closed spec fn entries(&self) -> Seq<Arc<Registration>> {
        self.entries
    }

    proof fn take_first(tracked &mut self) -> (tracked one: WakeOne)
        requires old(self).entries().len() > 0,
        ensures
            one.entry() == old(self).entries().first(),
            final(self).entries() == old(self).entries().drop_first(),
    {
        let tracked o = WakeOne { entry: self.entries.first() };
        self.entries = self.entries.drop_first();
        o
    }
}

#[allow(dead_code, reason = "membership observations exist only in the proof")]
pub(super) tracked struct MembershipObservation {
    ghost owner: Waiters,
    ghost checked: Arc<Registration>,
    ghost listed: bool,
}

impl MembershipObservation {
    pub(super) closed spec fn owner(&self) -> Waiters {
        self.owner
    }

    pub(super) closed spec fn checked(&self) -> Arc<Registration> {
        self.checked
    }

    pub(super) closed spec fn listed(&self) -> bool {
        self.listed
    }
}

#[allow(dead_code, reason = "insertion observations exist only in the proof")]
pub(super) ghost struct JoinReceipt {
    owner: Option<Waiters>,
    entry: Arc<Registration>,
    inserted: bool,
}

impl JoinReceipt {
    pub(super) closed spec fn owner(&self) -> Option<Waiters> {
        self.owner
    }

    pub(super) closed spec fn entry(&self) -> Arc<Registration> {
        self.entry
    }

    pub(super) closed spec fn inserted(&self) -> bool {
        self.inserted
    }
}

#[allow(dead_code, reason = "cleanup observations exist only in the proof")]
pub(super) ghost struct ReleaseReceipt {
    owner: Waiters,
    target: Arc<Registration>,
    before: Seq<Arc<Registration>>,
    after: Seq<Arc<Registration>>,
    removed: Option<int>,
}

impl ReleaseReceipt {
    pub(super) closed spec fn owner(&self) -> Waiters {
        self.owner
    }

    pub(super) closed spec fn generation(&self) -> Loc {
        self.target.generation()
    }

    pub(super) closed spec fn before(&self) -> Seq<Arc<Registration>> {
        self.before
    }

    pub(super) closed spec fn after(&self) -> Seq<Arc<Registration>> {
        self.after
    }

    pub(super) closed spec fn precise(&self) -> bool {
        match self.removed {
            Some(index) => 0 <= index < self.before.len()
                && same_registration(self.before[index], self.target)
                && self.after == self.before.remove(index),
            None => self.after == self.before
                && (forall|index: int| 0 <= index < self.before.len()
                    ==> !same_registration(#[trigger] self.before[index], self.target)),
        }
    }
}

#[allow(dead_code, reason = "only the proof can use removal authority")]
pub(super) tracked struct RemovalAuthority {
    tracked marker: FracGhost<()>,
}

impl RemovalAuthority {
    pub(super) closed spec fn generation(&self) -> Loc {
        self.marker.id()
    }

    #[verifier::type_invariant]
    spec fn whole(&self) -> bool {
        self.marker.frac() == 1real
    }

    pub(super) proof fn distinct(tracked &mut self, tracked other: &Self)
        ensures
            *final(self) == *old(self),
            final(self).generation() != other.generation(),
    {
        use_type_invariant(&*self);
        use_type_invariant(other);
        if self.marker.id() == other.marker.id() {
            self.marker.bounded_with(&other.marker);
            assert(false);
        }
    }

}

pub(super) struct Registrations {
    pub(super) entries: Vec<Arc<Registration>>,
}

impl Registrations {
    pub(super) closed spec fn entries(&self) -> Seq<Arc<Registration>> {
        self.entries@
    }

    #[verifier::type_invariant]
    pub(super) closed spec fn unique_threads(&self) -> bool {
        Self::unique(self.entries())
    }

    pub(super) open spec fn unique(entries: Seq<Arc<Registration>>) -> bool {
        forall|first: int, second: int| 0 <= first < second < entries.len()
            ==> !same_thread_spec(#[trigger] entries[first].thread, #[trigger] entries[second].thread)
    }

    pub(super) const fn new() -> (list: Self)
        ensures list.entries().len() == 0, list.unique_threads(),
    {
        Self { entries: Vec::new() }
    }

    fn register(&mut self, thread: &Thread) -> (out: (Arc<Registration>, bool, Ghost<JoinReceipt>, Tracked<Option<RemovalAuthority>>))
        requires old(self).unique_threads(),
        ensures
            final(self).unique_threads(),
            out.2@.entry() == out.0,
            out.2@.inserted() == out.1,
            out.3@.is_some() == out.1,
            out.3@.is_some() ==> out.3@.unwrap().generation() == out.0.generation(),
            out.1 == (final(self).entries().len() == old(self).entries().len() + 1),
            same_thread_spec(out.0.thread, *thread),
            final(self).entries().contains(out.0),
            final(self).entries() == old(self).entries()
                || final(self).entries() == old(self).entries().push(out.0),
            final(self).entries().len() > old(self).entries().len()
                ==> forall|index: int| 0 <= index < old(self).entries().len()
                    ==> !same_thread_spec(
                        #[trigger] old(self).entries()[index].thread, *thread),
    {
        let mut index = 0;
        while index < self.entries.len()
            invariant
                index <= self.entries().len(),
                self.entries() == old(self).entries(),
                self.unique_threads(),
                forall|i: int| 0 <= i < index ==> !same_thread_spec(
                    #[trigger] self.entries()[i].thread, *thread),
            decreases self.entries().len() - index,
        {
            let existing = &self.entries[index];
            if same_thread(&existing.thread, thread) {
                return (
                    Arc::clone(existing),
                    false,
                    Ghost(JoinReceipt { owner: None, entry: *existing, inserted: false }),
                    Tracked(None),
                );
            }
            index += 1;
        }
        let tracked marker = FracGhost::new(());
        let entry = Registration::allocate(thread, Ghost(marker.id()));
        proof {
            assert forall|i: int, j: int| 0 <= i < j < self.entries().push(entry).len()
                implies !same_thread_spec(
                    #[trigger] self.entries().push(entry)[i].thread,
                    #[trigger] self.entries().push(entry)[j].thread,
                ) by {
                    if j == self.entries().len() {
                        assert(self.entries().push(entry)[j] == entry);
                    } else {
                        assert(self.entries().push(entry)[j] == self.entries()[j]);
                    }
                    assert(self.entries().push(entry)[i] == self.entries()[i]);
                }
        }
        self.append_storage(Arc::clone(&entry));
        assert(self.entries().last() == entry);
        assert(self.entries().contains(entry));
        let ghost observed = JoinReceipt { owner: None, entry, inserted: true };
        let tracked authority = RemovalAuthority { marker };
        (entry, true, Ghost(observed), Tracked(Some(authority)))
    }

    pub(super) fn register_locked(
        _waiters: &Waiters,
        guard: &mut MutexGuard<'_, Self>,
        thread: &Thread,
    ) -> (out: (Arc<Registration>, bool, Ghost<JoinReceipt>, Tracked<Option<RemovalAuthority>>))
        requires _waiters.threads.owns_guard(old(guard)),
        ensures
            _waiters.threads.owns_guard(final(guard)),
            out.2@.owner() == Some(*_waiters),
            out.2@.entry() == out.0,
            out.2@.inserted() == out.1,
            out.3@.is_some() == out.1,
            out.3@.is_some() ==> out.3@.unwrap().generation() == out.0.generation(),
            mutex_value(final(guard)).entries()
                == if out.1 {
                    mutex_value(old(guard)).entries().push(out.0)
                } else {
                    mutex_value(old(guard)).entries()
                },
            mutex_value(final(guard)).entries().contains(out.0),
    {
        let list = &mut **guard;
        proof { use_type_invariant(&*list); }
        let (entry, inserted, _, authority) = list.register(thread);
        let ghost joined = JoinReceipt { owner: Some(*_waiters), entry, inserted };
        (entry, inserted, Ghost(joined), authority)
    }

    pub(super) fn take_locked(
        _waiters: &Waiters,
        guard: &mut MutexGuard<'_, Self>,
    ) -> (out: (Vec<Arc<Registration>>, Ghost<DrainReceipt>, Tracked<WakeRemaining>))
        requires _waiters.threads.owns_guard(old(guard)),
        ensures
            _waiters.threads.owns_guard(final(guard)),
            out.0@ == mutex_value(old(guard)).entries(),
            out.1@.owner() == *_waiters,
            out.1@.entries() == out.0@,
            out.1@.unique_threads(),
            out.2@.entries() == out.0@,
            mutex_value(final(guard)).entries().len() == 0,
    {
        let list = &mut **guard;
        proof { use_type_invariant(&*list); }
        let drained = list.drain_storage();
        let ghost before = drained@;
        let tracked pending = WakeRemaining { entries: before };
        (drained, Ghost(DrainReceipt { owner: *_waiters, before }), Tracked(pending))
    }

    pub(super) fn wake(
        entries: Vec<Arc<Registration>>,
        Ghost(drain): Ghost<DrainReceipt>,
        Tracked(initial): Tracked<WakeRemaining>,
    ) -> (receipt: Ghost<WakeReceipt>)
        requires entries@ == drain.entries(), drain.unique_threads(), initial.entries() == entries@,
        ensures receipt@.drain() == drain, receipt@.notified() == drain.before(), receipt@.drain().unique_threads(),
    {
        let tracked mut pending = initial;
        let mut index = 0;
        let tracked mut progress = WakeProgress::new();
        while index < entries.len()
            invariant
                index <= entries@.len(),
                progress.entries() == entries@.take(index as int),
                pending.entries() == entries@.skip(index as int),
            decreases entries@.len() - index,
        {
            let tracked one = pending.take_first();
            let _observed = unpark(&entries[index], Tracked(one));
            proof {
                progress.record(_observed.get());
                assert(progress.entries() =~= entries@.take(index + 1));
                assert(pending.entries() =~= entries@.skip(index + 1));
            }
            index += 1;
        }
        assert(progress.entries() =~= entries@);
        let ghost receipt = progress.finish(drain);
        Ghost(receipt)
    }

    fn find(&self, registration: &Arc<Registration>) -> (index: Option<usize>)
        ensures
            match index {
                Some(index) => index < self.entries().len() && same_registration(
                    self.entries()[index as int], *registration),
                None => forall|index: int| 0 <= index < self.entries().len()
                    ==> !same_registration(
                        #[trigger] self.entries()[index], *registration),
            },
    {
        let mut index = 0;
        while index < self.entries.len()
            invariant
                index <= self.entries().len(),
                forall|i: int| 0 <= i < index ==> !same_registration(
                    #[trigger] self.entries()[i], *registration),
            decreases self.entries().len() - index,
        {
            if same_live_registration(&self.entries[index], registration) {
                return Some(index);
            }
            index += 1;
        }
        None
    }

    pub(super) fn contains_locked(
        _waiters: &Waiters,
        guard: &MutexGuard<'_, Self>,
        registration: &Arc<Registration>,
    ) -> (out: (bool, Tracked<MembershipObservation>))
        requires _waiters.threads.owns_guard(guard),
        ensures
            out.1@.owner() == *_waiters,
            out.1@.checked() == *registration,
            out.1@.listed() == out.0,
            out.0 == exists|index: int| 0 <= index < mutex_value(guard).entries().len()
                && same_registration(
                    #[trigger] mutex_value(guard).entries()[index], *registration),
    {
        let listed = guard.find(registration).is_some();
        (listed, Tracked(MembershipObservation { owner: *_waiters, checked: *registration, listed }))
    }

    pub(super) fn unregister_locked(
        _waiters: &Waiters,
        guard: &mut MutexGuard<'_, Self>,
        registration: &Arc<Registration>,
        Tracked(authority): Tracked<RemovalAuthority>,
    ) -> (receipt: Ghost<ReleaseReceipt>)
        requires
            _waiters.threads.owns_guard(old(guard)),
            authority.generation() == registration.generation(),
        ensures
            receipt@.owner() == *_waiters,
            receipt@.generation() == registration.generation(),
            receipt@.precise(),
            receipt@.before() == mutex_value(old(guard)).entries(),
            receipt@.after() == mutex_value(final(guard)).entries(),
            _waiters.threads.owns_guard(final(guard)),
    {
        let list = &mut **guard;
        proof { use_type_invariant(&*list); }
        let ghost before = list.entries();
        let _removed = list.unregister(registration, Tracked(authority));
        let ghost after = list.entries();
        Ghost(ReleaseReceipt {
            owner: *_waiters,
            target: *registration,
            before,
            after,
            removed: _removed@,
        })
    }

    fn unregister(
        &mut self,
        registration: &Arc<Registration>,
        Tracked(authority): Tracked<RemovalAuthority>,
    ) -> (removed: Ghost<Option<int>>)
        requires old(self).unique_threads(), authority.generation() == registration.generation(),
        ensures
            final(self).unique_threads(),
            match removed@ {
                Some(index) => {
                    &&& 0 <= index < old(self).entries().len()
                    &&& same_registration(old(self).entries()[index], *registration)
                    &&& final(self).entries() == old(self).entries().remove(index)
                },
                None => final(self).entries() == old(self).entries(),
            },
            forall|index: int| 0 <= index < final(self).entries().len()
                ==> !same_registration(#[trigger] final(self).entries()[index], *registration),
    {
        if let Some(index) = self.find(registration) {
            let ghost before = self.entries();
            proof {
                assert forall|i: int, j: int| 0 <= i < j < before.remove(index as int).len()
                    implies !same_thread_spec(
                        #[trigger] before.remove(index as int)[i].thread,
                        #[trigger] before.remove(index as int)[j].thread,
                    ) by {
                        let first = if i < index { i } else { i + 1 };
                        let second = if j < index { j } else { j + 1 };
                        assert(before.remove(index as int)[i] == before[first]);
                        assert(before.remove(index as int)[j] == before[second]);
                        assert(first < second);
                    }
            }
            self.remove_storage(index);
            proof {
                assert forall|i: int| 0 <= i < self.entries().len() implies
                    !same_registration(#[trigger] self.entries()[i], *registration) by {
                    let original = if i < index { i } else { i + 1 };
                    assert(self.entries()[i] == before[original]);
                    assert(same_thread_spec(before[index as int].thread, registration.thread));
                    if original < index {
                        assert(!same_thread_spec(before[original].thread, before[index as int].thread));
                    } else {
                        assert(!same_thread_spec(before[index as int].thread, before[original].thread));
                    }
                }
            }
            Ghost(Some(index as int))
        } else {
            Ghost(None)
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "../../../tests/unit/sync/waiters/registrations.rs"]
mod tests;
