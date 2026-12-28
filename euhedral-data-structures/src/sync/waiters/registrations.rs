// verus: proven
use super::FracGhost;
#[cfg(verus_keep_ghost)]
use super::Loc;
use super::notification::unpark;
#[cfg(verus_keep_ghost)]
use super::specifications::same_thread_spec;
use super::{Registration, Waiters, same_live_registration, same_thread};
use crate::collections::vec_support::vec_remove;
use acquisition::WakeRemaining;
pub(super) use acquisition::{LockedList, WakeOne};
use core::mem::replace;
#[cfg(verus_keep_ghost)]
use progress::WakeProgress;
pub use progress::WakeReceipt;
use std::sync::Arc;
use std::thread::Thread;
use vstd::prelude::*;

pub use completion::DrainReceipt;
pub(super) use completion::{JoinReceipt, MembershipObservation, ReleaseReceipt};

mod completion {
    #[cfg(verus_keep_ghost)]
    use super::super::specifications::thread_id;
    use super::{Arc, Registration, Registrations, Waiters};
    #[cfg(verus_keep_ghost)]
    use super::{Loc, Thread, same_registration, same_thread_spec};
    #[cfg(verus_keep_ghost)]
    use crate::sync::lifecycle::mutex_value;
    use std::sync::MutexGuard;
    use vstd::prelude::*;

    verus! {

    #[allow(dead_code, reason = "the guard keeps the final list locked while the proof publishes it")]
    pub(super) struct ListEnd<'a> {
        guard: MutexGuard<'a, Registrations>,
        owner: Ghost<Waiters>,
        before: Ghost<Seq<Arc<Registration>>>,
    }

    impl<'a> ListEnd<'a> {
        pub(super) closed spec fn owner(&self) -> Waiters {
            self.owner@
        }

        pub(super) closed spec fn before(&self) -> Seq<Arc<Registration>> {
            self.before@
        }

        pub(super) closed spec fn after(&self) -> Seq<Arc<Registration>> {
            mutex_value(&self.guard).entries()
        }

        pub(super) fn freeze(
            guard: MutexGuard<'a, Registrations>, Ghost(owner): Ghost<Waiters>,
            Ghost(before): Ghost<Seq<Arc<Registration>>>,
        ) -> (end: Self)
            requires owner.threads.owns_guard(&guard),
            ensures end.owner() == owner, end.before() == before, end.after() == mutex_value(&guard).entries(),
        {
            Self { guard, owner: Ghost(owner), before: Ghost(before) }
        }

        pub(super) fn contains(&self, registration: &Arc<Registration>)
            -> (out: (bool, Tracked<MembershipObservation>))
            ensures
                out.1@.owner() == self.owner(),
                out.1@.checked() == *registration,
                out.1@.listed() == out.0, out.1@.snapshot() == self.after(), out.1@.precise(),
                out.0 == exists|index: int| 0 <= index < self.after().len()
                    && same_registration(#[trigger] self.after()[index], *registration),
        {
            let list = &*self.guard;
            assert(list.entries() == self.after());
            let index = list.find(registration);
            let listed = index.is_some();
            proof {
                if let Some(index) = index {
                    assert(same_registration(self.after()[index as int], *registration));
                }
            }
            (listed, Tracked(MembershipObservation {
                owner: self.owner(), checked: *registration, listed, snapshot: self.after(),
            }))
        }
    }

    #[allow(dead_code, reason = "membership observations exist only in the proof")]
    pub(in crate::sync::waiters) tracked struct MembershipObservation {
        ghost owner: Waiters,
        ghost checked: Arc<Registration>,
        ghost listed: bool,
        ghost snapshot: Seq<Arc<Registration>>,
    }

    impl MembershipObservation {
        pub(in crate::sync::waiters) closed spec fn snapshot(&self) -> Seq<Arc<Registration>> {
            self.snapshot
        }

        pub(in crate::sync::waiters) open spec fn precise(&self) -> bool {
            self.listed() == (exists|i: int| 0 <= i < self.snapshot().len()
                && same_registration(#[trigger] self.snapshot()[i], self.checked()))
        }

        pub(in crate::sync::waiters) closed spec fn owner(&self) -> Waiters {
            self.owner
        }

        pub(in crate::sync::waiters) closed spec fn checked(&self) -> Arc<Registration> {
            self.checked
        }

        pub(in crate::sync::waiters) closed spec fn listed(&self) -> bool {
            self.listed
        }
    }

    #[allow(dead_code, reason = "the drain receipt exists only in the proof")]
    pub ghost struct DrainReceipt {
        owner: Waiters,
        before: Seq<Arc<Registration>>,
        after: Seq<Arc<Registration>>,
    }

    impl DrainReceipt {
        pub(super) proof fn from_end(tracked end: &ListEnd<'_>) -> (receipt: Self)
            ensures
                receipt.owner() == end.owner(),
                receipt.entries() == end.before(),
                receipt.unique_threads() == Registrations::unique(end.before()),
                receipt.cleared() == (end.after().len() == 0),
        {
            Self { owner: end.owner(), before: end.before(), after: end.after() }
        }

        pub closed spec fn owner(&self) -> Waiters {
            self.owner
        }

        pub closed spec fn cleared(&self) -> bool {
            self.after.len() == 0
        }

        pub closed spec fn unique_threads(&self) -> bool {
            Registrations::unique(self.before)
        }

        pub(in crate::sync::waiters) closed spec fn entries(&self) -> Seq<Arc<Registration>> {
            self.before
        }

        /// The thread and registration generation for each entry in the locked snapshot.
        pub closed spec fn targets(&self) -> Seq<(int, Loc)> {
            self.before.map_values(|entry: Arc<Registration>| (thread_id(entry.thread), entry.generation()))
        }

        pub closed spec fn before(&self) -> Seq<usize> {
            self.before.map_values(|entry: Arc<Registration>| entry.id())
        }

        pub(in crate::sync::waiters::registrations) proof fn identify_entries(&self, entries: Seq<Arc<Registration>>)
            requires entries == self.entries(),
            ensures
                self.before() == entries.map_values(|entry: Arc<Registration>| entry.id()),
                self.targets() == entries.map_values(|entry: Arc<Registration>| (thread_id(entry.thread), entry.generation())),
        {}
    }

    #[allow(dead_code, reason = "insertion observations exist only in the proof")]
    pub(in crate::sync::waiters) tracked struct JoinReceipt {
        ghost owner: Waiters,
        ghost entry: Arc<Registration>,
        ghost inserted: bool,
        ghost before: Seq<Arc<Registration>>,
        ghost after: Seq<Arc<Registration>>,
    }

    impl JoinReceipt {
        pub(super) proof fn from_end(
            tracked end: &ListEnd<'_>, entry: Arc<Registration>, inserted: bool,
        ) -> (tracked receipt: Self)
            ensures
                receipt.owner() == end.owner(),
                receipt.before() == end.before(), receipt.after() == end.after(),
                receipt.entry() == entry,
                receipt.inserted() == inserted,
                receipt.precise() == (end.after() == (if inserted { end.before().push(entry) } else { end.before() })
                    && end.after().contains(entry)),
        {
            Self { owner: end.owner(), entry, inserted, before: end.before(), after: end.after() }
        }

        pub(in crate::sync::waiters) closed spec fn before(&self) -> Seq<Arc<Registration>> {
            self.before
        }

        pub(in crate::sync::waiters) closed spec fn after(&self) -> Seq<Arc<Registration>> {
            self.after
        }

        pub(in crate::sync::waiters) open spec fn for_thread(&self, thread: Thread) -> bool {
            &&& same_thread_spec(self.entry().thread, thread)
            &&& self.inserted() == !(exists|i: int| 0 <= i < self.before().len()
                && same_thread_spec(#[trigger] self.before()[i].thread, thread))
            &&& forall|i: int| 0 <= i < self.before().len()
                && same_thread_spec(#[trigger] self.before()[i].thread, thread)
                ==> self.entry() == self.before()[i]
        }

        pub(in crate::sync::waiters::registrations) proof fn identify(&self, thread: Thread)
            requires
                self.precise(), Registrations::unique(self.after()), same_thread_spec(self.entry().thread, thread),
            ensures self.for_thread(thread),
        {
            assert(self.after.contains(self.entry));
            let position = choose|i: int| 0 <= i < self.after.len() && self.after[i] == self.entry;
            let candidate = if self.inserted { self.before.len() as int } else { position };
            assert(self.after[candidate] == self.entry);
            assert forall|i: int| 0 <= i < self.before.len()
                && same_thread_spec(#[trigger] self.before[i].thread, thread)
                implies !self.inserted && self.before[i] == self.entry by {
                assert(self.after[i] == self.before[i]);
                if i < candidate {
                    assert(!same_thread_spec(self.after[i].thread, self.after[candidate].thread));
                } else if candidate < i {
                    assert(!same_thread_spec(self.after[candidate].thread, self.after[i].thread));
                }
            }
            if !self.inserted {
                assert(same_thread_spec(self.before[position].thread, thread));
            }
        }

        pub(in crate::sync::waiters) open spec fn precise(&self) -> bool {
            self.after() == (if self.inserted() { self.before().push(self.entry()) } else { self.before() })
                && self.after().contains(self.entry())
        }

        pub(in crate::sync::waiters) closed spec fn owner(&self) -> Waiters {
            self.owner
        }

        pub(in crate::sync::waiters) closed spec fn entry(&self) -> Arc<Registration> {
            self.entry
        }

        pub(in crate::sync::waiters) closed spec fn inserted(&self) -> bool {
            self.inserted
        }
    }

    #[allow(dead_code, reason = "cleanup observations exist only in the proof")]
    pub(in crate::sync::waiters) ghost struct ReleaseReceipt {
        owner: Waiters,
        target: Arc<Registration>,
        before: Seq<Arc<Registration>>,
        after: Seq<Arc<Registration>>,
        removed: Option<int>,
    }

    impl ReleaseReceipt {
        pub(super) proof fn from_end(
            tracked end: &ListEnd<'_>, target: Arc<Registration>, removed: Option<int>,
        ) -> (receipt: Self)
            ensures
                receipt.owner() == end.owner(),
                receipt.generation() == target.generation(),
                receipt.target() == target,
                receipt.before() == end.before(),
                receipt.after() == end.after(),
                receipt.absent() == (forall|i: int| 0 <= i < end.after().len()
                    ==> !same_registration(#[trigger] end.after()[i], target)),
                receipt.precise() == (match removed {
                    Some(index) => 0 <= index < end.before().len()
                        && same_registration(end.before()[index], target)
                        && end.after() == end.before().remove(index),
                    None => end.after() == end.before()
                        && (forall|index: int| 0 <= index < end.before().len()
                            ==> !same_registration(#[trigger] end.before()[index], target)),
                }),
        {
            Self { owner: end.owner(), target, before: end.before(), after: end.after(), removed }
        }

        pub(in crate::sync::waiters) closed spec fn owner(&self) -> Waiters {
            self.owner
        }

        pub(in crate::sync::waiters) closed spec fn target(&self) -> Arc<Registration> {
            self.target
        }

        pub(in crate::sync::waiters) open spec fn absent(&self) -> bool {
            forall|i: int| 0 <= i < self.after().len()
                ==> !same_registration(#[trigger] self.after()[i], self.target())
        }

        pub(in crate::sync::waiters) closed spec fn generation(&self) -> Loc {
            self.target.generation()
        }

        pub(in crate::sync::waiters) closed spec fn before(&self) -> Seq<Arc<Registration>> {
            self.before
        }

        pub(in crate::sync::waiters) closed spec fn after(&self) -> Seq<Arc<Registration>> {
            self.after
        }

        pub(in crate::sync::waiters) closed spec fn removed(&self) -> Option<int> {
            self.removed
        }

        pub(in crate::sync::waiters) open spec fn precise(&self) -> bool {
            match self.removed() {
                Some(index) => 0 <= index < self.before().len()
                    && same_registration(self.before()[index], self.target())
                    && self.after() == self.before().remove(index),
                None => self.after() == self.before()
                    && (forall|index: int| 0 <= index < self.before().len()
                        ==> !same_registration(#[trigger] self.before()[index], self.target())),
            }
        }
    }


    } // verus!
}

mod acquisition {
    use super::completion::ListEnd;
    #[cfg(verus_keep_ghost)]
    use super::same_registration;
    use super::{
        Arc, DrainReceipt, JoinReceipt, MembershipObservation, Registration, Registrations,
        ReleaseReceipt, RemovalAuthority, Thread, Waiters, WakeReceipt,
    };
    #[cfg(verus_keep_ghost)]
    use crate::sync::lifecycle::mutex_value;
    use std::sync::MutexGuard;
    use vstd::prelude::*;

    verus! {

        #[allow(dead_code, reason = "only the proof reads the acquired list snapshot")]
        pub(in crate::sync::waiters) struct LockedList<'a> {
            guard: MutexGuard<'a, Registrations>,
            owner: Ghost<&'a Waiters>,
            before: Ghost<Seq<Arc<Registration>>>,
        }

        impl<'a> LockedList<'a> {
            pub(in crate::sync::waiters) closed spec fn before(&self) -> Seq<Arc<Registration>> {
                self.before@
            }

            pub(in crate::sync::waiters) closed spec fn owner(&self) -> &'a Waiters {
                self.owner@
            }

            #[verifier::type_invariant]
            closed spec fn acquired(&self) -> bool {
                self.owner().threads.owns_guard(&self.guard)
                    && self.before() == mutex_value(&self.guard).entries()
            }

            pub(in crate::sync::waiters) fn acquire(owner: &'a Waiters) -> (list: Self)
                ensures list.owner() == owner,
            {
                let (guard, _) = owner.threads.lock_observed();
                let ghost before = mutex_value(&guard).entries();
                Self { guard, owner: Ghost(owner), before: Ghost(before) }
            }

            pub(in crate::sync::waiters) fn register(self, thread: &Thread)
                -> (out: (Arc<Registration>, bool, Tracked<JoinReceipt>, Tracked<Option<RemovalAuthority>>))
                ensures
                    out.2@.owner() == *self.owner(),
                    out.2@.entry() == out.0,
                    out.2@.inserted() == out.1,
                    out.2@.before() == self.before(),
                    out.2@.precise(), out.2@.for_thread(*thread),
                    Registrations::unique(out.2@.after()),
                    out.3@.is_some() == out.1,
                    out.3@.is_some() ==> out.3@.unwrap().generation() == out.0.generation(),
            {
                proof { use_type_invariant(&self); }
                let ghost owner = *self.owner();
                let ghost before = self.before();
                let mut guard = self.guard;
                let list = &mut *guard;
                proof { use_type_invariant(&*list); }
                let (entry, inserted, authority) = list.register(thread);
                let _end = ListEnd::freeze(guard, Ghost(owner), Ghost(before));
                let tracked joined = JoinReceipt::from_end(&_end, entry, inserted);
                proof { joined.identify(*thread); }
                (entry, inserted, Tracked(joined), authority)
            }

            pub(in crate::sync::waiters::registrations) fn wake_all(self) -> (receipt: Ghost<WakeReceipt>)
                ensures
                    receipt@.drain().owner() == *self.owner(),
                    receipt@.drain().entries() == self.before(),
                    receipt@.entries() == self.before(),
                    receipt@.calls() == receipt@.drain().targets(),
                    receipt@.notified() == receipt@.drain().before(),
                    receipt@.drain().unique_threads(),
                    receipt@.drain().cleared(),
            {
                let (entries, drain, pending) = self.drain();
                Registrations::wake(entries, drain, pending)
            }

            pub(in crate::sync::waiters) fn contains(self, registration: &Arc<Registration>)
                -> (out: (bool, Tracked<MembershipObservation>))
                ensures
                    out.1@.owner() == *self.owner(),
                    out.1@.checked() == *registration,
                    out.1@.listed() == out.0, out.1@.snapshot() == self.before(), out.1@.precise(),
                    out.0 == exists|index: int| 0 <= index < self.before().len()
                        && same_registration(#[trigger] self.before()[index], *registration),
            {
                proof { use_type_invariant(&self); }
                let ghost owner = *self.owner();
                let ghost before = self.before();
                let end = ListEnd::freeze(self.guard, Ghost(owner), Ghost(before));
                end.contains(registration)
            }

            pub(in crate::sync::waiters) fn unregister(
                self,
                registration: &Arc<Registration>,
                Tracked(authority): Tracked<RemovalAuthority>,
            ) -> (receipt: Ghost<ReleaseReceipt>)
                requires authority.generation() == registration.generation(),
                ensures
                    receipt@.owner() == *self.owner(),
                    receipt@.generation() == registration.generation(), receipt@.target() == *registration,
                    receipt@.absent(),
                    receipt@.precise(),
                    receipt@.before() == self.before(),
            {
                proof { use_type_invariant(&self); }
                let ghost owner = *self.owner();
                let ghost before = self.before();
                let mut guard = self.guard;
                let list = &mut *guard;
                proof { use_type_invariant(&*list); }
                let _removed = list.unregister(registration, Tracked(authority));
                let _end = ListEnd::freeze(guard, Ghost(owner), Ghost(before));
                let ghost receipt = ReleaseReceipt::from_end(&_end, *registration, _removed@);
                Ghost(receipt)
            }
        }

    } // verus!

    pub(in crate::sync::waiters) use notifications::{WakeOne, WakeRemaining};

    mod notifications {
        use super::{Arc, DrainReceipt, ListEnd, LockedList, Registration};
        use vstd::prelude::*;

        verus! {

        impl<'a> LockedList<'a> {
            pub(super) fn drain(self)
                -> (out: (Vec<Arc<Registration>>, Ghost<DrainReceipt>, Tracked<WakeRemaining>))
                ensures
                    out.0@ == self.before(),
                    out.1@.owner() == *self.owner(),
                    out.1@.entries() == self.before(),
                    out.1@.unique_threads(),
                    out.1@.cleared(),
                    out.2@.entries() == self.before(),
            {
                proof { use_type_invariant(&self); }
                let ghost owner = *self.owner();
                let ghost before = self.before();
                let mut guard = self.guard;
                let list = &mut *guard;
                proof { use_type_invariant(&*list); }
                let drained = list.drain_storage();
                let _end = ListEnd::freeze(guard, Ghost(owner), Ghost(before));
                let tracked pending = WakeRemaining { entries: before };
                let ghost receipt = DrainReceipt::from_end(&_end);
                (drained, Ghost(receipt), Tracked(pending))
            }
        }

        #[allow(dead_code, reason = "only the proof consumes each wake obligation")]
        pub(in crate::sync::waiters) tracked struct WakeOne {
            ghost entry: Arc<Registration>,
        }

        impl WakeOne {
            pub(in crate::sync::waiters) closed spec fn entry(&self) -> Arc<Registration> {
                self.entry
            }
        }

        #[allow(dead_code, reason = "only the proof reads the remaining wake obligations")]
        pub(in crate::sync::waiters) tracked struct WakeRemaining {
            ghost entries: Seq<Arc<Registration>>,
        }

        impl WakeRemaining {
            pub(in crate::sync::waiters) closed spec fn entries(&self) -> Seq<Arc<Registration>> {
                self.entries
            }

            pub(in crate::sync::waiters::registrations) proof fn take_first(tracked &mut self) -> (tracked one: WakeOne)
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

        } // verus!
    }
}

mod progress {
    #[cfg(verus_keep_ghost)]
    use super::super::notification::UnparkObservation;
    #[cfg(verus_keep_ghost)]
    use super::super::specifications::thread_id;
    #[cfg(verus_keep_ghost)]
    use super::Loc;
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
            ensures
                receipt.drain() == drain, receipt.notified() == drain.before(),
                receipt.entries() == self.entries(), receipt.calls() == drain.targets(),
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

        pub(in crate::sync::waiters) closed spec fn entries(&self) -> Seq<Arc<Registration>> {
            self.notified
        }

        /// The exact thread and registration generation passed to each unpark.
        pub closed spec fn calls(&self) -> Seq<(int, Loc)> {
            self.notified.map_values(|entry: Arc<Registration>| (thread_id(entry.thread), entry.generation()))
        }

        pub closed spec fn notified(&self) -> Seq<usize> {
            self.notified.map_values(|entry: Arc<Registration>| entry.id())
        }
    }

    } // verus!
}

verus! {

pub(super) open spec fn same_registration(left: Arc<Registration>, right: Arc<Registration>) -> bool {
    left.generation() == right.generation() && left.id() == right.id()
        && same_thread_spec(left.thread, right.thread)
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

    #[allow(
        clippy::mem_replace_with_default,
        reason = "Verus specifies core::mem::replace"
    )]
    pub(super) fn drain_storage(&mut self) -> (entries: Vec<Arc<Registration>>)
        ensures
            entries@ == old(self).entries(),
            final(self).entries().len() == 0,
            final(self).unique_threads(),
    {
        replace(&mut self.entries, Vec::new())
    }

    fn remove_storage(&mut self, index: usize) -> (removed: Arc<Registration>)
        requires
            index < old(self).entries().len(),
            Registrations::unique(old(self).entries().remove(index as int)),
        ensures
            removed == old(self).entries()[index as int],
            final(self).entries() == old(self).entries().remove(index as int),
            final(self).unique_threads(),
        opens_invariants none
        no_unwind
    {
        vec_remove(&mut self.entries, index)
    }

    fn register(&mut self, thread: &Thread) -> (out: (Arc<Registration>, bool, Tracked<Option<RemovalAuthority>>))
        requires old(self).unique_threads(),
        ensures
            final(self).unique_threads(),
            out.2@.is_some() == out.1,
            out.2@.is_some() ==> out.2@.unwrap().generation() == out.0.generation(),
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
        let tracked authority = RemovalAuthority { marker };
        (entry, true, Tracked(Some(authority)))
    }

    fn wake(
        entries: Vec<Arc<Registration>>,
        Ghost(drain): Ghost<DrainReceipt>,
        Tracked(initial): Tracked<WakeRemaining>,
    ) -> (receipt: Ghost<WakeReceipt>)
        requires entries@ == drain.entries(), drain.unique_threads(), initial.entries() == entries@,
        ensures
            receipt@.drain() == drain, receipt@.notified() == drain.before(),
            receipt@.entries() == entries@, receipt@.drain().unique_threads(),
            receipt@.calls() == drain.targets(),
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
            let _removed = self.remove_storage(index);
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

impl Waiters {
    /// Creates an empty waiter list.
    pub const fn new() -> Self {
        Self {
            threads: super::LifecycleMutex::new(Registrations::new()),
        }
    }
}

impl Default for Waiters {
    fn default() -> Self {
        Self::new()
    }
}

} // verus!

#[verus_verify]
impl Waiters {
    /// Drains the current registrations and unparks each registered thread once.
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the wake receipt to the unit return"
    )]
    #[verus_spec(_ =>
        with -> wake: Ghost<WakeReceipt>
        ensures
            wake@.drain().owner() == *self,
            wake@.notified() == wake@.drain().before(),
            wake@.calls() == wake@.drain().targets(),
            wake@.drain().unique_threads(),
            wake@.drain().cleared(),
    )]
    pub fn wake_all(&self) {
        let _wake = LockedList::acquire(self).wake_all();
        proof_with! { |= _wake }
        ()
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/sync/waiters/registrations.rs"]
mod tests;
