// verus: proven
//! Normal return binds each wait to its final registration and the effect of its cleanup.

use super::attempt::RegisteredAttempt;
#[cfg(verus_keep_ghost)]
use super::registrations::same_registration;
use super::registrations::{LockedList, ReleaseReceipt};
#[cfg(verus_keep_ghost)]
use super::specifications::thread_id;
#[cfg(verus_keep_ghost)]
use super::{Loc, Registration};
use super::{WaiterGuard, Waiters};
#[cfg(verus_keep_ghost)]
use std::sync::Arc;
use vstd::prelude::*;

verus! {

spec fn identity(entry: Arc<Registration>) -> (usize, int, Loc) {
    (entry.id(), thread_id(entry.thread), entry.generation())
}

#[allow(dead_code, reason = "the wait receipt is visible only to verified callers")]
/// A nested wait can borrow an outer wait's entry without authority to remove it.
pub ghost struct WaitExit {
    last: Option<RegisteredAttempt>,
    insertion: Option<RegisteredAttempt>,
    release: Option<ReleaseReceipt>,
    checks: nat,
}

impl WaitExit {
    pub closed spec fn checks(&self) -> nat { self.checks }

    pub closed spec fn attempts(&self) -> nat {
        match self.last { None => 0, Some(last) => last.index() }
    }

    pub closed spec fn inserted_at(&self) -> Option<nat> {
        match self.insertion { Some(entry) => Some(entry.index()), None => None }
    }

    pub closed spec fn released(&self) -> bool { self.release.is_some() }

    pub closed spec fn removed(&self) -> bool {
        self.release.is_some() && self.release.unwrap().removed().is_some()
    }

    /// The exact allocation, thread and registration generation last used by this wait.
    pub closed spec fn registration(&self) -> Option<(usize, int, Loc)> {
        match self.last {
            Some(last) => Some(identity(last.entry())),
            None => None,
        }
    }

    /// Registrations before this wait released its entry. Defined when `released()` is true.
    pub closed spec fn previous(&self) -> Seq<(usize, int, Loc)> {
        match self.release {
            Some(receipt) => receipt.before().map_values(|entry: Arc<Registration>| identity(entry)),
            None => Seq::empty(),
        }
    }

    /// Registrations left under the lock after release. Defined when `released()` is true.
    pub closed spec fn remaining(&self) -> Seq<(usize, int, Loc)> {
        match self.release {
            Some(receipt) => receipt.after().map_values(|entry: Arc<Registration>| identity(entry)),
            None => Seq::empty(),
        }
    }

    pub closed spec fn removed_at(&self) -> Option<int> {
        match self.release { Some(receipt) => receipt.removed(), None => None }
    }

    /// The snapshot belongs to this cleanup. Other threads may register again after unlock.
    pub open spec fn exact_cleanup(&self) -> bool {
        &&& self.released() == self.inserted_at().is_some()
        &&& self.removed() == self.removed_at().is_some()
        &&& self.released() ==> {
            &&& self.registration().is_some()
            &&& !self.remaining().contains(self.registration().unwrap())
            &&& match self.removed_at() {
                None => self.previous() == self.remaining(),
                Some(i) => {
                    &&& 0 <= i < self.previous().len()
                    &&& self.previous()[i] == self.registration().unwrap()
                    &&& self.remaining() == self.previous().remove(i)
                },
            }
        }
    }

    pub closed spec fn finished(&self, owner: Waiters) -> bool {
        &&& self.attempts() + 1 <= self.checks() <= 2 * self.attempts() + 1
        &&& self.attempts() == 0 <==> self.checks() == 1
        &&& self.attempts() == 0 <==> self.registration().is_none()
        &&& self.released() == self.inserted_at().is_some()
        &&& self.removed() ==> self.released()
        &&& match self.last {
            None => self.insertion.is_none(),
            Some(last) => {
                &&& last.owner() == owner
                &&& last.index() > 0
                &&& last.join().precise()
                &&& last.callback_revision() < self.checks() <= last.callback_revision() + 2
                &&& last.inserted() ==> self.insertion == Some(last)
                &&& self.insertion matches Some(mine) ==> {
                    let release = self.release.unwrap();
                    &&& 0 < mine.index() <= last.index()
                    &&& mine.inserted() && mine.join().precise()
                    &&& mine.owner() == owner
                    &&& same_registration(mine.entry(), last.entry())
                    &&& release.owner() == owner
                    &&& release.target() == last.entry()
                    &&& release.precise() && release.absent()
                }
            },
        }
    }

    pub proof fn cleanup(&self, owner: Waiters)
        requires self.finished(owner),
        ensures
            self.checks() >= 1,
            self.attempts() == 0 <==> self.checks() == 1,
            self.attempts() == 0 <==> self.registration().is_none(),
            self.released() == self.inserted_at().is_some(),
            self.removed() ==> self.released(),
            self.inserted_at() matches Some(i) ==> 0 < i <= self.attempts(),
            self.checks() >= self.attempts() + 1,
            self.checks() <= 2 * self.attempts() + 1,
            self.exact_cleanup(),
    {
        if let Some(release) = self.release {
            let entry = release.target();
            assert(release.absent() && release.precise());
            assert forall|i: int| 0 <= i < self.remaining().len()
                implies #[trigger] self.remaining()[i] != identity(entry) by {
                assert(!same_registration(release.after()[i], entry));
            }
            if let Some(i) = release.removed() {
                assert(same_registration(release.before()[i], entry));
                assert(self.remaining() =~= self.previous().remove(i));
            }
        }
    }

    pub(super) proof fn immediate(owner: Waiters) -> (result: Self)
        ensures result.finished(owner), result.checks() == 1, result.attempts() == 0,
    {
        Self { last: None, insertion: None, release: None, checks: 1 }
    }
}

impl WaiterGuard<'_> {
    pub(super) open spec fn origin(
        &self, prior: Option<RegisteredAttempt>, last: RegisteredAttempt,
    ) -> Option<RegisteredAttempt> {
        if last.inserted() {
            Some(last)
        } else if self.registration.is_some() && self.registration.unwrap().removes {
            prior
        } else {
            None
        }
    }

    pub(super) open spec fn responsible(&self, mine: Option<RegisteredAttempt>, attempt: nat) -> bool {
        &&& mine.is_some() == (self.registration.is_some() && self.registration.unwrap().removes)
        &&& mine matches Some(origin) ==> {
            &&& 0 < origin.index() <= attempt
            &&& origin.owner() == *self.waiters
            &&& origin.inserted() && origin.join().precise()
            &&& same_registration(origin.entry(), self.registration.unwrap().entry)
        }
    }

    pub(super) fn release_registration(&mut self) -> (released: Ghost<Option<ReleaseReceipt>>)
        ensures
            released@.is_some() == (old(self).registration.is_some() && old(self).registration.unwrap().removes),
            released@.is_some() ==> released@.unwrap().owner() == *old(self).waiters
                && released@.unwrap().generation() == old(self).registration.unwrap().entry.generation()
                && released@.unwrap().target() == old(self).registration.unwrap().entry
                && released@.unwrap().absent()
                && released@.unwrap().precise(),
            final(self).registration.is_none(),
            final(self).waiters == old(self).waiters,
            final(self).current == old(self).current,
    {
        let active = match self.registration.take() {
            Some(active) => active,
            _absent @ None => return Ghost(None),
        };
        proof { use_type_invariant(&active); }
        if !active.removes {
            return Ghost(None);
        }
        let tracked authority = active.authority.get().tracked_unwrap();
        let held = LockedList::acquire(self.waiters);
        let _released = held.unregister(&active.entry, Tracked(authority));
        Ghost(Some(_released@))
    }
}

impl Waiters {
    pub(super) fn finish_wait(
        guard: &mut WaiterGuard<'_>, Ghost(last): Ghost<RegisteredAttempt>,
        Ghost(origin): Ghost<Option<RegisteredAttempt>>, Ghost(checks): Ghost<nat>,
    ) -> (exit: Ghost<WaitExit>)
        requires
            old(guard).registration.is_some(),
            old(guard).registration.unwrap().entry == last.entry(),
            old(guard).responsible(origin, last.index()),
            last.inserted() ==> origin == Some(last),
            last.owner() == *old(guard).waiters, last.index() > 0,
            last.join().precise(), last.join().for_thread(old(guard).current),
            last.join().entry() == last.entry(),
            last.index() + 1 <= checks <= 2 * last.index() + 1,
            1 <= last.callback_revision() < checks <= last.callback_revision() + 2,
        ensures
            final(guard).generation().is_none(),
            exit@.finished(*old(guard).waiters),
            exit@.attempts() == last.index(), exit@.checks() == checks,
            exit@.registration() == Some((last.entry().id(), thread_id(old(guard).current), last.entry().generation())),
    {
        let _released = guard.release_registration();
        Ghost(WaitExit { last: Some(last), insertion: origin, release: _released@, checks })
    }
}

} // verus!
