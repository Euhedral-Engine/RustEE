// verus: proven
#[cfg(verus_keep_ghost)]
use super::specifications::{same_registration_spec, same_thread_spec};
use super::{same_registration, same_thread, strong_owners, unpark};
use std::sync::Arc;
use std::thread::Thread;
use vstd::prelude::*;

verus! {

pub(super) struct Registrations {
    entries: Vec<Arc<Thread>>,
}

impl Registrations {
    pub(super) closed spec fn entries(&self) -> Seq<Arc<Thread>> {
        self.entries@
    }

    pub(super) closed spec fn unique_threads(&self) -> bool {
        forall|first: int, second: int| 0 <= first < second < self.entries().len()
            ==> !same_thread_spec(
                #[trigger] *self.entries()[first], #[trigger] *self.entries()[second])
    }

    pub(super) const fn new() -> (list: Self)
        ensures list.entries().len() == 0, list.unique_threads(),
    {
        Self { entries: Vec::new() }
    }

    pub(super) fn register(&mut self, thread: &Thread) -> (entry: Arc<Thread>)
        requires old(self).unique_threads(),
        ensures
            final(self).unique_threads(),
            same_thread_spec(*entry, *thread),
            final(self).entries().contains(entry),
            final(self).entries() == old(self).entries()
                || final(self).entries() == old(self).entries().push(entry),
            final(self).entries().len() > old(self).entries().len()
                ==> forall|index: int| 0 <= index < old(self).entries().len()
                    ==> !same_thread_spec(
                        #[trigger] *old(self).entries()[index], *thread),
    {
        let mut index = 0;
        while index < self.entries.len()
            invariant
                index <= self.entries().len(),
                self.entries() == old(self).entries(),
                self.unique_threads(),
                forall|i: int| 0 <= i < index ==> !same_thread_spec(
                    #[trigger] *self.entries()[i], *thread),
            decreases self.entries().len() - index,
        {
            let existing = &self.entries[index];
            if same_thread(existing, thread) {
                return Arc::clone(existing);
            }
            index += 1;
        }
        let entry = Arc::new(thread.clone());
        self.entries.push(Arc::clone(&entry));
        assert(self.entries().last() == entry);
        assert(self.entries().contains(entry));
        entry
    }

    pub(super) fn take(&mut self) -> (entries: Vec<Arc<Thread>>)
        ensures
            entries@ == old(self).entries(),
            final(self).entries().len() == 0,
            final(self).unique_threads(),
    {
        let mut drained = Vec::new();
        std::mem::swap(&mut drained, &mut self.entries);
        drained
    }

    pub(super) fn wake(entries: Vec<Arc<Thread>>) {
        let mut index = 0;
        let ghost mut woken = Seq::<Arc<Thread>>::empty();
        while index < entries.len()
            invariant
                index <= entries@.len(),
                woken == entries@.take(index as int),
            decreases entries@.len() - index,
        {
            let _observed = unpark(&entries[index]);
            proof {
                woken = woken.push(_observed@);
                assert(woken =~= entries@.take(index + 1));
            }
            index += 1;
        }
        assert(woken =~= entries@);
    }

    fn find(&self, registration: &Arc<Thread>) -> (index: Option<usize>)
        ensures
            match index {
                Some(index) => index < self.entries().len() && same_registration_spec(
                    self.entries()[index as int], *registration),
                None => forall|index: int| 0 <= index < self.entries().len()
                    ==> !same_registration_spec(
                        #[trigger] self.entries()[index], *registration),
            },
    {
        let mut index = 0;
        while index < self.entries.len()
            invariant
                index <= self.entries().len(),
                forall|i: int| 0 <= i < index ==> !same_registration_spec(
                    #[trigger] self.entries()[i], *registration),
            decreases self.entries().len() - index,
        {
            if same_registration(&self.entries[index], registration) {
                return Some(index);
            }
            index += 1;
        }
        None
    }

    pub(super) fn contains(&self, registration: &Arc<Thread>) -> (found: bool)
        ensures
            found == exists|index: int| 0 <= index < self.entries().len()
                && same_registration_spec(
                    #[trigger] self.entries()[index], *registration),
    {
        self.find(registration).is_some()
    }

    pub(super) fn release(&mut self, registration: &Arc<Thread>) -> (observed: Ghost<usize>)
        requires old(self).unique_threads(),
        ensures
            final(self).unique_threads(),
            observed@ == 2 ==> forall|index: int| 0 <= index < final(self).entries().len()
                ==> !same_registration_spec(#[trigger] final(self).entries()[index], *registration),
            observed@ != 2 ==> final(self).entries() == old(self).entries(),
    {
        let count = strong_owners(registration);
        // The list and this guard are the last owners if no outer wait shares this entry.
        if count == 2 {
            self.unregister(registration);
        }
        Ghost(count)
    }

    fn unregister(&mut self, registration: &Arc<Thread>)
        requires old(self).unique_threads(),
        ensures
            final(self).unique_threads(),
            forall|index: int| 0 <= index < final(self).entries().len()
                ==> !same_registration_spec(#[trigger] final(self).entries()[index], *registration),
    {
        if let Some(index) = self.find(registration) {
            let ghost before = self.entries();
            self.entries.remove(index);
            proof {
                assert forall|i: int| 0 <= i < self.entries().len() implies
                    !same_registration_spec(#[trigger] self.entries()[i], *registration) by {
                    let original = if i < index { i } else { i + 1 };
                    assert(self.entries()[i] == before[original]);
                    assert(same_thread_spec(*before[index as int], **registration));
                    if original < index {
                        assert(!same_thread_spec(*before[original], *before[index as int]));
                    } else {
                        assert(!same_thread_spec(*before[index as int], *before[original]));
                    }
                }
            }
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "../../../tests/unit/sync/waiters/registrations.rs"]
mod tests;
