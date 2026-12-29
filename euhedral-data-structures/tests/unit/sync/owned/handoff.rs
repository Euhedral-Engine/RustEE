// verus: proven
#![cfg(verus_keep_ghost)]
//! Shared reads and a subsequent exclusive write to the same plain cell.

use crate::sync::{Owned, OwnedPermission};
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

type Access = (OwnedPermission<u64>, ViewSeen);

#[verus_verify]
#[verus_spec(prior =>
    ensures prior == *old(value), *final(value) == 42,
)]
fn replace(value: &mut u64) -> u64 {
    let prior = *value;
    *value = 42;
    prior
}

#[verus_verify]
#[verus_spec(copy => ensures copy == *value,)]
fn read_value(value: &u64) -> u64 {
    *value
}

#[verus_verify]
fn readers_agree_before_the_next_owner_writes(initial: u64, shared: u64) {
    proof_decl! { let tracked fresh: Access; }
    let cell = {
        proof_with! { => Tracked(fresh) }
        Owned::new(initial)
    };
    proof_decl! { let tracked published: Access; }
    proof! {
        broadcast use group_thread_view_axioms;
        assert(fresh.0.value() == initial);
        assert(fresh.1@.contains(fresh.0.thread_view()));
    }
    // SAFETY: The initial owner holds the entire permission.
    unsafe {
        proof_with! { Tracked(fresh.0), Tracked(fresh.1) => Tracked(published) }
        cell.set(shared);
    }
    proof_decl! {
        broadcast use group_thread_view_axioms;
        let tracked (left, right, start) = published.0.split(published.1);
        let tracked first: Access;
        let tracked second: Access;
    }
    // SAFETY: Each reader has a separate share of the same publication.
    let a = unsafe {
        proof_with! { Tracked(left), Tracked(start) => Tracked(first) }
        cell.get()
    };
    // SAFETY: The other read share covers the same cell and starting view.
    let b = unsafe {
        proof_with! { Tracked(right), Tracked(start) => Tracked(second) }
        cell.read(read_value)
    };
    proof! {
        assert(a == shared);
        assert(read_value.ensures((&shared,), b));
        assert(b == shared);
    }
    proof_decl! {
        let tracked joined = first.1.join(second.1);
        let tracked (writer, visible) = first.0.combine(second.0, joined);
        let tracked edited: Access;
    }
    proof! {
        assert(writer.value() == a && writer.value() == b);
        assert(visible@.contains(first.1@) && visible@.contains(second.1@));
    }
    // SAFETY: Both reads have returned, and the next owner has their combined permission and view.
    let old_value = unsafe {
        proof_with! { Tracked(writer), Tracked(visible) => Tracked(edited) }
        cell.write(replace)
    };
    proof! { assert(old_value == shared && edited.0.value() == 42); }
    // SAFETY: The caller carries the complete post-write permission and view.
    let returned = unsafe {
        proof_with! { Tracked(edited.0), Tracked(edited.1) => _ }
        cell.get()
    };
    proof! { assert(returned == 42); }
}
