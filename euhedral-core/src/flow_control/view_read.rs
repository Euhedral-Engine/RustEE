// verus: proven
//! Typed reads preserve callback-owned light and cold caches.

use super::cold::ColdCache;
use super::epoch::CellEpoch;
use super::native::Value;
#[cfg(verus_keep_ghost)]
use super::native::{stored_type, stored_value, strong_allocation};
use super::{CacheFetch, CacheRead, EntryValue, FullRead, RetainedCache, SnapshotEntry, read_full};
#[cfg(verus_keep_ghost)]
use super::{LightContents, cold::ColdContents, retained_projection, snapshot_valid};
use vstd::prelude::*;

verus! {

pub(in crate::flow_control) open spec fn fetched_projection<T>(owner: Value, value: Option<&T>) -> bool {
    let allocation = strong_allocation(&owner);
    &&& value.is_some() <==> stored_type::<T>(allocation)
    &&& value.is_some() ==> *value.unwrap() == stored_value::<T>(allocation)
}

pub(in crate::flow_control) open spec fn cold_miss<T>(
    before: Seq<(u64, Value)>,
    entries: Seq<(u64, Value)>,
    epoch: u64,
    fetched: Option<Value>,
    value: Option<&T>,
) -> bool {
    match fetched {
        Some(owner) => entries == before.push((epoch, owner))
            && fetched_projection(owner, value),
        None => entries == before && value.is_none(),
    }
}

} // verus!

#[verus_verify]
#[inline]
#[verus_spec(value =>
    with Tracked(before): Tracked<ColdContents>
        -> after: Tracked<ColdContents>
    requires
        cold.owns(&before),
        snapshot_valid(entries@, Some(epoch.publication().id()), true),
        fetch.requires(()),
    ensures
        cold.owns(&after@),
        ColdCache::entries(&before).len() <= ColdCache::entries(&after@).len(),
        ColdCache::entries(&after@).take(ColdCache::entries(&before).len() as int)
            =~= ColdCache::entries(&before),
        if id < entries@.len() && entries@[id as int].epoch == epoch.number() {
            let slot = entries@[id as int].value.owned_slot();
            &&& after@.value() == before.value()
            &&& value.is_some() <==> slot is Full
            &&& value.is_some()
                ==> *value.unwrap() == stored_value::<T>(strong_allocation(&slot->Full_0))
        } else {
            let prior = ColdCache::entries(&before);
            let retained = ColdCache::entries(&after@);
            if retained_projection::<T>(prior, epoch.number(), None) {
                exists|fetched: Option<Value>| #[trigger] fetch.ensures((), fetched)
                    && cold_miss(prior, retained, epoch.number(), fetched, value)
            } else {
                retained == prior && retained_projection(prior, epoch.number(), Some(value))
            }
        },
)]
pub(in crate::flow_control) unsafe fn full<'view, T: Send + Sync + 'static>(
    entries: &'view [SnapshotEntry<EntryValue>],
    cold: &'view ColdCache,
    id: usize,
    epoch: &CellEpoch<T>,
    fetch: &impl Fn() -> Option<Value>,
) -> Option<&'view T> {
    // SAFETY: the selected snapshot has the matching typed epoch publication.
    let selected = unsafe { read_full(entries, id, epoch) };
    let result = match selected {
        FullRead::Present(value) => (value, verus_exec_expr! { Tracked(before) }),
        FullRead::Missing => {
            proof_decl! { let tracked after; }
            let value = {
                proof_with! { Tracked(before) => Tracked(after) }
                cold.read(epoch.id(), fetch)
            };
            (value, verus_exec_expr! { Tracked(after) })
        }
    };
    let (value, _after) = result;
    proof_with! { |= _after }
    value
}

#[verus_verify]
#[inline]
#[verus_spec(value =>
    with Tracked(before_light): Tracked<LightContents>, Tracked(before_cold): Tracked<ColdContents>
        -> after: (Tracked<LightContents>, Tracked<ColdContents>)
    requires
        light.owns(&before_light), cold.owns(&before_cold),
        fetch.requires(()), fetch_cold.requires(()),
    ensures
        light.owns(&after.0@), cold.owns(&after.1@),
        before_light.value().entries().len() <= after.0@.value().entries().len(),
        after.0@.value().entries().take(before_light.value().entries().len() as int)
            =~= before_light.value().entries(),
        ColdCache::entries(&before_cold).len() <= ColdCache::entries(&after.1@).len(),
        ColdCache::entries(&after.1@).take(ColdCache::entries(&before_cold).len() as int)
            =~= ColdCache::entries(&before_cold),
        ({
            let before = before_light.value().entries();
            let entries = after.0@.value().entries();
            if retained_projection::<T>(before, epoch, None) {
                exists|fetched: CacheFetch| #[trigger] fetch.ensures((), fetched)
                    && match fetched {
                        CacheFetch::Value(owner) => entries == before.push((epoch, owner))
                            && after.1@.value() == before_cold.value()
                            && fetched_projection(owner, value),
                        CacheFetch::Nothing => entries == before
                            && after.1@.value() == before_cold.value() && value.is_none(),
                        CacheFetch::Cold => {
                            let prior = ColdCache::entries(&before_cold);
                            let retained = ColdCache::entries(&after.1@);
                            entries == before && if retained_projection::<T>(prior, epoch, None) {
                                exists|owner: Option<Value>| #[trigger] fetch_cold.ensures((), owner)
                                    && cold_miss(prior, retained, epoch, owner, value)
                            } else {
                                retained == prior && retained_projection(prior, epoch, Some(value))
                            }
                        },
                    }
            } else {
                &&& entries == before
                &&& after.1@.value() == before_cold.value()
                &&& retained_projection(before, epoch, Some(value))
            }
        }),
)]
pub(in crate::flow_control) fn light<'view, T: Send + Sync + 'static>(
    light: &'view RetainedCache,
    cold: &'view ColdCache,
    epoch: u64,
    fetch: &impl Fn() -> CacheFetch,
    fetch_cold: &impl Fn() -> Option<Value>,
) -> Option<&'view T> {
    proof_decl! { let tracked after_light; }
    let selected = {
        proof_with! { Tracked(before_light) => Tracked(after_light) }
        light.read(epoch, fetch)
    };
    let result = match selected {
        CacheRead::Answer(value) => (value, verus_exec_expr! { Tracked(before_cold) }),
        CacheRead::Cold => {
            proof_decl! { let tracked after_cold; }
            let value = {
                proof_with! { Tracked(before_cold) => Tracked(after_cold) }
                cold.read(epoch, fetch_cold)
            };
            (value, verus_exec_expr! { Tracked(after_cold) })
        }
    };
    let (value, _after_cold) = result;
    proof_with! { |= (Tracked(after_light), _after_cold) }
    value
}
