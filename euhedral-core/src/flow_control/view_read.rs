// verus: proven
//! Typed reads preserve callback-owned light and cold caches.

use super::cold::ColdCache;
use super::epoch::CellEpoch;
use super::native::Value;
use super::{CacheFetch, CacheRead, EntryValue, FullRead, RetainedCache, SnapshotEntry, read_full};
#[cfg(verus_keep_ghost)]
use super::{LightContents, cold::ColdContents, snapshot_valid};
use vstd::prelude::*;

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
        id < entries@.len() && entries@[id as int].epoch == epoch.number()
            ==> after@.value() == before.value(),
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
