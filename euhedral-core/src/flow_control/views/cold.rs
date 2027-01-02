// verus: proven
//! Callback-owned cold values occupy one word in a view.

#[cfg(verus_keep_ghost)]
use super::native::MoveContents;
use super::native::{ManagedCell, RestoreContents, Value, take_moved};
use super::{cold_pin, retain_cold};
use vstd::prelude::*;

type ColdValues = Box<Vec<(u64, Value)>>;
#[cfg(verus_keep_ghost)]
pub(super) type ColdContents = MoveContents<ColdValues>;

verus! {

#[repr(transparent)]
pub(in crate::flow_control) struct ColdCache {
    values: ManagedCell<ColdValues>,
}

impl ColdCache {
    pub closed spec fn owns(&self, contents: &MoveContents<ColdValues>) -> bool {
        contents.matches(&self.values)
    }

    pub closed spec fn entries(contents: &MoveContents<ColdValues>) -> Seq<(u64, Value)> {
        match contents.value() {
            Some(values) => values@,
            None => Seq::empty(),
        }
    }
}

} // verus!

#[verus_verify]
impl ColdCache {
    #[inline]
    #[verus_spec(cache =>
        with -> contents: Tracked<MoveContents<ColdValues>>
        ensures cache.owns(&contents@), Self::entries(&contents@).len() == 0,
    )]
    pub(in crate::flow_control) const fn new() -> Self {
        proof_decl! { let tracked contents; }
        let values = {
            proof_with! { => Tracked(contents) }
            super::native::new_movable()
        };
        proof_with! { |= Tracked(contents) }
        Self { values }
    }

    #[inline]
    #[verus_spec(guard =>
        with Tracked(contents): Tracked<MoveContents<ColdValues>>
        requires self.owns(&contents),
        ensures guard.owner() == &self.values, guard.value() == contents.value(),
    )]
    fn take(&self) -> RestoreContents<'_, ColdValues> {
        verus_exec_expr! { take_moved(&self.values, Tracked(contents)) }
    }

    #[inline]
    #[verus_spec(projected =>
        with Tracked(contents): Tracked<MoveContents<ColdValues>>
            -> after: Tracked<MoveContents<ColdValues>>
        requires self.owns(&contents),
        ensures
            self.owns(&after@),
            after@.value() == contents.value(),
            super::retained_projection(Self::entries(&after@), epoch, projected),
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "returned references borrow the real cache"
    )]
    pub(in crate::flow_control) fn get<'cache, T: Send + Sync + 'static>(
        &'cache self,
        epoch: u64,
    ) -> Option<Option<&'cache T>> {
        proof_with! { Tracked(contents) }
        let guard = self.take();
        let pointer = match guard.get() {
            Some(values) => cold_pin(values, epoch),
            None => None,
        };
        let _after = guard.restore();
        proof! { assert(super::retained_pointer(Self::entries(&_after@), epoch, pointer)); }
        let projected = match pointer {
            Some(pointer) => {
                // SAFETY: restoration keeps the selected Arc in the borrowed cache.
                let value = unsafe {
                    proof_with! { Tracked(_after.borrow()) }
                    super::native::project_cold(pointer, self)
                };
                Some(value)
            }
            None => None,
        };
        proof_with! { |= _after }
        projected
    }

    #[inline]
    #[verus_spec(projected =>
        with Tracked(contents): Tracked<MoveContents<ColdValues>>
            -> after: Tracked<MoveContents<ColdValues>>
        requires self.owns(&contents),
        ensures
            self.owns(&after@),
            Self::entries(&after@) == Self::entries(&contents).push((epoch, owner)),
            projected.is_some() <==> super::native::stored_type::<T>(super::native::strong_allocation(&owner)),
            projected.is_some() ==> *projected.unwrap() == super::native::stored_value::<T>(super::native::strong_allocation(&owner)),
    )]
    pub(in crate::flow_control) fn keep<T: Send + Sync + 'static>(
        &self,
        epoch: u64,
        owner: Value,
    ) -> Option<&T> {
        proof_decl! { let ghost retained_owner = owner; }
        proof_with! { Tracked(contents) }
        let mut guard = self.take();
        let values = guard.get_mut();
        if values.is_none() {
            *values = Some(Box::new(Vec::new()));
        }
        let pointer = retain_cold(values.as_mut().unwrap(), epoch, owner);
        let _after = guard.restore();
        proof! {
            let entries = Self::entries(&_after@);
            let last = entries.len() as int - 1;
            assert(entries[last] == (epoch, retained_owner));
            assert(super::native::strong_allocation(&entries[last].1) == super::native::pointer_allocation(&pointer));
        }
        // SAFETY: restoration transfers the matching Arc back into the borrowed cache.
        let projected = unsafe {
            proof_with! { Tracked(_after.borrow()) }
            super::native::project_cold(pointer, self)
        };
        proof_with! { |= _after }
        projected
    }

    #[inline]
    #[verus_spec(output =>
        with Tracked(contents): Tracked<MoveContents<ColdValues>>
            -> after: Tracked<MoveContents<ColdValues>>
        requires self.owns(&contents), fetch.requires(()),
        ensures
            self.owns(&after@),
            ({
                let before = Self::entries(&contents);
                let entries = Self::entries(&after@);
                &&& before.len() <= entries.len()
                &&& entries.take(before.len() as int) =~= before
                &&& if super::retained_projection::<T>(before, epoch, None) {
                    exists|fetched: Option<Value>| #[trigger] fetch.ensures((), fetched)
                        && match fetched {
                            Some(owner) => entries == before.push((epoch, owner))
                                && {
                                    let allocation = super::native::strong_allocation(&owner);
                                    &&& output.is_some() <==> super::native::stored_type::<T>(allocation)
                                    &&& output.is_some() ==> *output.unwrap() == super::native::stored_value::<T>(allocation)
                                },
                            None => entries == before && output.is_none(),
                        }
                } else {
                    entries == before && super::retained_projection(before, epoch, Some(output))
                }
            }),
    )]
    pub(in crate::flow_control) fn read<T: Send + Sync + 'static>(
        &self,
        epoch: u64,
        fetch: &impl Fn() -> Option<Value>,
    ) -> Option<&T> {
        proof_decl! { let tracked restored; }
        let cached = {
            proof_with! { Tracked(contents) => Tracked(restored) }
            self.get(epoch)
        };
        let result = match cached {
            Some(value) => {
                proof! {
                    let entries = Self::entries(&restored);
                    let i = choose|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).0 == epoch;
                    assert(!super::retained_projection::<T>(entries, epoch, None));
                }
                (value, verus_exec_expr! { Tracked(restored) })
            }
            None => match fetch() {
                Some(owner) => {
                    proof_decl! { let tracked after; }
                    let value = {
                        proof_with! { Tracked(restored) => Tracked(after) }
                        self.keep(epoch, owner)
                    };
                    (value, verus_exec_expr! { Tracked(after) })
                }
                None => (None, verus_exec_expr! { Tracked(restored) }),
            },
        };
        let (value, _after) = result;
        proof_with! { |= _after }
        value
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/flow_control/views/cold.rs"]
mod tests;
