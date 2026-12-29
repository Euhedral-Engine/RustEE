// verus: trusted
//! Standard arithmetic proof imports and the erased accounting tokens.

#[cfg(verus_keep_ghost)]
#[path = "verus/history.rs"]
pub(super) mod history;
#[cfg(verus_keep_ghost)]
#[path = "verus/model.rs"]
pub(super) mod model;
#[cfg(verus_keep_ghost)]
#[path = "verus/reads.rs"]
pub(super) mod reads;

#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool::available_slots) use history::{ReadLog, Seen};
#[cfg(not(verus_keep_ghost))]
pub(in crate::pool::size_class_pool::available_slots) type ReadLog = ();
#[cfg(not(verus_keep_ghost))]
pub(in crate::pool::size_class_pool::available_slots) type Seen<T> = core::marker::PhantomData<T>;

#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool::available_slots) use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool::available_slots) use model::Availability;
#[cfg(not(verus_keep_ghost))]
pub(in crate::pool::size_class_pool::available_slots) type ViewSeen = ();
#[cfg(verus_keep_ghost)]
pub(super) type WordTokens =
    vstd::tokens::MapToken<vstd::prelude::nat, model::WordValue, Availability::words>;
#[cfg(not(verus_keep_ghost))]
pub(super) type WordTokens = ();
#[cfg(verus_keep_ghost)]
pub(super) type StampTokens =
    vstd::tokens::MapToken<vstd::prelude::nat, model::WordStamps, Availability::stamps>;
#[cfg(not(verus_keep_ghost))]
pub(super) type StampTokens = ();
#[cfg(verus_keep_ghost)]
pub(crate) use vstd::std_specs::bits::axiom_u64_trailing_zeros;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::wrapping::u32_specs::wrapping_add as u32_wrapping_add;

#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "the plain build uses the machine's names for erased tokens"
)]
pub(in crate::pool::size_class_pool::available_slots) mod Availability {
    pub type Instance = ();
    pub type available = ();
    pub type reserved = ();
    pub type words = ();
    pub type owned = ();
    pub type pending_credit_multiset = ();
    pub type events = ();
    pub type awaiting = ();
    pub type last_credit = ();
    pub type calls = ();
    pub type issued = ();
    pub type stamps = ();
    pub type publications = ();
    pub type snapshots = ();
}

#[cfg(verus_keep_ghost)]
#[path = "verus/values.rs"]
pub(in crate::pool::size_class_pool) mod values;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool) use crate::pool::banked_lifo::trusted::{
    LinkDirectory, LinkOwner, RawActorRight, SlotActor, SlotActorCatalog,
};
#[cfg(verus_keep_ghost)]
pub(super) use values::{SlotCustody, ValueOwner, slot_storage as SlotStorage};
#[cfg(not(verus_keep_ghost))]
pub(in crate::pool::size_class_pool) type LinkDirectory = ();
#[cfg(not(verus_keep_ghost))]
pub(in crate::pool::size_class_pool) type LinkOwner = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type RawActorRight = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type SlotActor = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type SlotActorCatalog = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type SlotCustody = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type ValueOwner = ();
#[cfg(not(verus_keep_ghost))]
pub(super) use erased_slot_storage as SlotStorage;
#[cfg(not(verus_keep_ghost))]
pub(in crate::pool::size_class_pool::available_slots) mod erased_slot_storage {
    pub type Instance = ();
    #[allow(
        non_camel_case_types,
        reason = "matches the name of the erased state machine token"
    )]
    pub type ready = ();
}
