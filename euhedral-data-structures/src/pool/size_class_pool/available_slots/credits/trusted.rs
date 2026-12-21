// verus: trusted
//! Standard arithmetic proof imports and the erased accounting tokens.

#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool::available_slots) use super::model::Availability;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool::available_slots) use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(not(verus_keep_ghost))]
pub(in crate::pool::size_class_pool::available_slots) type ViewSeen = ();
#[cfg(verus_keep_ghost)]
pub(super) type WordTokens = vstd::tokens::MapToken<vstd::prelude::nat, u64, Availability::words>;
#[cfg(not(verus_keep_ghost))]
pub(super) type WordTokens = ();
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
    pub type pending_credit = ();
}
