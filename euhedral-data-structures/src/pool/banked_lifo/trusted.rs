// verus: trusted
//! Build glue for erased proof state and the native disposal of a released bank guard.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(super) use vstd::invariant::create_open_invariant_credit;

use super::gate::BankReader;

verus! {

/// The bank lease has already been consumed. The guard holds no other resource.
#[verifier::external_body]
pub(super) fn discard_released(reader: BankReader<'_>)
    requires reader.released(),
    opens_invariants none
    no_unwind
{
    core::mem::forget(reader);
}

} // verus!

#[cfg(verus_keep_ghost)]
#[path = "verus/chain.rs"]
pub(super) mod chain;
#[cfg(verus_keep_ghost)]
pub(super) use chain::chain_storage as ChainStorage;
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use chain::{LinkDirectory, owns_write};
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased chain authority token names"
)]
pub(super) mod ChainStorage {
    pub type Instance = ();
    pub type state = ();
}
#[cfg(not(verus_keep_ghost))]
pub(super) type LinkDirectory = ();
#[cfg(verus_keep_ghost)]
#[path = "verus/encoding.rs"]
mod encoding_model;
#[cfg(verus_keep_ghost)]
#[path = "verus/gate.rs"]
pub(super) mod gate_model;
#[cfg(verus_keep_ghost)]
#[path = "verus/ids.rs"]
pub(super) mod id_model;
#[cfg(verus_keep_ghost)]
pub(super) use id_model::word_ids as WordIds;
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased metadata ID token names"
)]
pub(super) mod WordIds {
    pub type Instance = ();
    pub type free = ();
    pub type stamps = ();
    pub type writes = ();
}
#[cfg(verus_keep_ghost)]
#[path = "verus/id_start.rs"]
pub(super) mod id_start;
#[cfg(verus_keep_ghost)]
pub(super) use id_start::id_start as IdStart;
#[cfg(not(verus_keep_ghost))]
#[allow(non_snake_case, reason = "erased bitmap startup token names")]
pub(super) mod IdStart {
    pub type Instance = ();
}
#[cfg(verus_keep_ghost)]
#[path = "verus/id_zeroes.rs"]
pub(super) mod id_zeroes;
#[cfg(verus_keep_ghost)]
pub(super) use id_zeroes::zero_storage as ZeroStorage;
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased zero-count custody names"
)]
pub(super) mod ZeroStorage {
    pub type Instance = ();
    pub type ready = ();
}
#[cfg(verus_keep_ghost)]
#[path = "verus/link.rs"]
pub(super) mod link_model;
#[cfg(verus_keep_ghost)]
pub(super) use link_model::link_log::{Instance as LinkLog, writes as LinkWrites};
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use link_model::{LinkOwner, LinkPublication};
#[cfg(not(verus_keep_ghost))]
pub(super) type LinkLog = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type LinkWrites = ();
#[cfg(verus_keep_ghost)]
#[path = "verus/record.rs"]
pub(super) mod record_fields;
#[cfg(verus_keep_ghost)]
pub(super) use metadata::MetadataKey;
#[cfg(verus_keep_ghost)]
pub(super) use record_fields::FieldState;
#[cfg(not(verus_keep_ghost))]
pub(super) type FieldState = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type MetadataKey = ();
#[cfg(verus_keep_ghost)]
#[path = "verus/refs_model/mod.rs"]
pub(super) mod refs_model;
#[cfg(verus_keep_ghost)]
pub(super) use refs_model::ref_model as RefModel;
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased reference ledger token names"
)]
pub(super) mod RefModel {
    pub type Instance = ();
    pub type state = ();
}
#[cfg(verus_keep_ghost)]
#[path = "verus/root_records/mod.rs"]
pub(super) mod root_records;
#[cfg(verus_keep_ghost)]
pub(super) use root_records::cohort_roots as CohortRoots;
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased cohort publication state machine"
)]
pub(super) mod CohortRoots {
    pub type Instance = ();
    pub type state = ();
}

#[cfg(verus_keep_ghost)]
#[path = "verus/backings/mod.rs"]
pub(super) mod backings;
#[cfg(verus_keep_ghost)]
#[path = "verus/pending.rs"]
pub(super) mod pending;
#[cfg(verus_keep_ghost)]
#[path = "verus/refs_history.rs"]
pub(super) mod refs_history;
#[cfg(verus_keep_ghost)]
#[path = "verus/rejected_records.rs"]
pub(super) mod rejected_records;
#[cfg(verus_keep_ghost)]
pub(super) use rejected_records::RejectedRow;
#[cfg(not(verus_keep_ghost))]
pub(super) type RejectedRow = ();
#[cfg(verus_keep_ghost)]
pub(super) use backings::AccountRight;
#[cfg(not(verus_keep_ghost))]
pub(super) type AccountRight = ();
#[cfg(verus_keep_ghost)]
pub(super) use refs_history::count_log::{Instance as CountLog, writes as CountWrites};
#[cfg(not(verus_keep_ghost))]
pub(super) type CountLog = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type CountWrites = ();

#[cfg(verus_keep_ghost)]
#[path = "verus/tags.rs"]
pub(super) mod tags;
#[cfg(verus_keep_ghost)]
pub use tags::AvailabilityObservation;
#[cfg(verus_keep_ghost)]
#[path = "verus/wide.rs"]
pub(super) mod wide_model;
#[cfg(verus_keep_ghost)]
pub(super) use tags::{MarkObservation, stamp_log as StampLog};
#[cfg(not(verus_keep_ghost))]
pub(super) type MarkObservation = ();
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "plain replacements for erased tagged history tokens"
)]
pub(super) mod StampLog {
    pub type Instance = ();
    pub type ledger = ();
    pub type cohort_started = ();
}

#[cfg(verus_keep_ghost)]
pub(super) use gate_model::{Activation, Admission, Published, gate_model as GateModel};
#[cfg(verus_keep_ghost)]
pub(super) use vstd::multiset::lemma_multiset_empty_len;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::set_lib::lemma_len_subset;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::std_specs::bits::axiom_u64_trailing_zeros;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::tokens::{UniqueElementToken, UniqueKeyValueToken};
#[cfg(verus_keep_ghost)]
pub(super) use vstd::wrapping::u64_specs::{wrapping_add, wrapping_sub};

#[cfg(not(verus_keep_ghost))]
pub(super) type Admission = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type Activation = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type Published = ();
#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "plain replacements for erased bank accounting tokens"
)]
pub(super) mod GateModel {
    pub type Instance = ();
    pub type state = ();
}

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_anchors.rs"]
pub(super) mod epoch_anchors;
#[cfg(verus_keep_ghost)]
pub(super) use epoch_anchors::EpochAnchorNumber;
#[cfg(not(verus_keep_ghost))]
pub(super) type EpochAnchorNumber = ();

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_charges.rs"]
pub(super) mod epoch_charges;

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_refs.rs"]
pub(super) mod epoch_refs;

#[cfg(verus_keep_ghost)]
pub(super) use epoch_refs::epoch_refs as EpochRefs;

#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased epoch ledger token names"
)]
pub(super) mod EpochRefs {
    pub type Instance = ();
    pub type state = ();
}

#[cfg(verus_keep_ghost)]
#[path = "verus/debt_calls.rs"]
pub(super) mod debt_calls;
#[cfg(verus_keep_ghost)]
pub(super) use debt_calls::DebtInvariant;
#[cfg(not(verus_keep_ghost))]
pub(super) type DebtInvariant = ();

#[cfg(verus_keep_ghost)]
pub(super) use debt_calls::debt_calls as DebtCalls;

#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased debt exchange token names"
)]
pub(super) mod DebtCalls {
    pub type Instance = ();
    pub type next = ();
}

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_retirement.rs"]
pub(super) mod epoch_retirement;

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_word/links.rs"]
mod epoch_links;

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_word/presence.rs"]
mod epoch_presence;

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_word/segments.rs"]
mod epoch_segments;

#[cfg(verus_keep_ghost)]
#[path = "verus/epoch_word.rs"]
pub(super) mod epoch_word;

#[cfg(verus_keep_ghost)]
pub(super) use epoch_word::{EpochFieldKey, EpochFields, EpochReset, EpochWriter};
#[cfg(not(verus_keep_ghost))]
pub(super) type EpochFieldKey = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type EpochFields = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type EpochWriter = ();

#[cfg(verus_keep_ghost)]
#[path = "verus/startup.rs"]
pub(super) mod startup;
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use startup::BankedReady;

#[cfg(verus_keep_ghost)]
#[path = "verus/active_chain.rs"]
pub(super) mod active_chain;
#[cfg(verus_keep_ghost)]
#[path = "verus/metadata.rs"]
pub(super) mod metadata;

#[cfg(verus_keep_ghost)]
pub(super) use active_chain::{EpochRegistration, root_chain_storage as RootChainStorage};
#[cfg(not(verus_keep_ghost))]
pub(super) type EpochRegistration = ();

#[cfg(not(verus_keep_ghost))]
#[allow(
    non_snake_case,
    non_camel_case_types,
    reason = "erased root chain custody token names"
)]
pub(super) mod RootChainStorage {
    pub type Instance = ();
    pub type state = ();
}

#[cfg(verus_keep_ghost)]
pub(super) use backings::BackingInvariant;
#[cfg(not(verus_keep_ghost))]
pub(super) type BackingInvariant = ();

#[cfg(verus_keep_ghost)]
#[path = "free_ids/verus/inventory/mod.rs"]
pub(super) mod inventory;
#[cfg(verus_keep_ghost)]
pub(super) use inventory::{Inventory, bitmap_inventory::words as InventoryWord};
#[cfg(not(verus_keep_ghost))]
pub(super) type Inventory = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type InventoryWord = ();

#[cfg(verus_keep_ghost)]
#[path = "verus/proposal_custody.rs"]
pub(super) mod proposal_custody;
#[cfg(verus_keep_ghost)]
#[path = "verus/quota.rs"]
pub(super) mod quota;

#[cfg(verus_keep_ghost)]
#[path = "verus/slot_actor_startup.rs"]
pub(super) mod slot_actor_startup;

#[cfg(verus_keep_ghost)]
#[path = "verus/slot_actor_roster.rs"]
pub(super) mod slot_actor_roster;

#[cfg(verus_keep_ghost)]
#[path = "verus/slot_actor_custody.rs"]
pub(super) mod slot_actor_custody;

#[cfg(verus_keep_ghost)]
pub(super) use slot_actor_custody::HeldActors;
#[cfg(not(verus_keep_ghost))]
pub(super) type HeldActors = ();

#[cfg(verus_keep_ghost)]
#[path = "verus/slot_actors.rs"]
pub(super) mod slot_actors;

#[cfg(verus_keep_ghost)]
pub(in crate::pool) use slot_actors::{
    ActorPhase, InitialHeadActors, RawActorRight, RosterInvariant, RosterStartup, SlotActor,
    SlotActorCatalog,
};
#[cfg(not(verus_keep_ghost))]
pub(super) type SlotActorCatalog = ();

#[cfg(verus_keep_ghost)]
pub(super) use slot_actors::RiseGrant;
#[cfg(not(verus_keep_ghost))]
pub(super) type RiseGrant = ();

#[cfg(verus_keep_ghost)]
pub(super) use slot_actors::GateGrant;
#[cfg(not(verus_keep_ghost))]
pub(super) type GateGrant = ();

#[cfg(verus_keep_ghost)]
pub(super) type ActorPermitMap = vstd::tokens::MapToken<vstd::prelude::nat, ActorPhase, SlotActor>;

#[cfg(verus_keep_ghost)]
pub(in crate::pool) type SlotActorPermits = (
    ActorPermitMap,
    vstd::tokens::MapToken<vstd::prelude::nat, Option<slot_actors::RawLane>, RawActorRight>,
);

#[cfg(verus_keep_ghost)]
pub(super) type HeadPermitMap = vstd::tokens::MapToken<
    vstd::prelude::nat,
    slot_actors::HeadRosterValue,
    slot_actors::HeadRoster,
>;

#[cfg(verus_keep_ghost)]
#[path = "verus/tagged_actors.rs"]
pub(super) mod tagged_actors;

#[cfg(verus_keep_ghost)]
#[path = "verus/cohort_actors.rs"]
pub(super) mod cohort_actors;
