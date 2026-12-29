//! Fixed-capacity linked stacks with guarded tags and a bounded fallback.

use std::sync::atomic::{AtomicU32, AtomicU64};

#[cfg(test)]
use encoding::FIRST_EPOCH;
use epoch::Epoch;
use epoch_count::EpochCount;
use free_ids::FreeWord;
pub(super) use free_ids::StorageError;
use link::NextLink;
use record::{NO_DEBT, Record};
use references::ReferenceCount;
use word::CLOSED;
pub(super) use word::END;
#[cfg(test)]
use word::{COHORT, FROZEN, UNINITIALIZED, cursor};

#[path = "../../tests/unit/pool/banked_lifo/tagged/cohort/sample/completed.rs"]
mod completed;
#[path = "../../tests/unit/pool/banked_lifo/cohort_detached/checkout.rs"]
mod drain_checkout;
#[path = "../../tests/unit/pool/banked_lifo/gate/first_reader.rs"]
mod first_reader;
#[path = "../../tests/unit/pool/banked_lifo/custody/raw_release.rs"]
mod raw_release;
#[path = "../../tests/unit/pool/banked_lifo/cohort_remove/attempt.rs"]
mod removal_attempt;

mod banks;
mod custody;
pub(super) use custody::{BankedLifo, LifoHead};
mod cohort_admission;
mod cohort_clear;
mod cohort_clear_admitted;
mod cohort_clear_pinned;
mod cohort_detach;
mod cohort_detached;
mod cohort_push;
mod cohort_remove;
pub(super) mod dispatch;
mod encoding;
mod epoch;
mod epoch_allocate;
mod epoch_count;
mod fast;
mod free_ids;
mod gate;
mod link;
mod pin;
mod record;
mod record_allocate;
mod references;
mod tagged;
pub(super) mod trusted;
mod wide;
mod word;

const _: () = assert!(size_of::<NextLink>() == size_of::<AtomicU32>());
const _: () = assert!(align_of::<NextLink>() == align_of::<AtomicU32>());
const _: () = assert!(size_of::<FreeWord>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<FreeWord>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<Epoch>() == 3 * size_of::<AtomicU64>());
const _: () = assert!(align_of::<Epoch>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<EpochCount>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<EpochCount>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<ReferenceCount>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<ReferenceCount>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<Record>() == 4 * size_of::<AtomicU64>());
const _: () = assert!(align_of::<Record>() == align_of::<AtomicU64>());
#[cfg(test)]
const LAST_STAMP: u32 = (FROZEN - 2) >> 1;

#[cfg(test)]
#[path = "../../tests/unit/pool/banked_lifo.rs"]
mod tests;
