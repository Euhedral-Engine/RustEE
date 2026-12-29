// verus: proven
//! Bounded storage and head initialization.

use super::super::encoding::{Encoding, FIRST_EPOCH};
use super::super::epoch::Epoch;
use super::super::fast::FastHead;
use super::super::free_ids::{FreeWord, StorageError, words_for};
use super::super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::super::link::keep_initialized_links_in_view;
use super::super::record::Record;
#[cfg(verus_keep_ghost)]
use super::super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::super::trusted::SlotActorCatalog;
#[cfg(verus_keep_ghost)]
use super::super::trusted::SlotActorPermits;
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::EpochRegistration;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::BackingPred;
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::{OwnedChain, initial_directory, top};
#[cfg(verus_keep_ghost)]
use super::super::trusted::debt_calls::DebtCustody;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::{InitialHeadActors, RosterStartup};
#[cfg(verus_keep_ghost)]
use super::super::trusted::startup::BankedInitial;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{LinkOwner, owns_write};
use super::super::word::END;
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(result =>
        ensures
            result.is_ok() == Self::storage_fits(capacity),
            result.is_ok() ==> {
                let (size, records, epochs) = result.unwrap();
                &&& size == capacity
                &&& records == 2 * (capacity as int)
                &&& epochs == 3 * (capacity as int) && epochs < usize::MAX - 1
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::pool) fn checked_lengths(
        capacity: u32,
    ) -> Result<(usize, usize, usize), StorageError> {
        let size = capacity as usize;
        if size as u128 != capacity as u128 || size > (FIRST_EPOCH - 1) / 3 {
            return Err(StorageError);
        }
        let records = size * 2;
        let epochs = size * 3;
        if !Self::array_fits::<NextLink>(size)
            || !Self::array_fits::<Record>(records)
            || !Self::array_fits::<Epoch>(epochs)
            || !Self::array_fits::<FreeWord>(words_for(records))
            || !Self::array_fits::<FreeWord>(words_for(epochs))
        {
            return Err(StorageError);
        }
        Ok((size, records, epochs))
    }

    #[verus_spec(result =>
        with Ghost(record_ns): Ghost<(int, int, int, int)>, Ghost(epoch_ns): Ghost<(int, int, int)>,
            Ghost(link_ns): Ghost<int>, Ghost(debt_ns): Ghost<int>, Ghost(head_count): Ghost<nat>,
            Ghost(attachment): Ghost<Option<InstanceId>>, Tracked(initial): Tracked<ViewSeen>
            -> built: Tracked<(ViewSeen, Option<BankedInitial>)>
        requires
            capacity < u32::MAX,
            full ==> attachment.is_none(),
            record_ns.0 != record_ns.1, record_ns.0 != record_ns.2, record_ns.1 != record_ns.2,
            epoch_ns.0 != epoch_ns.1,
        ensures
            built@.0@.contains(initial@), built@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let initial = built@.1.unwrap();
                &&& result.unwrap().prepared(initial, built@.0@, record_ns, epoch_ns, link_ns, capacity, full)
                &&& result.unwrap().head_input(initial.owners(), built@.0@, link_ns, full)
                &&& result.unwrap().capacity() == capacity
                &&& result.unwrap().attachment() == attachment
                &&& result.unwrap().debt_namespace() == debt_ns
                &&& result.unwrap().slot_head_count() == head_count
                &&& result.unwrap().owns_debt_registry()
                &&& Self::storage_fits(capacity)
            },
    )]
    pub(in crate::pool) fn new(capacity: u32, full: bool) -> Result<Self, StorageError> {
        let (_, records, epochs) = match Self::checked_lengths(capacity) {
            Ok(lengths) => lengths,
            Err(error) => {
                return {
                    proof_decl! { let tracked refused = (initial, None::<BankedInitial>); }
                    proof_with! { |= Tracked(refused) }
                    Err(error)
                };
            }
        };
        proof_decl! { let tracked built; }
        let lifo = {
            proof_with! { Ghost(record_ns), Ghost(epoch_ns), Ghost(link_ns), Ghost(debt_ns), Ghost(head_count), Ghost(attachment), Tracked(initial) => Tracked(built) }
            Self::allocate(capacity, full, records, epochs)
        };
        proof_with! { |= Tracked(built) }
        lifo
    }

    #[verus_spec(result =>
        with Ghost(record_ns): Ghost<(int, int, int, int)>, Ghost(epoch_ns): Ghost<(int, int, int)>,
            Ghost(link_ns): Ghost<int>, Ghost(debt_ns): Ghost<int>, Ghost(head_count): Ghost<nat>,
            Ghost(attachment): Ghost<Option<InstanceId>>, Tracked(initial): Tracked<ViewSeen>
            -> built: Tracked<(ViewSeen, Option<BankedInitial>)>
        requires
            capacity < u32::MAX, 2 * (capacity as int) + 1 < usize::MAX,
            full ==> attachment.is_none(),
            record_count == 2 * (capacity as int), epoch_count == 3 * (capacity as int),
            epoch_count < FIRST_EPOCH && epoch_count <= u64::MAX,
            record_ns.0 != record_ns.1, record_ns.0 != record_ns.2, record_ns.1 != record_ns.2,
            epoch_ns.0 != epoch_ns.1,
        ensures
            built@.0@.contains(initial@), built@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let initial = built@.1.unwrap();
                &&& result.unwrap().prepared(initial, built@.0@, record_ns, epoch_ns, link_ns, capacity, full)
                &&& result.unwrap().head_input(initial.owners(), built@.0@, link_ns, full)
                &&& result.unwrap().capacity() == capacity
                &&& result.unwrap().attachment() == attachment
                &&& result.unwrap().debt_namespace() == debt_ns
                &&& result.unwrap().slot_head_count() == head_count
                &&& result.unwrap().owns_debt_registry()
            },
    )]
    fn allocate(
        capacity: u32,
        full: bool,
        record_count: usize,
        epoch_count: usize,
    ) -> Result<Self, StorageError> {
        proof_decl! {
            let tracked (Tracked(budget), Tracked(mut charges)) = epoch_charges::Instance::new(epoch_count as int);
            let tracked (Tracked(catalog), Tracked(actors), Tracked(raw_rights), _, _, Tracked(parked), Tracked(enrolled), Tracked(heads), _, _, Tracked(raw_census), Tracked(private_count), _, _, _, Tracked(orders), Tracked(private_order), _, _, _, _, _, _, _, _, _, _, _, _) =
                SlotActorCatalog::new(capacity, head_count);
            let tracked (backing, debt_start) = BackingPred::initialize(budget.id(), super::super::trusted::startup::backing_namespace(record_ns, epoch_ns),
                catalog.clone(), raw_census, enrolled);
            let tracked head_start = RosterStartup::new(heads, parked, private_count, catalog.clone(), orders.into_map(), private_order);
            let tracked (Tracked(epoch_ids), Tracked(epoch_unstarted), _) = IdStart::Instance::new();
            let tracked epoch_permit = epoch_unstarted.tracked_unwrap();
            let ghost epoch_registry = epoch_ids.id();
            let tracked recorded;
        }
        let record_allocation = {
            proof_with! { Ghost(record_ns.0), Ghost(record_ns.1), Ghost(record_ns.2), Ghost(record_ns.3),
            Tracked(initial), Ghost(epoch_count as int), Ghost(backing.constant().1), Ghost((catalog.id(), capacity)), Ghost(epoch_registry), Tracked(&mut charges) => Tracked(recorded) }
            Record::allocate(record_count)
        };
        if record_allocation.is_err() {
            return {
                proof_decl! { let tracked failure = (recorded.0, None::<BankedInitial>); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let (records, free_records) = record_allocation.unwrap();
        proof_decl! { let tracked epochs_ready; }
        let epoch_allocation = {
            proof_with! { Ghost(epoch_ns.0), Ghost(epoch_ns.1), Ghost(budget.id()), Ghost(epoch_ns.2), Ghost(backing.constant().1),
            Tracked(recorded.0), Tracked(epoch_ids), Tracked(epoch_permit),
            Ghost(super::super::trusted::startup::epoch_inventory_namespace(record_ns, epoch_ns)), Ghost(catalog.id()) => Tracked(epochs_ready) }
            Epoch::allocate(epoch_count)
        };
        if epoch_allocation.is_err() {
            return {
                proof_decl! { let tracked failure = (epochs_ready.0, None::<BankedInitial>); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let (epochs, free_epochs) = epoch_allocation.unwrap();
        let encoding = Encoding::new(capacity);
        proof_decl! { let tracked assembled; }
        let linked = {
            proof_with! { Tracked(epochs_ready.0), Ghost(link_ns) => Tracked(assembled) }
            NextLink::allocate(capacity, full)
        };
        if linked.is_none() {
            return {
                proof_decl! { let tracked failure = (assembled.1, None::<BankedInitial>); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let links = linked.unwrap();
        proof_decl! {
            let tracked debts = DebtCustody::initialize(free_records.start_id(), backing.constant().1, debt_ns, debt_start);
        }
        let lifo = verus_exec_expr! { Self {
            encoding,
            free_records,
            free_epochs,
            records,
            epochs,
            links,
            slot_actors: Tracked(catalog),
            backing: Tracked(backing),
            debt_custody: Tracked(debts),
            attachment: Ghost(attachment),
        } };
        proof_decl! {
            let tracked built = BankedInitial {
                head_start, owners: assembled.0, actors: (actors, raw_rights), charges, record_start: recorded.1.tracked_unwrap(),
                epoch_start: epochs_ready.1.tracked_unwrap(),
            };
            lifo.project_slot_head_count();
            lifo.confirm_fresh_slot_actors(built.actors, capacity);
            lifo.confirm_prepared(built, assembled.1@, record_ns, epoch_ns, link_ns, capacity, full);
        }
        proof_decl! { let tracked success = (assembled.1, Some(built)); }
        proof_with! { |= Tracked(success) }
        Ok(lifo)
    }

    #[verus_spec(head =>
        with Ghost(link_ns): Ghost<int>, Ghost(head_ns): Ghost<(int, int, int)>,
            Ghost(epoch_ns): Ghost<(int, int)>, Tracked(owners): Tracked<Map<nat, LinkOwner>>,
            Tracked(initial): Tracked<ViewSeen>, Ghost(ordinal): Ghost<nat>, Tracked(rosters): Tracked<&mut RosterStartup>,
            Tracked(actors): Tracked<Option<SlotActorPermits>>
            -> built: Tracked<(Map<nat, LinkOwner>, ViewSeen, Ghost<InitialHeadActors>)>
        requires self.head_input(owners, initial@, link_ns, full), epoch_ns.0 != epoch_ns.1,
            full ==> self.attachment().is_none() && ordinal == 0,
            self.slot_actor_capacity() == self.capacity(), old(rosters).catalog() == self.slot_actor_id(),
            old(rosters).unbound(), old(rosters).pending().contains(ordinal), actors.is_some() == full,
            full ==> self.fresh_slot_actors(actors.unwrap()),
            self.backing_namespace() != epoch_ns.0, self.backing_namespace() != epoch_ns.1,
        ensures
            built@.1@.contains(initial@),
            head.links() == self.link_directory(),
            head.cohort_namespace() == head_ns.0,
            head.uses(self, link_ns),
            self.initial_loose_links(built@.0, built@.1@, full),
            if full {
                built@.0.dom().is_empty()
            } else {
                built@.0 == owners && self.head_input(built@.0, built@.1@, link_ns, false)
            },
            head.started(self, built@.1@, owners, link_ns, head_ns, epoch_ns, full),
            final(rosters).unbound(), final(rosters).catalog() == self.slot_actor_id(),
            final(rosters).pending() == old(rosters).pending().remove(ordinal),
            final(rosters).access_state().order(ordinal).len() == if full { self.capacity() as nat } else { 0nat },
            forall|i: int| 0 <= i < final(rosters).access_state().order(ordinal).len() ==>
                #[trigger] final(rosters).access_state().order(ordinal)[i] == i,
            old(rosters).access_state().advanced(final(rosters).access_state(), ordinal,
                if full { self.capacity() as int } else { 0int }),
            head.actor_ordinal() == ordinal,
            built@.2@.bound(self.slot_actor_id(), ordinal, head.selector_identity().1,
                if full { self.capacity() as nat } else { 0nat }),
            built@.2@.members() == if full { Set::<nat>::range(0, self.capacity() as nat) } else { Set::<nat>::empty() },
    )]
    pub(in crate::pool) fn head(&self, full: bool) -> LifoHead {
        let slot = if full && !self.links.is_empty() {
            0
        } else {
            END
        };
        proof_decl! {
            let ghost capacity = self.encoding.capacity();
            let ghost directory = initial_directory(self.links@, owners.dom());
            range_set_properties(0nat, self.links@.len());
            assert(owners.dom() =~= Set::<nat>::range(0, self.links@.len()));
            let tracked (chain, remaining) =
                OwnedChain::from_initial_links(self.links@, owners, initial@, capacity, full, link_ns);
            assert(top(chain.order) == slot);
            let ghost unused = arbitrary::<InstanceId>();
            let tracked epoch_ready;
        }
        let initial_epoch = {
            proof_with! { Ghost(epoch_ns.0), Ghost(epoch_ns.1), Ghost(self.backing_budget()), Ghost(0int), Ghost(self.backing_id()), Ghost(true),
            Ghost(unused), Ghost(FIRST_EPOCH), Ghost((directory, capacity)), Tracked(initial) => Tracked(epoch_ready) }
            Epoch::new()
        };
        proof_decl! {
            let tracked pending = epoch_ready.2.tracked_unwrap();
            let ghost inline = EpochRegistration { identity: pending.epoch(), presence: initial_epoch.presence_id(), reset_at: initial_epoch.access_reset(EpochAccess::Permanent).cursor.last, cursor_point: initial_epoch.access_reset(EpochAccess::Permanent).cursor.point, inline_reset: Some(initial_epoch.access_reset(EpochAccess::Permanent)), pending: pending.instance(), domain: pending.domain() };
            let tracked ready_view = epoch_ready.1;
            let tracked fast_ready;
            chain.preserve_view(directory, initial@, ready_view@);
            let tracked catalog = self.slot_actor_catalog();
            if actors.is_some() {
                self.project_fresh_permits(actors.unwrap());
            }
        }
        let fast = {
            proof_with! { Ghost((self.free_records.start_id(), self.free_records.keys())), Ghost(capacity), Ghost(head_ns), Ghost(directory),
            Ghost(inline), Ghost(self.backing_id()), Ghost(self.debt_id()), Ghost(self.free_epochs.keys()), Tracked(pending), Tracked(chain), Tracked(ready_view),
            Ghost(ordinal), Tracked(catalog), Tracked(rosters), Tracked(actors), Ghost(self.attachment()) => Tracked(fast_ready) }
            FastHead::new(slot)
        };
        proof! {
            fast.project_cohort_namespace();
            initial_epoch.forward_initial(ready_view@, fast_ready.0@);
        }
        proof_decl! {
            if !full {
                keep_initialized_links_in_view(self.links@, remaining, initial@, fast_ready.0@, capacity, false, link_ns);
                assert forall|index: nat| #[trigger] remaining.dom().contains(index) implies
                    owns_write(self.link_directory(), index, remaining[index], fast_ready.0@)
                    && remaining[index].payload.is_none() by {
                    let link = self.links@[index as int];
                    assert(link.current_write_seen(remaining[index], fast_ready.0@));
                    assert(self.link_directory()[index] == (link.loc(), link.history_id()));
                }
            }
            let tracked built = (remaining, fast_ready.0, fast_ready.1);
        }
        proof_with! { |= Tracked(built) }
        LifoHead {
            fast,
            initial_epoch,
        }
    }
}
