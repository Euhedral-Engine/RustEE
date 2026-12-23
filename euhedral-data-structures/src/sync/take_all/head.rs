// verus: proven
//! Native head accesses and the tracked generation they observe.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::PAtomicWeakPtr;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

use super::Sealed;
#[cfg(verus_keep_ghost)]
use super::epoch_access::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::epochs::{
    HeadVersions, address_agrees_in_epoch, append_version, extend_epoch,
    fresh_successor_reads_the_tip, has_seen, initialize_epoch, reopen_epoch, version,
};
#[cfg(verus_keep_ghost)]
use super::head_state::{
    HeadFacts, extend_pointer_index, pointer_origins, record_sealed_history, sealed_address,
};
#[cfg(verus_keep_ghost)]
use super::links::{add_link, chain_matches, chain_visible_at, next_pointer, owns_link};
#[cfg(verus_keep_ghost)]
use super::order::StackOrder;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::types::{
    Admission, EpochInstance, EpochPublication, EpochUse, HeadInvariant, HeadRead, LinkBinding,
    LinkLease, Offer, OrderInstance, Reset, Seal, SealAttempt, TakenLinks, Versions, Winner,
};

verus! {

type Read<N> = (*mut N, Tracked<HeadRead>);
type InitialHead<N> = (Head<N>, Tracked<ViewSeen>);
type OfferedLink<N> = (Offer, LinkLease<N>);
type ClosedHead<N> = (Seal, Winner, TakenLinks<N>);
type ExchangeRequest<N> = (Tracked<Option<OfferedLink<N>>>, Ghost<Option<Sealed>>, Tracked<Option<SealAttempt>>);
type Exchange<N> = (
    Result<*mut N, *mut N>, Tracked<Option<HeadRead>>, Tracked<Option<OfferedLink<N>>>,
    Tracked<Option<Admission>>, Tracked<Option<ClosedHead<N>>>, Tracked<Option<SealAttempt>>,
);

#[verifier::reject_recursive_types(N)]
pub(super) struct Head<N> {
    atomic: PAtomicWeakPtr<N>,
    #[allow(dead_code, reason = "only the proof accesses the state machine")]
    order: Tracked<OrderInstance>,
    #[allow(dead_code, reason = "only the proof accesses the history receipts")]
    versions: Tracked<Versions>,
    #[allow(dead_code, reason = "only the proof accesses the invariant")]
    inv: Tracked<HeadInvariant<N>>,
    #[allow(dead_code, reason = "only the proof accesses generation custody")]
    epochs: Tracked<EpochInstance>,
}

impl<N> Head<N> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.inv@.constant().0 == self.atomic.loc()
        &&& self.inv@.constant().1 == self.order@.id()
        &&& self.inv@.constant().2 == self.versions@.id()
        &&& self.inv@.constant().3 == self.epochs@.id()
    }

    pub closed spec fn epoch_id(&self) -> InstanceId {
        self.inv@.constant().3
    }

    pub closed spec fn versions_id(&self) -> InstanceId {
        self.inv@.constant().2
    }

    pub closed spec fn order_id(&self) -> InstanceId {
        self.inv@.constant().1
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv@.namespace()
    }

    pub closed spec fn null(&self) -> *mut N {
        self.inv@.constant().4@
    }

    pub closed spec fn sees(&self, view: ThreadView, stamp: nat) -> bool {
        exists|point: AtomicPointsTo<*mut N>| #![trigger point.get_timestamp(view)]
            point.loc() == self.atomic.loc() && has_seen(point, view, stamp)
    }

    pub(super) proof fn seen_monotonic(&self, earlier: ThreadView, later: ThreadView, stamp: nat)
        requires self.sees(earlier, stamp), later.contains(earlier),
        ensures self.sees(later, stamp),
    {
        let point = choose|point: AtomicPointsTo<*mut N>| #![trigger point.get_timestamp(earlier)]
            point.loc() == self.atomic.loc() && has_seen(point, earlier, stamp);
        point.get_timestamp_monotonic(later, earlier);
    }

    proof fn establish_seen(&self, point: AtomicPointsTo<*mut N>, view: ThreadView, stamp: nat)
        requires point.loc() == self.atomic.loc(), has_seen(point, view, stamp),
        ensures self.sees(view, stamp),
    {}

    proof fn use_seen(&self, point: AtomicPointsTo<*mut N>, view: ThreadView, stamp: nat)
        requires point.loc() == self.atomic.loc(), self.sees(view, stamp),
        ensures has_seen(point, view, stamp),
    {
        let prior = choose|prior: AtomicPointsTo<*mut N>| #![trigger prior.get_timestamp(view)]
            prior.loc() == self.atomic.loc() && has_seen(prior, view, stamp);
        prior.get_timestamp_loc(point, view);
    }

    #[inline(always)]
    pub(super) fn begin_seal(&self) -> (attempt: Tracked<SealAttempt>)
        requires self.wf(),
        ensures attempt@.instance_id() == self.order_id(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked attempt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                attempt = self.order.borrow().begin_seal(&mut state.0.1.0.1.1);
            }
        });
        Tracked(attempt)
    }

    #[inline]
    pub(super) fn new(null: *mut N, Ghost(namespace): Ghost<int>) -> ((head, view): InitialHead<N>)
        requires null.addr() == 0,
        ensures
            head.wf(),
            head.null() == null,
            head.namespace() == namespace,
        opens_invariants none
        no_unwind
    {
        let (atomic, Tracked(point), Tracked(view), Ghost(initial)) = PAtomicWeakPtr::new(null);
        let tracked (Tracked(order), Tracked(current), _, _, Tracked(offers), _, _, Tracked(next_seal), _) = StackOrder::Instance::open();
        let tracked (Tracked(versions), Tracked(written), _) = HeadVersions::Instance::initialize(version(initial, null));
        let tracked (Tracked(epochs), Tracked(epoch), Tracked(next), Tracked(active), Tracked(frozen), _, _) =
            EpochAccess::Instance::initialize(EpochPublication {
                generation: 0, first_write: initial, publication_view: view@,
            });
        let tracked state = ((epoch, next), (active, frozen));
        proof {
            broadcast use group_view_history;
            initialize_epoch(point.hist(), initial, null, view@);
        }
        let tracked inv = HeadInvariant::new(
            (atomic.loc(), order.id(), versions.id(), epochs.id(), Ghost(null)),
            ((point, ((current, (offers, next_seal)), (written, (state, Ghost(HeadFacts { tip: initial, pointers: Map::empty() }))))), Map::tracked_empty()),
            namespace,
        );
        (Self { atomic, order: Tracked(order), versions: Tracked(versions), inv: Tracked(inv), epochs: Tracked(epochs) }, Tracked(view))
    }

    #[inline]
    pub(super) fn begin_access(
        &self,
        Tracked(view): Tracked<&ViewSeen>,
    ) -> (access: Tracked<Option<EpochUse>>)
        requires self.wf(),
        ensures access@.is_some() ==> {
            &&& access@.unwrap().instance_id() == self.epoch_id()
            &&& view@.contains(access@.unwrap().value().publication_view)
        },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked access;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let tracked ((publication, next), (active, frozen)) = &mut state.0.1.1.1.0;
                if frozen.value().is_none() && view@.contains(publication.value().publication_view) {
                    access = Some(self.epochs.borrow().enter(publication, next, active, frozen));
                } else {
                    access = None;
                }
            }
        });
        Tracked(access)
    }

    #[inline]
    pub(super) fn finish_access(&self, Tracked(access): Tracked<Option<EpochUse>>)
        requires self.wf(), access.is_some() ==> access.unwrap().instance_id() == self.epoch_id(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                if access.is_some() {
                    let tracked ticket = access.tracked_unwrap();
                    self.epochs.borrow().leave(ticket.key(), ticket.value(), &mut state.0.1.1.1.0.1.0, ticket);
                }
            }
        });
    }

    #[inline]
    pub(super) fn begin_reopen(&self, Tracked(view): Tracked<&ViewSeen>) -> (ready: Tracked<Option<Reset>>)
        requires self.wf(),
        ensures ready@.is_some() ==> {
            &&& ready@.unwrap().instance_id() == self.epoch_id()
            &&& ready@.unwrap().value().1 == view@
        },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked ready;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let current = state.0.1.0.0.value();
                let tip = state.0.1.1.1.1@.tip;
                let tracked ((publication, _), (active, frozen)) = &mut state.0.1.1.1.0;
                if frozen.value().is_none() && active.value().is_empty() && state.0.1.0.1.0.value().is_empty()
                    && (current.sealed.is_some() || current.pushed.len() == 0)
                    && has_seen(state.0.0, view@, tip)
                {
                    ready = Some(self.epochs.borrow().freeze((tip, view@, current.generation), publication, active, frozen));
                } else {
                    ready = None;
                }
            }
        });
        Tracked(ready)
    }

    #[inline]
    pub(super) fn reopen(
        &self,
        null: *mut N,
        Tracked(ready): Tracked<Reset>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((publication, written): (Ghost<EpochPublication>, Tracked<HeadRead>))
        requires
            self.wf(),
            null == self.null(),
            ready.instance_id() == self.epoch_id(),
            ready.value().1 == old(view)@,
        ensures
            final(view)@ == publication@.publication_view,
            publication@.publication_view.contains(ready.value().1),
            publication@.generation == ready.value().2 + 1,
            ready.value().0 < publication@.first_write,
            written@.instance_id() == self.versions_id(),
            written@.element() == version(publication@.first_write, null),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let ghost publication;
        let tracked written;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost prior = state.0.0;
            let ghost facts = state.0.1.1.1.1@;
            let ghost old_epoch = state.0.1.1.1.0.0.0.value();
            let ghost cut = ready.value();
            proof {
                let tracked ((epoch, _), (active, frozen)) = &state.0.1.1.1.0;
                self.epochs.borrow().frozen_at(cut, epoch, active, frozen, &ready);
                assert(has_seen(prior, view@, facts.tip));
            }
            let Ghost(write) = self.atomic.store(null, Ordering::Release, Tracked(&mut *view), Tracked(&mut state.0.0));
            proof {
                broadcast use group_view_history;
                ThreadView::contains_strict_contains(view@, cut.1);
                reopen_epoch(prior, state.0.0, cut.1, view@, old_epoch.first_write, facts.tip, null, write);
                append_version(state.0.1.1.0.value(), prior.hist(), write.timestamp, null, write.message_view);
                self.versions.borrow().append(version(write.timestamp, null), &mut state.0.1.1.0);
                written = self.versions.borrow().observe(version(write.timestamp, null), &state.0.1.1.0);
                self.order.borrow().reopen(&mut state.0.1.0.0, &state.0.1.0.1.0);
                publication = EpochPublication {
                    generation: old_epoch.generation + 1,
                    first_write: write.timestamp,
                    publication_view: write.message_view,
                };
                let tracked ((epoch, _), (_, frozen)) = &mut state.0.1.1.1.0;
                self.epochs.borrow().resume(cut, publication, epoch, frozen, ready);
                state.0.1.1.1.1 = Ghost(HeadFacts { tip: write.timestamp, pointers: Map::empty() });
            }
        });
        (Ghost(publication), Tracked(written))
    }

    #[inline]
    pub(super) fn load(
        &self,
        Tracked(epoch): Tracked<&EpochUse>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(known): Tracked<Option<&Seal>>,
    ) -> (((pointer, observed), receipt): (Read<N>, Tracked<Option<Seal>>))
        requires
            self.wf(),
            epoch.instance_id() == self.epoch_id(),
            old(view)@.contains(epoch.value().publication_view),
            known.is_some() ==> {
                &&& known.unwrap().instance_id() == self.order_id()
                &&& self.sees(old(view)@, known.unwrap().element().stamp)
            },
        ensures
            self.sees(final(view)@, observed@.element().stamp),
            known.is_some() && known.unwrap().element().generation == epoch.value().generation ==> {
                &&& observed@.element().stamp == known.unwrap().element().stamp
                &&& pointer.addr() == sealed_address(known.unwrap().element().reason)
            },
            observed@.instance_id() == self.versions_id(),
            observed@.element() == version(observed@.element().stamp, pointer),
            epoch.value().first_write <= observed@.element().stamp,
            pointer.addr() != 3,
            final(view)@.contains(old(view)@),
            if pointer.addr() == 1 || pointer.addr() == 2 {
                &&& receipt@.is_some()
                &&& receipt@.unwrap().instance_id() == self.order_id()
                &&& receipt@.unwrap().element().generation == epoch.value().generation
                &&& receipt@.unwrap().element().stamp == observed@.element().stamp
                &&& receipt@.unwrap().element().stamp > epoch.value().first_write
                &&& pointer.addr() == sealed_address(receipt@.unwrap().element().reason)
            } else {
                receipt@.is_none()
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let pointer;
        let tracked observed;
        let tracked receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost prior_view = view@;
            proof {
                self.epochs.borrow().in_epoch(
                    epoch.key(), epoch.value(), &state.0.1.1.1.0.0.0, &state.0.1.1.1.0.1.1, epoch,
                );
                state.0.0.get_timestamp_monotonic(view@, epoch.value().publication_view);
                assert(has_seen(state.0.0, view@, epoch.value().first_write));
                if known.is_some() {
                    self.use_seen(state.0.0, view@, known.unwrap().element().stamp);
                }
            }
            let (value, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.0.0));
            pointer = value;
            proof {
                broadcast use group_view_history;
                let history = state.0.0.hist();
                assert(history.get(read.timestamp).is_some());
                assert(history.contains_timestamp(read.timestamp));
                assert(history.value(read.timestamp) == value);
                self.establish_seen(state.0.0, view@, read.timestamp);
                if known.is_some() && known.unwrap().element().generation == epoch.value().generation {
                    let tracked seal = known.tracked_unwrap();
                    let record = seal.element();
                    self.order.borrow().seal_is_current(record, &state.0.1.0.0, seal);
                    let tip = state.0.1.1.1.1@.tip;
                    assert(history.contains_timestamp(tip));
                    assert(history.value(tip).addr() == sealed_address(record.reason));
                    assert(tip == record.stamp);
                    assert(has_seen(state.0.0, prior_view, record.stamp));
                    assert(read.timestamp == record.stamp);
                }
                observed = self.versions.borrow().observe(version(read.timestamp, value), &state.0.1.1.0);
                receipt = if value.addr() == 1 || value.addr() == 2 {
                    let sealed = state.0.1.0.0.value().sealed.unwrap();
                    assert(sealed.1 == read.timestamp);
                    assert(read.timestamp != epoch.value().first_write);
                    Some(self.order.borrow().observe_seal(sealed.0, sealed.1, sealed.2, &state.0.1.0.0))
                } else {
                    None
                };
            }
        });
        ((pointer, Tracked(observed)), Tracked(receipt))
    }

    #[inline]
    pub(super) fn reserve(
        &self,
        Ghost(binding): Ghost<LinkBinding<N>>,
        Tracked(epoch): Tracked<&EpochUse>,
    ) -> (offer: Tracked<Option<Offer>>)
        requires self.wf(), epoch.instance_id() == self.epoch_id(), binding.node.addr() >= 4,
        ensures offer@.is_some() ==> {
            &&& offer@.unwrap().instance_id() == self.order_id()
            &&& offer@.unwrap().element() == (binding.node.addr(), binding.cell)
        },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked offer;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                self.epochs.borrow().in_epoch(
                    epoch.key(), epoch.value(), &state.0.1.1.1.0.0.0, &state.0.1.1.1.0.1.1, epoch,
                );
                let address = binding.node.addr();
                let link = binding.cell;
                let busy = state.0.1.0.1.0.value();
                if !state.0.1.0.0.value().pushed.contains(address) && !state.0.1.0.0.value().linked.contains(link)
                    && (forall|other| #[trigger] busy.contains(other) ==> other.0 != address && other.1 != link)
                {
                    offer = Some(self.order.borrow().begin_offer(address, link, &state.0.1.0.0, &mut state.0.1.0.1.0));
                } else {
                    offer = None;
                }
            }
        });
        Tracked(offer)
    }

    #[inline]
    pub(super) fn exchange(
        &self,
        source: (*mut N, Tracked<HeadRead>),
        replacement: *mut N,
        success: Ordering,
        Tracked(epoch): Tracked<&EpochUse>,
        Tracked(view): Tracked<&mut ViewSeen>,
        request: ExchangeRequest<N>,
    ) -> ((outcome, failed, pending, pushed, closed, retry): Exchange<N>)
        requires
            self.wf(),
            epoch.instance_id() == self.epoch_id(),
            old(view)@.contains(epoch.value().publication_view),
            source.1@.instance_id() == self.versions_id(),
            source.1@.element() == version(source.1@.element().stamp, source.0),
            epoch.value().first_write <= source.1@.element().stamp,
            source.0.addr() == 0 || source.0.addr() >= 4,
            request.2@.is_some() == request.1@.is_some(),
            request.2@.is_some() ==> request.2@.unwrap().instance_id() == self.order_id(),
            if request.1@.is_some() {
                &&& request.0@.is_none()
                &&& replacement.addr() == sealed_address(request.1@.unwrap())
                &&& success == Ordering::AcqRel
            } else {
                &&& request.0@.is_some()
                &&& request.0@.unwrap().0.instance_id() == self.order_id()
                &&& request.0@.unwrap().0.element() == (replacement.addr(), request.0@.unwrap().1.0@.cell)
                &&& request.0@.unwrap().1.0@.node == replacement
                &&& owns_link(request.0@.unwrap().1)
                &&& next_pointer(request.0@.unwrap().1) == source.0
                &&& old(view)@.contains(request.0@.unwrap().1.1.thread_view())
                &&& success == Ordering::Release
            },
        ensures
            final(view)@.contains(old(view)@),
            match outcome {
                Ok(previous) => {
                    &&& previous == source.0
                    &&& retry@.is_none()
                    &&& failed@.is_none()
                    &&& pending@.is_none()
                    &&& pushed@.is_some() == request.1@.is_none()
                    &&& closed@.is_some() == request.1@.is_some()
                    &&& pushed@.is_some() ==> {
                        &&& pushed@.unwrap().instance_id() == self.order_id()
                        &&& pushed@.unwrap().element() == (epoch.value().generation, replacement.addr(), replacement@.provenance)
                    }
                    &&& closed@.is_some() ==> {
                        let (record, winner, (facts, chain, ready)) = closed@.unwrap();
                        &&& record.instance_id() == self.order_id()
                        &&& record.element().generation == epoch.value().generation
                        &&& record.element().reason == request.1@.unwrap()
                        &&& record.element().winner == request.2@.unwrap().element()
                        &&& self.sees(final(view)@, record.element().stamp)
                        &&& record.element().stamp > epoch.value().first_write
                        &&& winner.instance_id() == self.order_id()
                        &&& winner.element() == record.element().generation
                        &&& record.element().pushed == facts@.0
                        &&& pointer_origins(facts@.1, record.element().origins)
                        &&& facts@.1.dom() =~= facts@.0.to_set()
                        &&& facts@.0.no_duplicates()
                        &&& chain_matches(chain, facts@.0, facts@.1, self.null(), ready@)
                        &&& previous == (if facts@.0.len() == 0 { self.null() } else { facts@.1[facts@.0.last()] })
                        &&& facts@.0.len() > 0 ==> previous.addr() >= 4 && previous.addr() == facts@.0.last()
                    }
                }
                Err(previous) => {
                    &&& retry@ == request.2@
                    &&& pushed@.is_none()
                    &&& closed@.is_none()
                    &&& pending@ == request.0@
                    &&& failed@.is_some()
                    &&& failed@.unwrap().instance_id() == self.versions_id()
                    &&& epoch.value().first_write <= failed@.unwrap().element().stamp
                    &&& failed@.unwrap().element() == version(failed@.unwrap().element().stamp, previous)
                    &&& previous.addr() != 3
                    &&& self.sees(final(view)@, failed@.unwrap().element().stamp)
                }
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (expected, Tracked(observed)) = source;
        let (offer, Ghost(seal), Tracked(attempt)) = request;
        let Tracked(offered) = offer;
        let outcome;
        let tracked failed;
        let tracked pending;
        let tracked pushed;
        let tracked closed;
        let tracked retry;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost before = state.0.0;
            let ghost earlier = state.0.1.1.1.1@;
            let ghost earlier_order = state.0.1.0.0.value();
            let ghost earlier_view = view@;
            let ghost first = epoch.value().first_write;
            proof {
                self.epochs.borrow().in_epoch(
                    epoch.key(), epoch.value(), &state.0.1.1.1.0.0.0, &state.0.1.1.1.0.1.1, epoch,
                );
                before.get_timestamp_monotonic(view@, epoch.value().publication_view);
                assert(has_seen(before, view@, first));
                self.versions.borrow().occurred(observed.element(), &state.0.1.1.0, &observed);
            }
            let (result, Ghost(update)) = self.atomic.compare_exchange_weak(
                expected, replacement, success, Tracked(&mut *view), Tracked(&mut state.0.0),
            );
            outcome = result;
            match result {
                Err(_actual) => {
                    proof {
                        broadcast use group_view_history;
                        assert(before.hist().get(update.load_timestamp).is_some());
                        assert(before.hist().contains_timestamp(update.load_timestamp));
                        assert(before.hist().value(update.load_timestamp) == _actual);
                        failed = Some(self.versions.borrow().observe(version(update.load_timestamp, _actual), &state.0.1.1.0));
                        self.establish_seen(state.0.0, view@, update.load_timestamp);
                        retry = attempt;
                        pending = offered;
                        pushed = None;
                        closed = None;
                    }
                }
                Ok(_actual) => {
                    proof {
                        broadcast use group_view_history;
                        let history = before.hist();
                        let source = update.load_timestamp;
                        let write = source + 1;
                        let old_source = observed.element().stamp;
                        assert(history.get(source).is_some());
                        assert(history.contains_timestamp(source));
                        assert(history.value(old_source) == expected);
                        assert(history.get_value(old_source) == Some(expected));
                        address_agrees_in_epoch(history, first, earlier.pointers, self.null(), old_source, source, expected, _actual);
                        fresh_successor_reads_the_tip(history, first, earlier.tip, source);
                        assert(state.0.1.0.0.value().sealed.is_none());
                        let pointers;
                        if seal.is_some() {
                            pointers = earlier.pointers;
                            chain_visible_at(
                                state.1, earlier_order.pushed, pointers, self.null(),
                                history.thread_view(source), view@,
                            );
                            self.order.borrow().unique_list(&state.0.1.0.0);
                            let tracked attempt = attempt.tracked_unwrap();
                            let id = attempt.element();
                            let tracked (Tracked(record), Tracked(winner)) =
                                self.order.borrow().seal(seal.unwrap(), write, id, &mut state.0.1.0.0, attempt);
                            self.establish_seen(state.0.0, view@, write);
                            let tracked taken = state.1;
                            state.1 = Map::tracked_empty();
                            closed = Some((record, winner, (Ghost((earlier_order.pushed, pointers)), taken, *view)));
                            pushed = None;
                        } else {
                            let tracked (offer, lease) = offered.tracked_unwrap();
                            let link = lease.0@.cell;
                            self.order.borrow().pending_offer(replacement.addr(), link, &state.0.1.0.0, &offer, &state.0.1.0.1.0);
                            ThreadView::contains_trans(view@, earlier_view, lease.1.thread_view());
                            ThreadView::contains_trans(update.store_message_view, view@, lease.1.thread_view());
                            ThreadView::contains_strict_contains(update.store_message_view, update.load_message_view);
                            add_link(
                                state.1, earlier_order.pushed, earlier.pointers, self.null(),
                                history.thread_view(source), update.store_message_view, replacement.addr(), lease,
                            );
                            state.1.tracked_insert(replacement.addr(), lease);
                            pointers = earlier.pointers.insert(replacement.addr(), replacement);
                            assert(!earlier.pointers.dom().contains(replacement.addr()));
                            pushed = Some(self.order.borrow().record_push(replacement.addr(), link, replacement@.provenance, &mut state.0.1.0.0, offer, &mut state.0.1.0.1.0));
                            closed = None;
                        }
                        retry = None;
                        failed = None;
                        pending = None;
                        append_version(state.0.1.1.0.value(), history, write, replacement, update.store_message_view);
                        self.versions.borrow().append(version(write, replacement), &mut state.0.1.1.0);
                        extend_epoch(history, first, earlier.tip, replacement, update.store_message_view);
                        extend_pointer_index(history, first, earlier.tip, earlier.pointers, pointers, self.null(), replacement, update.store_message_view);
                        record_sealed_history(history, first, earlier.tip, replacement, update.store_message_view, state.0.1.0.0.value().sealed);
                        before.get_timestamp_loc(state.0.0, epoch.value().publication_view);
                        state.0.1.1.1.1 = Ghost(HeadFacts { tip: write, pointers });
                    }
                }
            }
        });
        (outcome, Tracked(failed), Tracked(pending), Tracked(pushed), Tracked(closed), Tracked(retry))
    }

    #[inline]
    pub(super) fn observe_seal(
        &self,
        Tracked(epoch): Tracked<&EpochUse>,
        Tracked(offer): Tracked<Option<Offer>>,
        Tracked(observed): Tracked<&HeadRead>,
        Ghost(reason): Ghost<Sealed>,
        Tracked(attempt): Tracked<Option<SealAttempt>>,
    ) -> (receipt: Tracked<Seal>)
        requires
            self.wf(),
            epoch.instance_id() == self.epoch_id(),
            offer.is_some() ==> offer.unwrap().instance_id() == self.order_id(),
            observed.instance_id() == self.versions_id(),
            attempt.is_some() ==> attempt.unwrap().instance_id() == self.order_id(),
            epoch.value().first_write <= observed.element().stamp,
            observed.element().address == sealed_address(reason),
        ensures
            receipt@.instance_id() == self.order_id(),
            receipt@.element().generation == epoch.value().generation,
            receipt@.element().reason == reason,
            receipt@.element().stamp == observed.element().stamp,
            receipt@.element().stamp > epoch.value().first_write,
            attempt.is_some() ==> receipt@.element().winner != attempt.unwrap().element(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                self.epochs.borrow().in_epoch(
                    epoch.key(), epoch.value(), &state.0.1.1.1.0.0.0, &state.0.1.1.1.0.1.1, epoch,
                );
                self.versions.borrow().occurred(observed.element(), &state.0.1.1.0, observed);
                let history = state.0.0.hist();
                let stamp = observed.element().stamp;
                assert(history.contains_timestamp(stamp));
                assert(history.value(stamp).addr() == sealed_address(reason));
                let sealed = state.0.1.0.0.value().sealed.unwrap();
                receipt = self.order.borrow().observe_seal(reason, stamp, sealed.2, &state.0.1.0.0);
                if attempt.is_some() {
                    let tracked attempt = attempt.tracked_unwrap();
                    let id = attempt.element();
                    self.order.borrow().pending_seal(id, sealed.2, &state.0.1.0.0, &attempt);
                    self.order.borrow().lose_seal(id, attempt);
                }
                if offer.is_some() {
                    let tracked token = offer.tracked_unwrap();
                    self.order.borrow().refuse(token.element().0, token.element().1, &state.0.1.0.0, token, &mut state.0.1.0.1.0);
                }
            }
        });
        Tracked(receipt)
    }

    pub(super) proof fn admission_in_seal(
        tracked &self,
        tracked admission: &Admission,
        tracked receipt: &Seal,
    )
        requires
            self.wf(),
            admission.instance_id() == self.order_id(),
            receipt.instance_id() == self.order_id(),
            admission.element().0 == receipt.element().generation,
        ensures
            receipt.element().pushed.contains(admission.element().1),
            receipt.element().origins.dom().contains(admission.element().1),
            receipt.element().origins[admission.element().1] == admission.element().2,
    {
        let (generation, address, origin) = admission.element();
        self.order.borrow().matches_seal(generation, address, origin, receipt.element(), admission, receipt);
    }

    pub(super) proof fn same_seal(tracked &self, tracked first: &Seal, tracked second: &Seal)
        requires
            self.wf(),
            first.instance_id() == self.order_id(),
            second.instance_id() == self.order_id(),
            first.element().generation == second.element().generation,
        ensures first.element() == second.element(),
    {
        self.order.borrow().same_seal(first.element(), second.element(), first, second);
    }
}

} // verus!
