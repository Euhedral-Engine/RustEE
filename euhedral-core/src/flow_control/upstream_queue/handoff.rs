// verus: proven

use super::claim::Claim;
use super::handoff::new_registered_queue;
#[cfg(verus_keep_ghost)]
use super::handoff::{_VERUS_VERIFIED_new_registered_queue, WorkerOffer, can_publish};
use super::upstream_schedule::{ServiceCycle, release_serviced, take_bucket, take_shuffled};
use euhedral_data_structures::queues::{Consumer, Multi, Producer, Single};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{MpDequeue, MpLiveSession, TaggedSlot};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{MpOfferReceipt, MpscQueue};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::seq_lib::group_seq_properties;

verus! { broadcast use {group_seq_properties, group_multiset_axioms}; }

#[inline]
#[verus_spec(result =>
    with Tracked(session): Tracked<&MpLiveSession<T, TaggedSlot<T>>>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> dequeued: Tracked<Option<MpDequeue<T, TaggedSlot<T>>>>
    requires
        session.matches_consumer(old(consumer)),
        old(consumer).mp_attached_at(old(view)@),
    ensures
        session.matches_consumer(final(consumer)),
        final(consumer).mp_attached_at(final(view)@),
        final(view)@.contains(old(view)@),
        dequeued@.is_some() == result.is_some(),
        result matches Some(entry) ==> dequeued@ matches Some(receipt)
            && session.dequeued(&receipt) && receipt.item() == entry,
    opens_invariants any
)]
pub(super) fn poll<T>(consumer: &mut Consumer<T, Single>) -> Option<T> {
    proof_with! { Tracked(&mut *view), Tracked(None) => (_, _, Tracked(dequeued), _, _) }
    let result = consumer.poll();
    proof_decl! {
        session.bind_same_consumer(old(consumer), final(consumer));
        if let Some(receipt) = &dequeued {
            session.bind_dequeue(final(consumer), receipt);
        }
    }
    proof_with! { |= Tracked(dequeued) }
    result
}

verus! {

/// A handle and the productivity last observed by this worker.
pub(crate) struct QueueEntry<H> {
    pub(super) handle: H,
    pub(super) productive: bool,
}

#[verifier::reject_recursive_types(H)]
pub(super) struct Dequeued<H> {
    entry: QueueEntry<H>,
    #[cfg(verus_keep_ghost)]
    receipt: Tracked<MpDequeue<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>,
}

impl<H> Dequeued<H> {
    pub(super) closed spec fn observation(&self) -> MpDequeue<QueueEntry<H>, TaggedSlot<QueueEntry<H>>> {
        self.receipt@
    }

    pub(super) closed spec fn from_session(
        &self,
        session: &MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>,
    ) -> bool {
        &&& session.dequeued(&self.receipt@)
        &&& self.receipt@.item().handle == self.entry.handle
    }

    pub(super) closed spec fn payload(&self) -> QueueEntry<H> {
        self.entry
    }

    #[inline]
    pub(super) fn handle(&self) -> (handle: &H)
        ensures *handle == self.payload().handle,
    {
        &self.entry.handle
    }

    #[inline]
    pub(super) fn productive(&self) -> (productive: bool)
        ensures productive == self.payload().productive,
    {
        self.entry.productive
    }

    #[inline]
    pub(super) fn set_productive(&mut self, productive: bool)
        ensures
            final(self).payload().handle == old(self).payload().handle,
            final(self).payload().productive == productive,
            final(self).observation() == old(self).observation(),
            forall|session: &MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>|
                #[trigger] old(self).from_session(session) ==> final(self).from_session(session),
    {
        self.entry.productive = productive;
    }
}

#[verifier::reject_recursive_types(H)]
pub(super) struct AcquiredEntry<H> {
    entry: Dequeued<H>,
    claim: Claim,
}

impl<H> AcquiredEntry<H> {
    pub(super) closed spec fn entry(&self) -> Dequeued<H> {
        self.entry
    }

    pub(super) closed spec fn claim(&self) -> Claim {
        self.claim
    }

    #[inline]
    pub(super) fn productive(&self) -> (productive: bool)
        ensures productive == self.entry().payload().productive,
    {
        self.entry.productive()
    }

    #[inline]
    pub(super) fn set_productive(&mut self, productive: bool)
        ensures
            final(self).claim() == old(self).claim(),
            final(self).entry().payload().handle == old(self).entry().payload().handle,
            final(self).entry().observation() == old(self).entry().observation(),
            final(self).entry().payload().productive == productive,
            forall|session: &MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>|
                #[trigger] old(self).entry().from_session(session) ==> final(self).entry().from_session(session),
    {
        self.entry.set_productive(productive);
    }

    #[inline]
    pub(super) fn for_service(&mut self) -> (parts: (&mut Dequeued<H>, &mut Claim))
        ensures
            *parts.0 == old(self).entry(),
            *parts.1 == old(self).claim(),
    {
        (&mut self.entry, &mut self.claim)
    }

    #[inline]
    pub(super) fn into_parts(self) -> (parts: (Dequeued<H>, Claim))
        ensures parts.0 == self.entry(), parts.1 == self.claim(),
    {
        (self.entry, self.claim)
    }
}

#[inline]
pub(super) fn acquire_dequeued<H>(
    entry: Dequeued<H>,
    acquire: impl FnOnce(&H) -> Option<Claim>,
) -> (result: Result<AcquiredEntry<H>, Dequeued<H>>)
    requires acquire.requires((&entry.payload().handle,)),
    ensures
        match result {
            Ok(held) => held.entry() == entry
                && acquire.ensures((&entry.payload().handle,), Some(held.claim())),
            Err(returned) => returned == entry
                && acquire.ensures((&entry.payload().handle,), None),
        },
{
    match acquire(entry.handle()) {
        Some(claim) => Ok(AcquiredEntry { entry, claim }),
        None => Err(entry),
    }
}

#[verifier::reject_recursive_types(T)]
pub(super) struct UpstreamHandoff<T> {
    consumer: Consumer<QueueEntry<T>, Single>,
    producer: Producer<QueueEntry<T>, Multi>,
    #[allow(dead_code, reason = "erased queue custody")]
    #[cfg(verus_keep_ghost)]
    setup: Tracked<super::handoff::QueueStart<QueueEntry<T>>>,
}

impl<T> UpstreamHandoff<T> {
    pub(super) closed spec fn linked(&self) -> bool {
        let setup = self.setup@;
        &&& setup.0.matches_consumer(&self.consumer)
        &&& setup.0.matches_producer(&self.producer)
        &&& !setup.0.is_bounded()
        &&& setup.0.owns_budget(&setup.1)
        &&& setup.0.observer_ready(&setup.2, setup.4@)
        &&& self.consumer.mp_attached_at(setup.5@)
    }

    pub(super) closed spec fn session(&self) -> MpLiveSession<QueueEntry<T>, TaggedSlot<QueueEntry<T>>> {
        self.setup@.0
    }

    pub(super) closed spec fn budget(&self) -> nat {
        self.setup@.1.remaining()
    }
}

} // verus!

#[verus_verify]
impl<T> UpstreamHandoff<T> {
    #[verus_spec(out =>
        with Ghost(requested): Ghost<nat> -> shares: (Tracked<WorkerOffer<QueueEntry<T>>>, Ghost<nat>)
        requires MpscQueue::<QueueEntry<T>>::supported_pool_limit(pooled_chunks),
        ensures
            out.1.linked(),
            out.1.session().matches_producer(&out.0),
            can_publish(&out.0, shares.0@),
            shares.0@.0.same_session(&out.1.session()),
            shares.0@.1.remaining() + out.1.budget() == shares.1@,
            shares.1@ == super::handoff::initial_queue_budget(chunk_size),
            shares.0@.1.remaining() == if requested < shares.1@ { requested } else { shares.1@ },
        opens_invariants any
    )]
    pub(super) fn new(
        chunk_size: usize,
        pooled_chunks: usize,
    ) -> (Producer<QueueEntry<T>, Multi>, Self) {
        proof_decl! { let tracked setup; let tracked publisher; let ghost total; }
        let (producer, consumer) = {
            proof_with! { Ghost(requested) => (Tracked(setup), Tracked(publisher), Ghost(total)) }
            new_registered_queue(chunk_size, pooled_chunks)
        };
        let registration = producer.clone();
        proof_decl! {
            setup.0.bind_cloned_producer(&producer, &registration);
            publisher.0.bind_cloned_producer(&producer, &registration);
        }
        proof_with! { |= (Tracked(publisher), Ghost(total)) }
        (
            registration,
            Self {
                consumer,
                producer,
                #[cfg(verus_keep_ghost)]
                setup: verus_exec_expr! { Tracked(setup) },
            },
        )
    }

    #[inline]
    #[verus_spec(size =>
        requires old(self).linked(),
        ensures final(self).linked(), final(self).session() == old(self).session(),
            final(self).budget() == old(self).budget(), size < (1u64 << 63),
        opens_invariants any
    )]
    #[allow(
        clippy::let_and_return,
        reason = "the binding projects the native size from its erased proof receipt"
    )]
    pub(super) fn size_long(&mut self) -> u64 {
        proof_decl! { let tracked setup = self.setup.borrow_mut(); }
        proof_with! { Tracked(&mut setup.5), Tracked(None) => Ghost(_size) }
        let size = self.consumer.size_long();
        size
    }

    #[inline]
    #[verus_spec(result =>
        requires old(self).linked(),
        ensures
            final(self).linked(),
            final(self).session() == old(self).session(),
            final(self).budget() == old(self).budget(),
            result matches Some(item) ==> item.from_session(&final(self).session())
                && item.observation().item() == item.payload(),
        opens_invariants any
    )]
    #[allow(
        clippy::question_mark,
        reason = "Verus checks the branch that obtains the dequeue receipt"
    )]
    pub(super) fn poll(&mut self) -> Option<Dequeued<T>> {
        proof_decl! {
            let tracked setup = self.setup.borrow_mut();
        }
        proof_with! { Tracked(&setup.0), Tracked(&mut setup.5) => Tracked(dequeued) }
        let result = poll(&mut self.consumer);
        let Some(entry) = result else {
            return None;
        };
        proof_decl! { let tracked receipt = dequeued.tracked_unwrap(); }
        Some(Dequeued {
            entry,
            #[cfg(verus_keep_ghost)]
            receipt: verus_exec_expr! { Tracked(receipt) },
        })
    }

    #[inline]
    #[verus_spec(
        with -> receipt: Tracked<MpOfferReceipt<QueueEntry<T>, TaggedSlot<QueueEntry<T>>>>
        requires old(self).linked(), old(self).budget() >= 2,
            item.from_session(&old(self).session()),
        ensures
            final(self).linked(),
            final(self).session() == old(self).session(),
            final(self).budget() == old(self).budget() - 2,
            final(self).session().published_offer(&receipt@, item.payload()),
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the verified signature returns a tracked receipt"
    )]
    pub(super) fn offer(&mut self, item: Dequeued<T>) {
        proof_decl! {
            let tracked setup = self.setup.borrow_mut();
        }
        proof_with! {
            Tracked(&setup.0), Tracked(&setup.2), Tracked(&mut setup.1), Tracked(&mut setup.4)
                => Tracked(receipt)
        }
        let () = super::handoff::publish(&self.producer, item.entry);
        proof_with! { |= Tracked(receipt) }
        ()
    }
}

#[inline]
#[verus_spec(selected =>
    with Ghost(session): Ghost<MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>
    requires
        0 < old(entries)@.len() <= u64::MAX,
        forall|i: int| 0 <= i < old(entries)@.len() ==> #[trigger] old(entries)@[i].from_session(&session),
    ensures
        selected.from_session(&session),
        final(entries)@.to_multiset().insert(selected) =~= old(entries)@.to_multiset(),
        ({
            let index = (seed as int * old(entries)@.len()) / 0x1_0000_0000_0000_0000;
            &&& 0 <= index < old(entries)@.len()
            &&& selected == old(entries)@[index]
            &&& final(entries)@ ==
                old(entries)@.update(index, old(entries)@.last()).drop_last()
        }),
        final(entries)@.len() + 1 == old(entries)@.len(),
        forall|i: int| 0 <= i < final(entries)@.len() ==> #[trigger] final(entries)@[i].from_session(&session),
)]
pub(super) fn shuffle_dequeued<H>(entries: &mut Vec<Dequeued<H>>, seed: u64) -> Dequeued<H> {
    let selected = take_shuffled(entries, seed);
    proof_decl! {
        let ghost index = (seed as int * old(entries)@.len()) / 0x1_0000_0000_0000_0000;
        let ghost before = old(entries)@;
        let ghost swapped = before.update(index, before.last());
        assert(swapped == swapped.drop_last().push(before.last()));
        assert(swapped.to_multiset() =~= before.to_multiset().insert(before.last()).remove(selected));
        assert(before.to_multiset().count(selected) > 0);
        assert forall|item: Dequeued<H>|
            final(entries)@.to_multiset().insert(selected).count(item)
                == #[trigger] before.to_multiset().count(item) by {
            assert(swapped.to_multiset().count(item)
                == final(entries)@.to_multiset().insert(before.last()).count(item));
            assert(swapped.to_multiset().count(item)
                == before.to_multiset().insert(before.last()).remove(selected).count(item));
        }
        assert(final(entries)@.to_multiset().insert(selected) =~= before.to_multiset());
        assert forall|i: int| 0 <= i < final(entries)@.len()
            implies #[trigger] final(entries)@[i].from_session(&session) by {
            if i == index {
                assert(final(entries)@[i] == old(entries)@[old(entries)@.len() - 1]);
            } else {
                assert(final(entries)@[i] == old(entries)@[i]);
            }
        }
    }
    selected
}

#[inline]
#[verus_spec(requeue =>
    with Ghost(session): Ghost<MpLiveSession<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>
    requires
        entry.from_session(&session),
        (*old(pending)) matches Some(held) ==> held.from_session(&session),
        claim.is_some() ==> release.requires((&entry, claim.unwrap())),
    ensures
        claim.is_some() ==> release.ensures((&entry, claim.unwrap()), ()),
        (*final(pending)) matches Some(held) ==> held.from_session(&session),
        requeue matches Some(item) ==> item.from_session(&session),
        if !hold || (!stopped && *old(pending_stopped) && old(pending).is_some()) {
            &&& *final(pending) == *old(pending)
            &&& *final(pending_stopped) == *old(pending_stopped)
            &&& requeue == Some(entry)
        } else {
            &&& *final(pending) == Some(entry)
            &&& *final(pending_stopped) == stopped
            &&& requeue == *old(pending)
        },
)]
pub(super) fn finish_dequeued<H>(
    claim: Option<Claim>,
    release: impl FnOnce(&Dequeued<H>, Claim),
    pending: &mut Option<Dequeued<H>>,
    pending_stopped: &mut bool,
    entry: Dequeued<H>,
    hold: bool,
    stopped: bool,
) -> Option<Dequeued<H>> {
    release_serviced(
        claim,
        release,
        pending,
        pending_stopped,
        entry,
        hold,
        stopped,
    )
}

#[inline]
#[verus_verify]
#[verus_spec(
    with -> published: Ghost<Seq<Dequeued<H>>>,
        receipts: Ghost<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>
    requires
        old(queue).linked(),
        old(entries)@.len() <= u64::MAX,
        old(queue).budget() >= 2 * old(entries)@.len(),
        forall|hash: u64| #[trigger] mix.requires((hash,)),
        forall|i: int| 0 <= i < old(entries)@.len()
            ==> #[trigger] old(entries)@[i].from_session(&old(queue).session()),
    ensures
        final(queue).linked(),
        final(queue).session() == old(queue).session(),
        final(queue).budget() + 2 * old(entries)@.len() == old(queue).budget(),
        final(entries)@.len() == 0,
        published@.to_multiset() =~= old(entries)@.to_multiset(),
        published@.len() == old(entries)@.len(),
        receipts@.len() == published@.len(),
        forall|i: int| 0 <= i < published@.len() ==>
            #[trigger] final(queue).session().published_offer(&receipts@[i], published@[i].payload()),
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "the verified signature returns the publication trace"
)]
pub(super) fn flush_dequeued<H>(
    queue: &mut UpstreamHandoff<H>,
    entries: &mut Vec<Dequeued<H>>,
    seed: &mut u64,
    mix: impl Fn(u64) -> u64,
) {
    proof_decl! {
        let ghost mut trace = Seq::<Dequeued<H>>::empty();
        let ghost mut offers = Seq::<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            queue.linked(),
            queue.session() == old(queue).session(),
            entries@.len() <= old(entries)@.len(),
            queue.budget() >= 2 * entries@.len(),
            queue.budget() + 2 * trace.len() == old(queue).budget(),
            trace.len() + entries@.len() == old(entries)@.len(),
            offers.len() == trace.len(),
            forall|i: int| 0 <= i < trace.len() ==>
                #[trigger] queue.session().published_offer(&offers[i], trace[i].payload()),
            entries@.to_multiset().add(trace.to_multiset()) =~= old(entries)@.to_multiset(),
            forall|hash: u64| #[trigger] mix.requires((hash,)),
            forall|i: int| 0 <= i < entries@.len()
                ==> #[trigger] entries@[i].from_session(&queue.session()),
        decreases entries@.len()
    ))]
    while entries.len() > 1 {
        *seed = mix(seed.wrapping_add(1));
        proof_with! { Ghost(queue.session()) }
        let entry = shuffle_dequeued(entries, *seed);
        proof_decl! { let ghost item = entry; }
        proof_with! { => Tracked(receipt) }
        let () = queue.offer(entry);
        proof_decl! {
            trace = trace.push(item);
            offers = offers.push(receipt);
        }
    }
    proof_decl! { let ghost last = entries@; }
    if let Some(entry) = entries.pop() {
        proof_decl! {
            let ghost item = entry;
            assert(last == entries@.push(item));
        }
        proof_with! { => Tracked(receipt) }
        let () = queue.offer(entry);
        proof_decl! {
            trace = trace.push(item);
            offers = offers.push(receipt);
        }
    }
    proof_decl! {
        assert(entries@ == Seq::<Dequeued<H>>::empty());
        assert(entries@.to_multiset() == Seq::<Dequeued<H>>::empty().to_multiset());
        assert(trace.to_multiset() =~= old(entries)@.to_multiset());
    }
    proof_with! { |= (Ghost(trace), Ghost(offers)) }
    ()
}

#[inline]
#[verus_spec(result =>
    requires
        old(queue).linked(),
        (*old(pending)) matches Some(held) ==> held.from_session(&old(queue).session()),
    ensures
        final(queue).linked(),
        final(queue).session() == old(queue).session(),
        final(queue).budget() == old(queue).budget(),
        result matches Some(item) ==> item.from_session(&final(queue).session()),
        !pulling && old(pending).is_some() ==> result == *old(pending),
        *final(pending) == if pulling { *old(pending) } else { None },
    opens_invariants any
)]
pub(super) fn next_dequeued<H>(
    queue: &mut UpstreamHandoff<H>,
    pending: &mut Option<Dequeued<H>>,
    pulling: bool,
) -> Option<Dequeued<H>> {
    if !pulling {
        let preferred = pending.take();
        if preferred.is_some() {
            return preferred;
        }
    }
    queue.poll()
}

#[inline]
#[verus_spec(
    with -> published: Ghost<Seq<Dequeued<H>>>,
        receipts: Ghost<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>
    requires
        old(queue).linked(),
        old(entries)@.len() <= window,
        window > 0,
        old(queue).budget() >= 2 * old(entries)@.len(),
        entry.from_session(&old(queue).session()),
        forall|hash: u64| #[trigger] mix.requires((hash,)),
        forall|i: int| 0 <= i < old(entries)@.len()
            ==> #[trigger] old(entries)@[i].from_session(&old(queue).session()),
    ensures
        final(queue).linked(),
        final(queue).session() == old(queue).session(),
        final(queue).budget() + 2 * published@.len() == old(queue).budget(),
        if old(entries)@.len() == window {
            &&& published@.to_multiset() =~= old(entries)@.to_multiset()
            &&& published@.len() == old(entries)@.len()
            &&& final(entries)@ =~= seq![entry]
        } else {
            &&& published@.len() == 0
            &&& final(entries)@ == old(entries)@.push(entry)
        },
        receipts@.len() == published@.len(),
        forall|i: int| 0 <= i < published@.len() ==>
            #[trigger] final(queue).session().published_offer(&receipts@[i], published@[i].payload()),
        forall|i: int| 0 <= i < final(entries)@.len()
            ==> #[trigger] final(entries)@[i].from_session(&final(queue).session()),
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "the verified signature returns publication evidence"
)]
pub(super) fn buffer_dequeued<H>(
    queue: &mut UpstreamHandoff<H>,
    entries: &mut Vec<Dequeued<H>>,
    seed: &mut u64,
    window: usize,
    mix: impl Fn(u64) -> u64,
    entry: Dequeued<H>,
) {
    proof_decl! {
        let ghost mut trace = Seq::<Dequeued<H>>::empty();
        let ghost mut offers = Seq::<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>::empty();
    }
    if entries.len() == window {
        proof_with! { => (Ghost(flushed), Ghost(published_receipts)) }
        let () = flush_dequeued(queue, entries, seed, mix);
        proof_decl! {
            trace = flushed;
            offers = published_receipts;
            assert(entries@ == Seq::<Dequeued<H>>::empty());
            assert(queue.budget() + 2 * trace.len() == old(queue).budget());
        }
    }
    entries.push(entry);
    proof_with! { |= (Ghost(trace), Ghost(offers)) }
    ()
}

verus! {

#[verifier::reject_recursive_types(H)]
pub(super) enum Selection<H> {
    Empty,
    Flushed,
    Contended,
    Retired(Dequeued<H>),
    Acquired(AcquiredEntry<H>),
}

} // verus!

#[inline]
#[verus_spec(result =>
    with -> selected: Ghost<Option<Dequeued<H>>>, published: Ghost<Seq<Dequeued<H>>>,
        receipts: Ghost<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>
    requires
        old(queue).linked(),
        old(shuffle)@.len() <= window,
        window > 0,
        old(queue).budget() >= 2 * old(shuffle)@.len(),
        (*old(pending)) matches Some(entry) ==> entry.from_session(&old(queue).session()),
        forall|i: int| 0 <= i < old(shuffle)@.len()
            ==> #[trigger] old(shuffle)@[i].from_session(&old(queue).session()),
        forall|hash: u64| #[trigger] mix.requires((hash,)),
        forall|handle: &H| #[trigger] complete.requires((handle,)),
        forall|handle: &H| #[trigger] acquire.requires((handle,)),
    ensures
        final(queue).linked(),
        final(queue).session() == old(queue).session(),
        final(shuffle)@.len() <= window,
        *final(pending) == if pulling { *old(pending) } else { None },
        (*final(pending)) matches Some(entry) ==> entry.from_session(&final(queue).session()),
        forall|i: int| 0 <= i < final(shuffle)@.len()
            ==> #[trigger] final(shuffle)@[i].from_session(&final(queue).session()),
        receipts@.len() == published@.len(),
        final(queue).budget() + 2 * published@.len() == old(queue).budget(),
        !pulling && old(pending).is_some() ==> selected@ == *old(pending),
        selected@ matches Some(entry) ==> entry.from_session(&final(queue).session()),
        forall|i: int| 0 <= i < published@.len() ==>
            #[trigger] final(queue).session().published_offer(&receipts@[i], published@[i].payload()),
        match result {
            Selection::Empty => selected@.is_none() && published@.len() == 0 && old(shuffle)@.len() == 0 && final(shuffle)@.len() == 0,
            Selection::Flushed => selected@.is_none()
                && published@.len() == old(shuffle)@.len()
                && published@.to_multiset() =~= old(shuffle)@.to_multiset()
                && old(shuffle)@.len() > 0 && final(shuffle)@.len() == 0
                && final(queue).budget() + 2 * old(shuffle)@.len() == old(queue).budget(),
            Selection::Contended => selected@ matches Some(entry)
                && complete.ensures((&entry.payload().handle,), false)
                && acquire.ensures((&entry.payload().handle,), None)
                && if old(shuffle)@.len() == window {
                    &&& final(shuffle)@ =~= seq![entry]
                    &&& published@.len() == old(shuffle)@.len()
                    &&& published@.to_multiset() =~= old(shuffle)@.to_multiset()
                } else {
                    &&& final(shuffle)@ == old(shuffle)@.push(entry)
                    &&& published@.len() == 0
                },
            Selection::Retired(entry) => selected@ == Some(entry) && published@.len() == 0 && entry.from_session(&final(queue).session())
                && complete.ensures((&entry.payload().handle,), true)
                && final(shuffle)@ == old(shuffle)@,
            Selection::Acquired(acquired) => selected@ == Some(acquired.entry()) && published@.len() == 0 && acquired.entry().from_session(&final(queue).session())
                && complete.ensures((&acquired.entry().payload().handle,), false)
                && acquire.ensures((&acquired.entry().payload().handle,), Some(acquired.claim()))
                && final(shuffle)@ == old(shuffle)@,
        },
    opens_invariants any
)]
#[allow(
    clippy::too_many_arguments,
    reason = "loans the existing worker fields without moving their ownership"
)]
pub(super) fn select_for_service<H>(
    queue: &mut UpstreamHandoff<H>,
    pending: &mut Option<Dequeued<H>>,
    shuffle: &mut Vec<Dequeued<H>>,
    seed: &mut u64,
    window: usize,
    pulling: bool,
    mix: impl Fn(u64) -> u64,
    complete: impl Fn(&H) -> bool,
    acquire: impl Fn(&H) -> Option<Claim>,
) -> Selection<H> {
    proof_decl! {
        let ghost mut trace = Seq::<Dequeued<H>>::empty();
        let ghost mut offers = Seq::<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>::empty();
    }
    let selected_entry = next_dequeued(queue, pending, pulling);
    proof_decl! { let ghost selected = selected_entry; }
    let outcome = match selected_entry {
        None if shuffle.is_empty() => Selection::Empty,
        None => {
            proof_with! { => (Ghost(published), Ghost(receipts)) }
            let () = flush_dequeued(queue, shuffle, seed, mix);
            proof_decl! { trace = published; offers = receipts; }
            Selection::Flushed
        }
        Some(entry) if complete(entry.handle()) => Selection::Retired(entry),
        Some(entry) => match acquire_dequeued(entry, acquire) {
            Ok(acquired) => Selection::Acquired(acquired),
            Err(entry) => {
                proof_with! { => (Ghost(published), Ghost(receipts)) }
                let () = buffer_dequeued(queue, shuffle, seed, window, mix, entry);
                proof_decl! { trace = published; offers = receipts; }
                Selection::Contended
            }
        },
    };
    proof_with! { |= (Ghost(selected), Ghost(trace), Ghost(offers)) }
    outcome
}

#[inline]
#[verus_spec(
    with -> published: Ghost<Seq<Dequeued<H>>>,
        receipts: Ghost<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>
    requires
        old(queue).linked(),
        old(shuffle)@.len() <= window,
        window > 0,
        old(queue).budget() >= 2 * old(shuffle)@.len(),
        (*old(pending)) matches Some(entry) ==> entry.from_session(&old(queue).session()),
        acquired.entry().from_session(&old(queue).session()),
        forall|i: int| 0 <= i < old(shuffle)@.len()
            ==> #[trigger] old(shuffle)@[i].from_session(&old(queue).session()),
        forall|hash: u64| #[trigger] mix.requires((hash,)),
        release.requires((&acquired.entry(), acquired.claim())),
    ensures
        release.ensures((&acquired.entry(), acquired.claim()), ()),
        final(queue).linked(),
        receipts@.len() == published@.len(),
        final(queue).budget() + 2 * published@.len() == old(queue).budget(),
        forall|i: int| 0 <= i < published@.len() ==>
            #[trigger] final(queue).session().published_offer(&receipts@[i], published@[i].payload()),
        final(queue).session() == old(queue).session(),
        final(shuffle)@.len() <= window,
        (*final(pending)) matches Some(entry) ==> entry.from_session(&final(queue).session()),
        forall|i: int| 0 <= i < final(shuffle)@.len()
            ==> #[trigger] final(shuffle)@[i].from_session(&final(queue).session()),
        ({
            let keep = !stopped && *old(pending_stopped) && old(pending).is_some();
            let requeue = if !hold || keep { Some(acquired.entry()) } else { *old(pending) };
            &&& *final(pending) == if !hold || keep { *old(pending) } else { Some(acquired.entry()) }
            &&& *final(pending_stopped) == if !hold || keep { *old(pending_stopped) } else { stopped }
            &&& match requeue {
                None => final(shuffle)@ == old(shuffle)@ && final(queue).budget() == old(queue).budget(),
                Some(entry) => if old(shuffle)@.len() == window {
                    &&& final(shuffle)@ =~= seq![entry]
                    &&& published@.to_multiset() =~= old(shuffle)@.to_multiset()
                    &&& final(queue).budget() + 2 * old(shuffle)@.len() == old(queue).budget()
                } else {
                    &&& final(shuffle)@ == old(shuffle)@.push(entry)
                    &&& final(queue).budget() == old(queue).budget()
                },
            }
        }),
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "the native return erases publication evidence"
)]
#[allow(
    clippy::too_many_arguments,
    reason = "loans the existing worker fields without moving their ownership"
)]
pub(super) fn return_acquired<H>(
    queue: &mut UpstreamHandoff<H>,
    pending: &mut Option<Dequeued<H>>,
    pending_stopped: &mut bool,
    shuffle: &mut Vec<Dequeued<H>>,
    seed: &mut u64,
    window: usize,
    mix: impl Fn(u64) -> u64,
    acquired: AcquiredEntry<H>,
    hold: bool,
    stopped: bool,
    release: impl FnOnce(&Dequeued<H>, Claim),
) {
    let (entry, claim) = acquired.into_parts();
    proof_with! { Ghost(queue.session()) }
    let requeue = finish_dequeued(
        Some(claim),
        release,
        pending,
        pending_stopped,
        entry,
        hold,
        stopped,
    );
    proof_decl! {
        let ghost mut trace = Seq::<Dequeued<H>>::empty();
        let ghost mut offers = Seq::<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>::empty();
    }
    if let Some(entry) = requeue {
        proof_with! { => (Ghost(published), Ghost(receipts)) }
        let () = buffer_dequeued(queue, shuffle, seed, window, mix, entry);
        proof_decl! { trace = published; offers = receipts; }
    }
    proof_with! { |= (Ghost(trace), Ghost(offers)) }
    ()
}

verus! {

#[verifier::reject_recursive_types(H)]
pub(super) struct ServiceCustody<H> {
    pub(super) handles: UpstreamHandoff<H>,
    /// A pull may hold an entry for the next request.
    pub(super) pending: Option<Dequeued<H>>,
    pub(super) pending_stopped: bool,
    pub(super) shuffle: Vec<Dequeued<H>>,
    pub(super) shuffle_window: usize,
    pub(super) seed: u64,
    pub(super) nonproductive_count: u64,
}

pub(super) struct Observation {
    pub(super) pulled: u64,
    pub(super) productive: bool,
    pub(super) hold: bool,
    pub(super) stopped: bool,
}

#[verifier::reject_recursive_types(H)]
#[allow(dead_code, reason = "erased service disposition witness")]
pub(super) ghost struct ServiceReturn<H> {
    pub(super) prior: ServiceCustody<H>,
    pub(super) acquired: AcquiredEntry<H>,
    pub(super) entry: Dequeued<H>,
    pub(super) claim: Claim,
    pub(super) observation: Observation,
}


#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(Hooks)]
#[allow(dead_code, reason = "erased service-cycle trace")]
pub(super) ghost struct CycleRecord<H, Hooks> {
    pub(super) selection_hooks: Hooks,
    pub(super) release_hooks: Hooks,
    pub(super) before: ServiceCustody<H>,
    pub(super) after: ServiceCustody<H>,
    pub(super) selected: Option<Dequeued<H>>,
    pub(super) branch: Selection<H>,
    pub(super) returned: Option<ServiceReturn<H>>,
    pub(super) published: Seq<Dequeued<H>>,
}

impl<H, Hooks: ServiceHooks<H>> CycleRecord<H, Hooks> {
    pub(super) open spec fn authenticated(
        &self, receipts: Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>,
    ) -> bool {
        &&& receipts.len() == self.published.len()
        &&& forall|i: int| 0 <= i < self.published.len() ==>
            #[trigger] self.after.handles.session().published_offer(&receipts[i], self.published[i].payload())
    }


    pub(super) open spec fn selection_observed(&self) -> bool {
        match self.branch {
            Selection::Retired(entry) =>
                self.selection_hooks.completed_observation(&entry.payload().handle, true),
            Selection::Contended => self.selected matches Some(entry) &&
                self.selection_hooks.completed_observation(&entry.payload().handle, false)
                && self.selection_hooks.acquisition_observation(&entry.payload().handle, None),
            Selection::Acquired(held) =>
                self.selection_hooks.completed_observation(&held.entry().payload().handle, false)
                && self.selection_hooks.acquisition_observation(&held.entry().payload().handle, Some(held.claim())),
            _ => true,
        }
    }

    pub(super) open spec fn valid(&self, pulling: bool) -> bool {
        &&& !pulling && self.before.pending.is_some() ==> self.selected == self.before.pending
        &&& self.selection_observed()
        &&& self.after.nonproductive_count == match self.branch {
            Selection::Retired(entry) => removed_count(self.before.nonproductive_count, entry.payload().productive),
            Selection::Acquired(held) => reclassified(
                self.before.nonproductive_count, held.entry().payload().productive,
                self.returned.unwrap().observation.productive,
            ),
            _ => self.before.nonproductive_count,
        }
        &&& self.after.handles.session() == self.before.handles.session()
        &&& self.after.handles.budget() + 2 * self.published.len() == self.before.handles.budget()
        &&& if let Some(record) = self.returned {
            &&& self.branch == Selection::Acquired(record.acquired)
            &&& self.selected == Some(record.acquired.entry())
            &&& record.entry.payload().handle == record.acquired.entry().payload().handle
            &&& record.entry.observation() == record.acquired.entry().observation()
            &&& record.claim == record.acquired.claim()
            &&& record.entry.payload().productive == record.observation.productive
            &&& self.release_hooks.discharged(&record.entry.payload().handle, record.claim)
            &&& record.prior.pending == if pulling { self.before.pending } else { None }
            &&& record.prior.pending_stopped == self.before.pending_stopped
            &&& record.prior.shuffle@ == self.before.shuffle@
            &&& record.prior.shuffle_window == self.before.shuffle_window
            &&& record.prior.handles.budget() == self.before.handles.budget()
            &&& self.after.returned(&record.prior, record.entry, record.observation.hold,
                record.observation.stopped, self.published)
        } else {
            &&& self.after.pending == if pulling { self.before.pending } else { None }
            &&& match self.branch {
                Selection::Empty => self.selected.is_none() && self.published.len() == 0
                    && self.after.shuffle@ == self.before.shuffle@,
                Selection::Flushed => self.selected.is_none() && self.after.shuffle@.len() == 0
                    && self.published.to_multiset() =~= self.before.shuffle@.to_multiset(),
                Selection::Retired(entry) => self.selected == Some(entry)
                    && self.published.len() == 0 && self.after.shuffle@ == self.before.shuffle@,
                Selection::Contended => {
                    let entry = self.selected.unwrap();
                    &&& self.selected.is_some()
                    &&& if self.before.shuffle@.len() == self.before.shuffle_window {
                        &&& self.after.shuffle@ =~= seq![entry]
                        &&& self.published.to_multiset() =~= self.before.shuffle@.to_multiset()
                    } else {
                        &&& self.after.shuffle@ == self.before.shuffle@.push(entry)
                        &&& self.published.len() == 0
                    }
                },
                Selection::Acquired(_) => false,
            }
        }
    }
}


impl<H> ServiceCustody<H> {
    pub(super) open spec fn ready(&self) -> bool {
        &&& self.handles.linked()
        &&& self.shuffle_window > 0
        &&& self.shuffle@.len() <= self.shuffle_window
        &&& self.pending matches Some(entry) ==> entry.from_session(&self.handles.session())
        &&& forall|i: int| 0 <= i < self.shuffle@.len()
            ==> #[trigger] self.shuffle@[i].from_session(&self.handles.session())
    }

    pub(super) open spec fn returned(
        &self, prior: &Self, entry: Dequeued<H>, hold: bool, stopped: bool, published: Seq<Dequeued<H>>,
    ) -> bool {
        let keep = !stopped && prior.pending_stopped && prior.pending.is_some();
        let requeue = if !hold || keep { Some(entry) } else { prior.pending };
        &&& self.pending == if !hold || keep { prior.pending } else { Some(entry) }
        &&& self.pending_stopped == if !hold || keep { prior.pending_stopped } else { stopped }
        &&& match requeue {
            None => self.shuffle@ == prior.shuffle@ && self.handles.budget() == prior.handles.budget(),
            Some(item) => if prior.shuffle@.len() == prior.shuffle_window {
                &&& self.shuffle@ =~= seq![item]
                &&& published.to_multiset() =~= prior.shuffle@.to_multiset()
                &&& self.handles.budget() + 2 * prior.shuffle@.len() == prior.handles.budget()
            } else {
                &&& self.shuffle@ == prior.shuffle@.push(item)
                &&& self.handles.budget() == prior.handles.budget()
            },
        }
    }

}

pub(super) open spec fn removed_count(count: u64, productive: bool) -> u64 {
    if !productive && count > 0 { (count - 1) as u64 } else { count }
}

pub(super) open spec fn reclassified(count: u64, previous: bool, productive: bool) -> u64 {
    if previous && !productive { (count + 1) as u64 }
    else if !previous && productive && count > 0 { (count - 1) as u64 }
    else { count }
}

pub(super) closed spec fn totals<H, Hooks: ServiceHooks<H>>(trace: Seq<CycleRecord<H, Hooks>>) -> (int, int, int)
    decreases trace.len(),
{
    if trace.len() == 0 {
        (0, 0, 0)
    } else {
        let prior = totals(trace.drop_last());
        let step = trace.last();
        let pulled = if let Some(record) = step.returned { record.observation.pulled as int } else { 0 };
        (
            prior.0 + pulled,
            prior.1 + if step.branch is Acquired || step.branch is Contended { 1int } else { 0int },
            prior.2 + if step.branch is Contended { 1int } else { 0int },
        )
    }
}

pub(super) trait ServiceHooks<H> {
    spec fn completed_observation(&self, handle: &H, observed: bool) -> bool;

    fn complete(&self, handle: &H) -> (complete: bool)
        ensures self.completed_observation(handle, complete);

    spec fn acquisition_observation(&self, handle: &H, observed: Option<Claim>) -> bool;

    fn acquire(&self, handle: &H) -> (observed: Option<Claim>)
        ensures self.acquisition_observation(handle, observed);

    /// On normal return, the handle has discharged the acquired claim.
    spec fn discharged(&self, handle: &H, claim: Claim) -> bool;

    fn release(&self, entry: &Dequeued<H>, claim: Claim)
        ensures self.discharged(&entry.payload().handle, claim);


    /// The callback must honor demand and preserve the acquired claim on normal return.
    /// The native unwind guard may return the acquisition on unwind.
    fn observe(
        &mut self,
        custody: &mut ServiceCustody<H>,
        acquired: &mut Option<AcquiredEntry<H>>,
        demand: u64,
    ) -> (out: Observation)
        requires old(acquired).is_some(),
        ensures
            *final(custody) == *old(custody),
            *final(acquired) == *old(acquired),
            out.pulled <= demand;
}

} // verus!

#[verus_verify]
impl<H> ServiceCustody<H> {
    #[inline]
    #[verus_spec(out =>
        with -> returned: Ghost<Option<ServiceReturn<H>>>, chosen: Ghost<Option<Dequeued<H>>>,
            branch: Ghost<Selection<H>>, published: Ghost<Seq<Dequeued<H>>>,
            receipts: Ghost<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>
        requires
            old(self).ready(),
            old(self).handles.budget() >= 4 * old(self).shuffle_window,
            *old(attempts) < u64::MAX,
            *old(failed) < u64::MAX,
            old(self).nonproductive_count < u64::MAX,
            forall|hash: u64| #[trigger] mix.requires((hash,)),
        ensures
            final(self).ready(),
            final(self).handles.session() == old(self).handles.session(),
            final(self).shuffle_window == old(self).shuffle_window,
            *old(attempts) <= *final(attempts) <= *old(attempts) as int + 1,
            *old(failed) <= *final(failed) <= *old(failed) as int + 1,
            *final(attempts) as int - *old(attempts) as int
                == if out is Served || branch@ is Contended { 1int } else { 0int },
            *final(failed) as int - *old(failed) as int
                == if branch@ is Contended { 1int } else { 0int },
            final(self).nonproductive_count == match branch@ {
                Selection::Retired(entry) => removed_count(old(self).nonproductive_count, entry.payload().productive),
                Selection::Acquired(held) => reclassified(old(self).nonproductive_count,
                    held.entry().payload().productive, returned@.unwrap().observation.productive),
                _ => old(self).nonproductive_count,
            },
            branch@ matches Selection::Retired(entry) ==>
                old(hooks).completed_observation(&entry.payload().handle, true),
            branch@ is Contended ==> (chosen@ matches Some(entry)
                && old(hooks).completed_observation(&entry.payload().handle, false)
                && old(hooks).acquisition_observation(&entry.payload().handle, None)),
            branch@ matches Selection::Acquired(held) ==>
                old(hooks).completed_observation(&held.entry().payload().handle, false)
                && old(hooks).acquisition_observation(&held.entry().payload().handle, Some(held.claim())),
            final(self).nonproductive_count as int <= old(self).nonproductive_count as int
                + if out is Served { 1int } else { 0int },
            published@.len() as int + final(self).shuffle@.len() as int <= old(self).shuffle@.len() as int
                + (*final(attempts) as int - *old(attempts) as int),
            !pulling && old(self).pending.is_some() ==> chosen@ == old(self).pending,
            returned@.is_some() <==> out is Served,
            receipts@.len() == published@.len(),
            final(self).handles.budget() + 2 * published@.len() == old(self).handles.budget(),
            forall|i: int| 0 <= i < published@.len() ==>
                #[trigger] final(self).handles.session().published_offer(&receipts@[i], published@[i].payload()),
            if out is Served {
                *final(attempts) as int == *old(attempts) as int + 1 && *final(failed) == *old(failed)
            } else {
                &&& final(self).pending == if pulling { old(self).pending } else { None }
                &&& final(self).pending_stopped == old(self).pending_stopped
                &&& match branch@ {
                    Selection::Empty => out is Miss && chosen@.is_none() && published@.len() == 0
                        && final(self).shuffle@ == old(self).shuffle@,
                    Selection::Flushed => out is Retry && chosen@.is_none()
                        && final(self).shuffle@.len() == 0
                        && published@.to_multiset() =~= old(self).shuffle@.to_multiset(),
                    Selection::Retired(entry) => out is Retry && chosen@ == Some(entry)
                        && published@.len() == 0 && final(self).shuffle@ == old(self).shuffle@,
                    Selection::Contended => {
                        let entry = chosen@.unwrap();
                        &&& out is Miss
                        &&& chosen@.is_some()
                        && *final(attempts) as int == *old(attempts) as int + 1
                        && *final(failed) as int == *old(failed) as int + 1
                        && if old(self).shuffle@.len() == old(self).shuffle_window {
                            &&& final(self).shuffle@ =~= seq![entry]
                            &&& published@.to_multiset() =~= old(self).shuffle@.to_multiset()
                        } else {
                            &&& final(self).shuffle@ == old(self).shuffle@.push(entry)
                            &&& published@.len() == 0
                        }
                    },
                    Selection::Acquired(_) => false,
                }
            },
            out matches ServiceCycle::Served { remaining, pulled } ==> {
                let record = returned@.unwrap();
                &&& branch@ == Selection::Acquired(record.acquired)
                &&& chosen@ == Some(record.acquired.entry())
                &&& remaining as int + pulled as int <= limit as int
                &&& (limit > 0 && bucket > 0 ==> remaining < limit)
                &&& record.observation.pulled == pulled
                &&& record.entry.payload().productive == record.observation.productive
                &&& record.entry.payload().handle == record.acquired.entry().payload().handle
                &&& record.entry.observation() == record.acquired.entry().observation()
                &&& record.claim == record.acquired.claim()
                &&& final(hooks).discharged(&record.entry.payload().handle, record.claim)
                &&& record.entry.from_session(&final(self).handles.session())
                &&& record.prior.shuffle@ == old(self).shuffle@
                &&& record.prior.shuffle_window == old(self).shuffle_window
                &&& record.prior.handles.budget() == old(self).handles.budget()
                &&& record.prior.pending == if pulling { old(self).pending } else { None }
                &&& record.prior.pending_stopped == old(self).pending_stopped
                &&& final(self).returned(
                    &record.prior, record.entry, record.observation.hold, record.observation.stopped, published@,
                )
            },
        opens_invariants any
    )]
    #[allow(
        clippy::too_many_arguments,
        reason = "the worker owns the diagnostic totals across cycles"
    )]
    pub(super) fn service_cycle(
        &mut self,
        hooks: &mut impl ServiceHooks<H>,
        attempts: &mut u64,
        failed: &mut u64,
        bucket: u64,
        limit: u64,
        pulling: bool,
        mix: impl Fn(u64) -> u64 + Copy,
    ) -> ServiceCycle {
        let selecting = &*hooks;
        proof_with! { => (Ghost(selected), Ghost(selected_publications), Ghost(selected_receipts)) }
        let selection = select_for_service(
            &mut self.handles,
            &mut self.pending,
            &mut self.shuffle,
            &mut self.seed,
            self.shuffle_window,
            pulling,
            mix,
            verus_exec_expr! {
                |handle: &H| -> (done: bool)
                    ensures selecting.completed_observation(handle, done),
                { selecting.complete(handle) }
            },
            verus_exec_expr! {
                |handle: &H| -> (claim: Option<Claim>)
                    ensures selecting.acquisition_observation(handle, claim),
                { selecting.acquire(handle) }
            },
        );
        proof_decl! {
            let ghost branch = selection;
            let ghost mut returned = None;
            let ghost mut published = selected_publications;
            let ghost mut receipts = selected_receipts;
        }
        let outcome = match selection {
            Selection::Empty => ServiceCycle::Miss,
            Selection::Flushed => ServiceCycle::Retry,
            Selection::Retired(entry) => {
                if !entry.productive() {
                    self.nonproductive_count = self.nonproductive_count.saturating_sub(1);
                }
                ServiceCycle::Retry
            }
            Selection::Contended => {
                *attempts += 1;
                *failed += 1;
                ServiceCycle::Miss
            }
            Selection::Acquired(acquired) => {
                proof_decl! { let ghost original = acquired; }
                *attempts += 1;
                let (request, remaining) = take_bucket(limit, bucket);
                let mut acquired = Some(acquired);
                proof_decl! { let ghost prior_count = self.nonproductive_count; }
                let observation = hooks.observe(self, &mut acquired, request);
                proof_decl! { assert(self.nonproductive_count == prior_count); }
                let mut acquired =
                    acquired.expect("service retains the acquisition on normal return");
                self.nonproductive_count = super::upstream_schedule::reclassified_count(
                    self.nonproductive_count,
                    acquired.productive(),
                    observation.productive,
                );
                acquired.set_productive(observation.productive);
                proof_decl! {
                    returned = Some(ServiceReturn {
                        prior: *self,
                        acquired: original,
                        entry: acquired.entry(),
                        claim: acquired.claim(),
                        observation,
                    });
                }
                proof_decl! {
                    assert(self.ready());
                    assert(acquired.entry().from_session(&self.handles.session()));
                    assert(self.handles.budget() >= 2 * self.shuffle@.len());
                }
                let releaser = &*hooks;
                proof_with! { => (Ghost(returned_publications), Ghost(returned_receipts)) }
                let () = self.return_entry(
                    acquired,
                    observation.hold,
                    observation.stopped,
                    mix,
                    verus_exec_expr! {
                        |entry: &Dequeued<H>, claim: Claim|
                            ensures releaser.discharged(&entry.payload().handle, claim),
                        {
                            releaser.release(entry, claim)
                        }
                    },
                );
                proof_decl! {
                    published = returned_publications;
                    receipts = returned_receipts;
                    let ghost result = returned.unwrap();
                    assert(self.nonproductive_count as int <= old(self).nonproductive_count as int + 1);
                    assert(self.handles.budget() as int + 2 * published.len() as int == result.prior.handles.budget() as int);
                    assert(self.returned(&result.prior, result.entry, observation.hold, observation.stopped, published));
                    assert(published.len() as int + self.shuffle@.len() as int <= old(self).shuffle@.len() as int + 1);
                }
                ServiceCycle::Served {
                    remaining,
                    pulled: observation.pulled,
                }
            }
        };
        proof_with! { |= (Ghost(returned), Ghost(selected), Ghost(branch), Ghost(published), Ghost(receipts)) }
        outcome
    }

    #[inline]
    #[verus_spec(
        with -> published: Ghost<Seq<Dequeued<H>>>,
            receipts: Ghost<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>
        requires old(self).ready(), old(self).handles.budget() >= 2 * old(self).shuffle@.len(),
            acquired.entry().from_session(&old(self).handles.session()),
            forall|hash: u64| #[trigger] mix.requires((hash,)),
            release.requires((&acquired.entry(), acquired.claim())),
        ensures final(self).ready(),
            receipts@.len() == published@.len(),
            final(self).handles.budget() + 2 * published@.len() == old(self).handles.budget(),
            forall|i: int| 0 <= i < published@.len() ==>
                #[trigger] final(self).handles.session().published_offer(&receipts@[i], published@[i].payload()),
            final(self).handles.session() == old(self).handles.session(),
            final(self).shuffle_window == old(self).shuffle_window,
            final(self).returned(old(self), acquired.entry(), hold, stopped, published@),
            final(self).nonproductive_count == old(self).nonproductive_count,
            release.ensures((&acquired.entry(), acquired.claim()), ()) ,
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the native return erases publication evidence"
    )]
    pub(super) fn return_entry(
        &mut self,
        acquired: AcquiredEntry<H>,
        hold: bool,
        stopped: bool,
        mix: impl Fn(u64) -> u64,
        release: impl FnOnce(&Dequeued<H>, Claim),
    ) {
        proof_with! { => (Ghost(trace), Ghost(offers)) }
        let () = return_acquired(
            &mut self.handles,
            &mut self.pending,
            &mut self.pending_stopped,
            &mut self.shuffle,
            &mut self.seed,
            self.shuffle_window,
            mix,
            acquired,
            hold,
            stopped,
            release,
        );
        proof_with! { |= (Ghost(trace), Ghost(offers)) }
        ()
    }
    #[inline]
    #[verus_spec(out =>
        with -> prelude: Ghost<Option<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>,
            completion: Ghost<Option<bool>>,
            origin: Ghost<ServiceCustody<H>>, trace: Ghost<Seq<CycleRecord<H, Hooks>>>,
            offers: Ghost<Seq<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>>
        requires
            old(self).ready(),
            demand > 0, bucket > 0, handle_count > 0,
            (demand as int + 1) * (handle_count as int + 1) <= u64::MAX as int,
            old(self).nonproductive_count as int + demand as int <= u64::MAX as int,
            old(self).handles.budget() as int >= 4 * old(self).shuffle_window as int
                + 2 * ((demand as int + 1) * (handle_count as int + 1) + old(self).shuffle@.len() as int + 1),
            forall|hash: u64| #[trigger] mix.requires((hash,)),
        ensures
            final(self).ready(),
            origin@.handles.session() == old(self).handles.session(),
            origin@.shuffle@ == old(self).shuffle@,
            origin@.pending_stopped == old(self).pending_stopped,
            origin@.nonproductive_count == if completion@ == Some(true) {
                removed_count(old(self).nonproductive_count, old(self).pending.unwrap().payload().productive)
            } else { old(self).nonproductive_count },
            if pulling && !old(self).pending_stopped {
                &&& origin@.pending.is_none()
                &&& completion@.is_some() == old(self).pending.is_some()
                &&& completion@ matches Some(observed) ==> old(self).pending matches Some(entry)
                    && old(hooks).completed_observation(&entry.payload().handle, observed)
                &&& prelude@.is_some() <==> completion@ == Some(false)
            } else {
                &&& origin@.pending == old(self).pending
                &&& prelude@.is_none()
                &&& completion@.is_none()
            },
            prelude@ matches Some(receipt) ==> old(self).pending matches Some(entry)
                && origin@.handles.session().published_offer(&receipt, entry.payload()),
            origin@.handles.budget() + if prelude@.is_some() { 2nat } else { 0nat } == old(self).handles.budget(),
            trace@.len() == 0 ==> *final(self) == origin@ && *final(hooks) == *old(hooks),
            trace@.len() > 0 ==> trace@[0].before == origin@ && trace@.last().after == *final(self)
                && trace@[0].selection_hooks == *old(hooks) && trace@.last().release_hooks == *final(hooks),
            offers@.len() == trace@.len(),
            forall|i: int| 0 <= i < trace@.len() ==>
                #[trigger] trace@[i].valid(pulling) && trace@[i].authenticated(offers@[i]),
            forall|i: int| 0 < i < trace@.len() ==> (#[trigger] trace@[i]).before == trace@[i - 1].after
                && trace@[i].selection_hooks == trace@[i - 1].release_hooks,

            final(self).handles.session() == old(self).handles.session(),
            final(self).handles.budget() >= 2 * final(self).shuffle@.len(),
            totals(trace@) == (out.0 as int, out.1 as int, out.2 as int),
            out.0 <= demand,
            out.2 <= out.1,
        opens_invariants any
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[allow(
        clippy::collapsible_if,
        reason = "Verus checks the pending take without a let chain"
    )]
    pub(super) fn run<Hooks: ServiceHooks<H>>(
        &mut self,
        hooks: &mut Hooks,
        demand: u64,
        bucket: u64,
        handle_count: u64,
        pulling: bool,
        mix: impl Fn(u64) -> u64 + Copy,
    ) -> (u64, u64, u64) {
        proof_decl! {
            let ghost mut routed = None;
            let ghost mut completion_observed = None;
            let ghost mut trace = Seq::<CycleRecord<H, Hooks>>::empty();
            let ghost mut offers = Seq::<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>::empty();
        }
        if pulling && !self.pending_stopped {
            if let Some(entry) = self.pending.take() {
                let complete = hooks.complete(entry.handle());
                proof_decl! { completion_observed = Some(complete); }
                if complete {
                    if !entry.productive() {
                        self.nonproductive_count = self.nonproductive_count.saturating_sub(1);
                    }
                } else {
                    proof_with! { => Tracked(receipt) }
                    let () = self.handles.offer(entry);
                    proof_decl! { routed = Some(receipt); }
                }
            }
        }

        proof_decl! {
            let ghost origin = *self;
            let ghost cap = handle_count as int + 1;
            let ghost max_attempts = (demand as int + 1) * cap;
        }
        let mut attempts = 0;
        let mut failed = 0;
        let mut remaining = demand;
        let mut total = 0;
        let mut cycles = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ready(),
                origin.handles.session() == old(self).handles.session(),
                origin.shuffle@ == old(self).shuffle@,
            origin.pending_stopped == old(self).pending_stopped,
            origin.nonproductive_count == if completion_observed == Some(true) {
                removed_count(old(self).nonproductive_count, old(self).pending.unwrap().payload().productive)
            } else { old(self).nonproductive_count },
            if pulling && !old(self).pending_stopped {
                &&& origin.pending.is_none()
                &&& completion_observed.is_some() == old(self).pending.is_some()
                &&& completion_observed matches Some(observed) ==> old(self).pending matches Some(entry)
                    && old(hooks).completed_observation(&entry.payload().handle, observed)
                &&& routed.is_some() <==> completion_observed == Some(false)
            } else {
                &&& origin.pending == old(self).pending
                &&& routed.is_none()
                &&& completion_observed.is_none()
            },
            routed matches Some(receipt) ==> old(self).pending matches Some(entry)
                && origin.handles.session().published_offer(&receipt, entry.payload()),
            origin.handles.budget() + if routed.is_some() { 2nat } else { 0nat } == old(self).handles.budget(),
            trace.len() == 0 ==> *self == origin && *hooks == *old(hooks),
            trace.len() > 0 ==> trace[0].before == origin && trace.last().after == *self
                && trace[0].selection_hooks == *old(hooks) && trace.last().release_hooks == *hooks,
            offers.len() == trace.len(),
            forall|i: int| 0 <= i < trace.len() ==>
                #[trigger] trace[i].valid(pulling) && trace[i].authenticated(offers[i]),
            forall|i: int| 0 < i < trace.len() ==> (#[trigger] trace[i]).before == trace[i - 1].after
                && trace[i].selection_hooks == trace[i - 1].release_hooks,

                bucket > 0, cap > 0,
                cap == handle_count as int + 1,
                max_attempts == (demand as int + 1) * cap,
                max_attempts <= u64::MAX as int,
                old(self).nonproductive_count as int + demand as int <= u64::MAX as int,
                old(self).handles.budget() as int >= 4 * old(self).shuffle_window as int
                    + 2 * (max_attempts + old(self).shuffle@.len() as int + 1),
                self.handles.session() == old(self).handles.session(),
                self.shuffle_window == old(self).shuffle_window,
                total as int + remaining as int <= demand as int,
                cycles <= handle_count,
                totals(trace) == (total as int, attempts as int, failed as int),
                failed <= attempts,
                attempts as int <= (demand as int - remaining as int) * (handle_count as int + 1) + cycles as int,
                self.nonproductive_count as int <= old(self).nonproductive_count as int
                    + demand as int - remaining as int,
                self.handles.budget() as int + 2 * attempts as int
                    + 2 * old(self).shuffle@.len() as int + 2 >= old(self).handles.budget() as int
                    + 2 * self.shuffle@.len() as int,
                forall|hash: u64| #[trigger] mix.requires((hash,)),
        ))]
        while cycles < handle_count && remaining > 0 {
            proof_decl! {
                let ghost before = *self;
                let ghost selection_hooks = *hooks;
                let ghost prior_trace = trace;
                let ghost used = demand as int - remaining as int;
                assert(used * cap + (cycles as int) < (demand as int + 1) * cap) by (nonlinear_arith)
                    requires used < demand as int, (cycles as int) < cap, 0 < cap;
                assert((attempts as int) < max_attempts);
                assert(self.handles.budget() >= 4 * self.shuffle_window);
            }
            proof_with! { => (Ghost(returned), Ghost(selected), Ghost(branch), Ghost(published), Ghost(receipts)) }
            let outcome = self.service_cycle(
                hooks,
                &mut attempts,
                &mut failed,
                bucket,
                remaining,
                pulling,
                mix,
            );
            proof_decl! {
                let ghost step = CycleRecord {
                    before, after: *self, selection_hooks, release_hooks: *hooks,
                    selected, branch, returned, published,
                };
                assert(step.valid(pulling));
                assert(step.authenticated(receipts));
                trace = trace.push(step);
                assert(trace.drop_last() == prior_trace);
                assert(trace.last() == step);
                reveal_with_fuel(totals, 2);
                offers = offers.push(receipts);
            }
            match outcome {
                ServiceCycle::Retry => {}
                ServiceCycle::Miss => cycles += 1,
                ServiceCycle::Served {
                    remaining: left,
                    pulled,
                } => {
                    proof_decl! {
                        assert(used * cap + cycles as int + 1 <= (demand as int - left as int) * cap)
                            by (nonlinear_arith)
                            requires left < remaining, cap > 0, (cycles as int) < cap,
                                used == demand as int - remaining as int;
                    }
                    remaining = left;
                    total += pulled;
                    cycles = 0;
                }
            }
        }
        proof_decl! {
            assert((demand as int - remaining as int) * cap + cycles as int <= max_attempts)
                by (nonlinear_arith)
                requires remaining <= demand, (cycles as int) < cap, cap > 0,
                    max_attempts == (demand as int + 1) * cap;
            assert(attempts as int <= max_attempts);
        }
        proof_with! { |= (Ghost(routed), Ghost(completion_observed), Ghost(origin), Ghost(trace), Ghost(offers)) }
        (total, attempts, failed)
    }

    #[inline]
    #[verus_spec(
        with -> published: Ghost<Seq<Dequeued<H>>>,
            receipts: Ghost<Seq<MpOfferReceipt<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>>
        requires old(self).ready(), old(self).handles.budget() >= 2 * old(self).shuffle@.len(),
            forall|hash: u64| #[trigger] mix.requires((hash,)),
        ensures final(self).ready(),
            final(self).handles.session() == old(self).handles.session(),
            final(self).shuffle@.len() == 0,
            final(self).pending == old(self).pending,
            published@.to_multiset() =~= old(self).shuffle@.to_multiset(),
            receipts@.len() == published@.len(),
            forall|i: int| 0 <= i < published@.len() ==>
                #[trigger] final(self).handles.session().published_offer(&receipts@[i], published@[i].payload()),
        opens_invariants any
    )]
    #[allow(
        clippy::unused_unit,
        reason = "native execution erases the flush trace"
    )]
    pub(super) fn finish(&mut self, mix: impl Fn(u64) -> u64) {
        proof_with! { => (Ghost(trace), Ghost(offers)) }
        let () = flush_dequeued(&mut self.handles, &mut self.shuffle, &mut self.seed, mix);
        proof_with! { |= (Ghost(trace), Ghost(offers)) }
        ()
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/flow_control/upstream_queue/handoff.rs"]
mod tests;
