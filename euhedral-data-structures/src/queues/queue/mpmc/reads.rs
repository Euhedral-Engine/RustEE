// verus: proven
//! Observations made at a queue's consumer position.

use super::{Consumer, Multi, SlotStorage};
use super::{MpOfferReceipt, Role};
use crate::queues::chunk::mp_consumer_window::MpVacancy;
use crate::queues::consumer_claim::FlagRefused;
use crate::queues::sp_access::verus::multi_producer::live::{clone_publication, visible_at};
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt};
use crate::queues::{
    MpDequeue, MpFillReceipt, MpLiveSession, SpscDequeue, SpscEmptyFront, SpscRollback,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use std::marker::PhantomData;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

/// Publication receipts indexed by the winning reservation position.
#[verifier::reject_recursive_types(T)]
pub tracked struct MpPublications<T> {
    pub(in crate::queues::queue) tracked entries: Map<int, PubReceipt<T>>,
}

impl<T> MpPublications<T> {
    pub proof fn empty() -> (tracked out: Self) {
        Self { entries: Map::tracked_empty() }
    }

    pub closed spec fn visible<C: Role, S: SlotStorage<T>>(
        &self, consumer: &Consumer<T, C, S>, pos: int, view: ThreadView,
    ) -> bool {
        visible_at(Some(&self.entries), consumer.arc().mp_live_shared().constant(), pos, view)
    }

    pub closed spec fn item(&self, pos: int) -> Option<T> {
        if self.entries.contains_key(pos) { Some(self.entries[pos].1@.3) } else { None }
    }

    /// A later view retains each release already visible in the earlier view.
    pub proof fn carry_visibility<C: Role, S: SlotStorage<T>>(
        &self, consumer: &Consumer<T, C, S>, pos: int, before: ThreadView, after: ThreadView,
    )
        requires after.contains(before),
        ensures self.visible(consumer, pos, before) ==> self.visible(consumer, pos, after),
    {
        if self.visible(consumer, pos, before) {
            ThreadView::contains_trans(after, before, self.entries[pos].1@.4);
        }
    }

    pub(in crate::queues::queue) proof fn expose_visibility<C: Role, S: SlotStorage<T>>(
        &self, consumer: &Consumer<T, C, S>, pos: int, view: ThreadView,
    )
        ensures
            self.item(pos) == if self.entries.contains_key(pos) { Some(self.entries[pos].1@.3) } else { None },
            self.visible(consumer, pos, view)
                == visible_at(Some(&self.entries), consumer.arc().mp_live_shared().constant(), pos, view),
    {}

    /// Retains a receipt from an offer, a projected fill item or an acquired read.
    pub proof fn include<C: Role, S: SlotStorage<T>>(
        tracked &mut self, tracked credit: vstd::invariant::OpenInvariantCredit,
        tracked consumer: &Consumer<T, C, S>,
        tracked offer: &MpOfferReceipt<T, S>, view: ThreadView,
    )
        requires offer.visible_to(consumer, view),
        ensures
            final(self).visible(consumer, offer.slot_position(), view),
            final(self).item(offer.slot_position()) == offer.item(),
            forall |pos: int| pos != offer.slot_position() ==> #[trigger] final(self).item(pos) == old(self).item(pos),
            forall |pos: int| #[trigger] old(self).visible(consumer, pos, view)
                ==> final(self).visible(consumer, pos, view),
        opens_invariants any
    {
        offer.expose_visible(consumer, view);
        consumer.bind_arc();
        let tracked proto = consumer.core.borrow_mp_protocol();
        let tracked pr = clone_publication(
            proto.shared.borrow(), credit, offer.pub_receipt.tracked_borrow(),
        );
        self.entries.tracked_insert(offer.slot_position(), pr);
    }

    /// A partition exposes its consumer by specification. Its live session
    /// supplies the authority to retain a copy of the observed publication.
    pub proof fn include_from_session<C: Role, S: SlotStorage<T>>(
        tracked &mut self, tracked credit: vstd::invariant::OpenInvariantCredit,
        tracked session: &MpLiveSession<T, S>, consumer: &Consumer<T, C, S>,
        tracked offer: &MpOfferReceipt<T, S>, view: ThreadView,
    )
        requires session.matches_consumer(consumer), offer.visible_to(consumer, view),
        ensures
            final(self).visible(consumer, offer.slot_position(), view),
            final(self).item(offer.slot_position()) == offer.item(),
            forall |pos: int| pos != offer.slot_position() ==> #[trigger] final(self).item(pos) == old(self).item(pos),
            forall |pos: int| #[trigger] old(self).visible(consumer, pos, view)
                ==> final(self).visible(consumer, pos, view),
        opens_invariants [session.namespace()]
    {
        offer.expose_visible(consumer, view);
        session.expose_consumer_publications(consumer);
        let tracked pr = clone_publication(
            session.shared.borrow(), credit, offer.pub_receipt.tracked_borrow(),
        );
        self.entries.tracked_insert(offer.slot_position(), pr);
    }

    /// Include a single published input. No later release in this fill is required.
    pub proof fn include_fill<C: Role, S: SlotStorage<T>>(
        tracked &mut self, tracked credit: vstd::invariant::OpenInvariantCredit,
        tracked session: &MpLiveSession<T, S>, tracked consumer: &Consumer<T, C, S>,
        tracked fill: &MpFillReceipt<T, S>, idx: int, item: T, view: ThreadView,
    )
        requires
            session.matches_consumer(consumer),
            session.published_fill_at(fill, idx, item),
            view.contains(fill.publication_at(idx)),
        ensures
            final(self).visible(consumer, fill.slot_position(idx), view),
            final(self).item(fill.slot_position(idx)) == Some(item),
            forall |pos: int| pos != fill.slot_position(idx) ==>
                #[trigger] final(self).item(pos) == old(self).item(pos),
            forall |pos: int| #[trigger] old(self).visible(consumer, pos, view)
                ==> final(self).visible(consumer, pos, view),
        opens_invariants any
    {
        session.expose_fill_publication(consumer, fill, idx, item, view);
        consumer.bind_arc();
        let tracked proto = consumer.core.borrow_mp_protocol();
        let tracked pr = clone_publication(
            proto.shared.borrow(), credit, fill.pub_receipts.tracked_borrow(idx),
        );
        self.entries.tracked_insert(fill.slot_position(idx), pr);
    }
}

/// One front observation. A refused attempt has no position. A successful claim
/// identifies the observed ticket and carries either its publication or its vacant read.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpRead<T, S: SlotStorage<T>> {
    pub(super) tracked refused: Option<FlagRefused>,
    pub(super) tracked vacant: Option<MpVacancy<T, S>>,
    pub(super) tracked published: Option<PubReceipt<T>>,
    pub(super) tracked sp_empty: Option<SpscEmptyFront>,
    pub(super) tracked sp_hit: Option<SpscRollback<T, S>>,
}

impl<T, S: SlotStorage<T>> MpRead<T, S> {
    pub(super) proof fn expose_stop<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, start: ThreadView, after: ThreadView,
    )
        requires
            self.issued_for(consumer, start, after),
            start.contains(before),
            self.item().is_none(),
        ensures self.stopped_during(consumer, before, after),
    {}

    /// A short batch can see a claimed consumer, or an unpublished slot.
    pub open spec fn stopped_during<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.item().is_none()
        &&& self.busy() == self.position().is_none()
        &&& self.busy() != self.unavailable()
        &&& exists |start: ThreadView| start.contains(before)
            && #[trigger] self.issued_for(consumer, start, after)
    }

    pub(in crate::queues) proof fn publication<'a, C: Role>(
        tracked &'a self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> (tracked publication: &'a PubReceipt<T>)
        requires self.issued_for(consumer, before, after), self.item().is_some(),
        ensures
            self.position() == Some(publication.1@.0),
            self.item() == Some(publication.1@.3),
            after.contains(publication.1@.4),
            observations::pub_issued(*publication, consumer.arc().mp_live_shared().constant().pub_log),
    {
        self.published.tracked_borrow()
    }

    /// A final vacancy also witnesses the stop for the entire sequence of drain passes.
    pub(in crate::queues) proof fn vacancy_during<C: Role>(
        &self, consumer: &Consumer<T, C, S>, start: ThreadView, before: ThreadView, after: ThreadView,
    )
        requires self.issued_for(consumer, before, after), self.unavailable(), before.contains(start),
        ensures self.issued_for(consumer, start, after),
    {
        ThreadView::contains_trans(self.vacant.unwrap().observed_from(), before, start);
    }

    /// A mutable read updates the cursor while keeping the same queue and role.
    pub proof fn same_consumer<C: Role>(
        &self, prior: &Consumer<T, C, S>, next: &Consumer<T, C, S>,
        before: ThreadView, after: ThreadView,
    )
        requires self.issued_for(prior, before, after), next.same_handle_as(prior),
        ensures self.issued_for(next, before, after),
    {
        next.bind_same_handle(prior);
    }

    /// The release acquired by a hit, even if the producer has discarded its receipt.
    pub closed spec fn published_view(&self) -> Option<ThreadView> {
        if let Some(entry) = self.published { Some(entry.1@.4) }
        else if let Some(hit) = self.sp_hit { Some(hit.published_view()) }
        else { None }
    }

    /// Carry an acquired release through another read or a batch on this queue.
    /// Both boundaries denote the release itself. No producer start is inferred.
    pub proof fn project<C: Role>(
        tracked &self, tracked credit: vstd::invariant::OpenInvariantCredit,
        tracked consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> (tracked front: MpOfferReceipt<T, S>)
        requires self.issued_for(consumer, before, after), self.item().is_some(),
        ensures
            front.visible_to(consumer, after),
            self.position() == Some(front.slot_position()),
            self.item() == front.item(),
            self.published_view() == Some(front.completed_at()),
            after.contains(front.completed_at()),
            front.started_at() == front.completed_at(),
        opens_invariants any
    {
        consumer.bind_arc();
        let tracked proto = consumer.core.borrow_mp_protocol();
        let tracked release = clone_publication(
            proto.shared.borrow(), credit, self.published.tracked_borrow(),
        );
        Self::project_release(consumer, after, release)
    }

    /// Give the next operation this read's publication, without borrowing the queue again.
    pub proof fn into_projection<C: Role>(
        tracked self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> (tracked front: MpOfferReceipt<T, S>)
        requires self.issued_for(consumer, before, after), self.item().is_some(),
        ensures
            front.visible_to(consumer, after),
            self.position() == Some(front.slot_position()),
            self.item() == front.item(),
            self.published_view() == Some(front.completed_at()),
            after.contains(front.completed_at()),
            front.started_at() == front.completed_at(),
    {
        Self::project_release(consumer, after, self.published.tracked_unwrap())
    }

    pub(in crate::queues) proof fn project_release<C: Role>(
        consumer: &Consumer<T, C, S>, after: ThreadView, tracked release: PubReceipt<T>,
    ) -> (tracked front: MpOfferReceipt<T, S>)
        requires
            consumer.arc().mp_attached(),
            observations::pub_issued(release, consumer.arc().mp_live_shared().constant().pub_log),
            after.contains(release.1@.4),
        ensures
            front.visible_to(consumer, after),
            front.slot_position() == release.1@.0,
            front.item() == Some(release.1@.3),
            front.completed_at() == release.1@.4,
            front.started_at() == front.completed_at(),
    {
        let tracked front = MpOfferReceipt {
            tail_word: consumer.arc().mp_live_shared().constant().words.tail(),
            start_view: release.1@.4,
            end_view: release.1@.4,
            position: release.1@.0,
            item: Some(release.1@.3),
            pub_receipt: Some(release),
            pos_tok: None,
            start_bound: None,
            end_read: None,
            refusal: None,
            _storage: PhantomData,
        };
        front.expose_projection(consumer, after);
        front
    }

    pub closed spec fn busy(&self) -> bool { self.refused.is_some() }

    pub closed spec fn unavailable(&self) -> bool { self.vacant.is_some() || self.sp_empty.is_some() }

    pub closed spec fn position(&self) -> Option<int> {
        if let Some(read) = self.vacant { Some(read.position()) }
        else if let Some(entry) = self.published { Some(entry.1@.0) }
        else if let Some(empty) = self.sp_empty { Some(empty.ticket()) }
        else if let Some(hit) = self.sp_hit { Some(hit.ticket()) }
        else { None }
    }

    pub closed spec fn item(&self) -> Option<T> {
        if let Some(entry) = self.published { Some(entry.1@.3) }
        else if let Some(hit) = self.sp_hit { Some(hit.item()) }
        else { None }
    }

    /// The busy case records the failed lock attempt. A claimed single-producer
    /// front instead carries its empty observation or its typed publication.
    pub closed spec fn spsc_issued_for<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        self.valid_spsc(consumer, before, after)
    }

    pub(super) open spec fn valid_spsc<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        let core = consumer.arc();
        &&& consumer.spsc_ready()
        &&& self.vacant.is_none() && self.published.is_none()
        &&& self.refused.is_some() as int + self.sp_empty.is_some() as int + self.sp_hit.is_some() as int == 1
        &&& (self.refused matches Some(r) ==> r.flag() == core.claim_flag()
            && r.cell() == core.claim_cell() && r.attempted(before, after))
        &&& (self.sp_empty matches Some(e) ==> e.registry() == consumer.spsc_registry()
            && e.observed_from().contains(before) && after.contains(e.observed_from()))
        &&& (self.sp_hit matches Some(hit) ==> hit.registry() == consumer.spsc_registry()
            && after.contains(hit.published_view()))
    }

    /// A single-producer outcome is distinct from an MP publication projection.
    pub open spec fn spsc_observed<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView, item: Option<T>,
    ) -> bool {
        &&& self.spsc_issued_for(consumer, before, after)
        &&& self.item() == item
        &&& self.busy() == self.position().is_none()
        &&& !(self.busy() && self.unavailable())
        &&& item.is_none() == (self.busy() || self.unavailable())
        &&& self.published_view().is_some() == item.is_some()
        &&& (self.published_view() matches Some(release) ==> after.contains(release))
    }

    pub proof fn spsc_empty<'a, C: Role>(
        tracked &'a self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> (tracked empty: &'a SpscEmptyFront)
        requires self.spsc_issued_for(consumer, before, after), self.unavailable(),
        ensures
            empty.registry() == consumer.spsc_registry(),
            self.position() == Some(empty.ticket()),
            empty.observed_from().contains(before),
            after.contains(empty.observed_from()),
    {
        self.sp_empty.tracked_borrow()
    }

    pub proof fn spsc_publication<'a, C: Role>(
        tracked &'a self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> (tracked hit: &'a SpscRollback<T, S>)
        requires self.spsc_issued_for(consumer, before, after), self.item().is_some(),
        ensures
            hit.registry() == consumer.spsc_registry(),
            self.position() == Some(hit.ticket()),
            self.item() == Some(hit.item()),
            self.published_view() == Some(hit.published_view()),
            after.contains(hit.published_view()),
    {
        self.sp_hit.tracked_borrow()
    }

    /// A final acquired observation is after the last delivered item. Shared
    /// consumers can retire intervening items while the lock is released.
    pub open spec fn after_deliveries<C: Role>(
        &self, consumer: &Consumer<T, C, S>, count: u64,
        sp: Map<int, SpscDequeue<T, S>>, mp: Map<int, MpDequeue<T, S>>,
    ) -> bool {
        count > 0 ==> (self.position() matches Some(pos) ==> {
            &&& (consumer.spsc_ready() ==> sp[count as int - 1].ticket() < pos)
            &&& (consumer.mp_ready() ==> mp[count as int - 1].position() < pos)
        })
    }

    /// A later batch may lose its consumer claim. If it got the claim, the
    /// actual vacant front was observed from a view including the initial view.
    pub open spec fn spsc_stopped_during<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.item().is_none()
        &&& self.busy() != self.unavailable()
        &&& self.busy() == self.position().is_none()
        &&& if self.busy() {
            exists |start: ThreadView| start.contains(before) && #[trigger] self.spsc_issued_for(consumer, start, after)
        } else {
            self.spsc_observed(consumer, before, after, None)
        }
    }

    pub(super) proof fn expose_spsc_busy<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, start: ThreadView, after: ThreadView,
    )
        requires
            self.spsc_issued_for(consumer, start, after),
            start.contains(before),
            self.busy(),
        ensures self.spsc_stopped_during(consumer, before, after),
    {}

    /// A failed claim observed a held flag. An empty read is an Acquire of
    /// the vacant word in the active generation at this logical head.
    pub closed spec fn issued_for<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        self.valid_observation(consumer, before, after)
    }

    pub(super) open spec fn valid_observation<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        let core = consumer.arc();
        let key = core.mp_live_shared().constant();
        &&& core.mp_attached()
        &&& self.sp_empty.is_none() && self.sp_hit.is_none()
        &&& self.refused.is_some() as int + self.vacant.is_some() as int + self.published.is_some() as int == 1
        &&& (self.refused matches Some(r) ==> r.flag() == core.claim_flag()
            && r.cell() == core.claim_cell() && r.attempted(before, after))
        &&& (self.vacant matches Some(read) ==> read.observed(key)
            && read.observed_from().contains(before) && after.contains(read.observed_at()))
        &&& (self.published matches Some(entry) ==> observations::pub_issued(entry, key.pub_log)
            && after.contains(entry.1@.4))
    }

    pub(in crate::queues) proof fn single<C: Role>(
        consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView, pos: int,
        tracked vacant: Option<MpVacancy<T, S>>, tracked published: Option<PubReceipt<T>>,
    ) -> (tracked read: Self)
        requires
            consumer.arc().mp_attached(),
            vacant.is_some() == published.is_none(),
            vacant matches Some(v) ==> v.observed(consumer.arc().mp_live_shared().constant())
                && v.position() == pos && v.observed_from().contains(before) && after.contains(v.observed_at()),
            published matches Some(pr) ==> observations::pub_issued(pr, consumer.arc().mp_live_shared().constant().pub_log)
                && pr.1@.0 == pos && after.contains(pr.1@.4),
        ensures
            read.issued_for(consumer, before, after), !read.busy(), read.position() == Some(pos),
            read.unavailable() == vacant.is_some(),
            read.published_view() == if let Some(pr) = published { Some(pr.1@.4) } else { None },
            read.item() == if let Some(pr) = published { Some(pr.1@.3) } else { None },
    {
        Self { refused: None, vacant, published, sp_empty: None, sp_hit: None }
    }


    pub(super) proof fn expose(
        &self, consumer: &Consumer<T, Multi, S>, before: ThreadView, after: ThreadView,
    )
        ensures
            self.valid_observation(consumer, before, after) ==> self.issued_for(consumer, before, after),
            self.valid_spsc(consumer, before, after) ==> self.spsc_observed(
                consumer, before, after, if let Some(hit) = self.sp_hit { Some(hit.item()) } else { None },
            ),
            self.published_view() == if let Some(entry) = self.published { Some(entry.1@.4) }
                else if let Some(hit) = self.sp_hit { Some(hit.published_view()) }
                else { None },
            self.unavailable() == (self.vacant.is_some() || self.sp_empty.is_some()),
            self.busy() == self.refused.is_some(),
            self.item() == if let Some(entry) = self.published { Some(entry.1@.3) }
                else if let Some(hit) = self.sp_hit { Some(hit.item()) }
                else { None },
            self.position() == if let Some(read) = self.vacant { Some(read.position()) }
                else if let Some(entry) = self.published { Some(entry.1@.0) }
                else if let Some(empty) = self.sp_empty { Some(empty.ticket()) }
                else if let Some(hit) = self.sp_hit { Some(hit.ticket()) }
                else { None },
    {}
}

} // verus!
