// verus: proven
//! Nonblocking acquisition and release of a prefix of consumer claims.

#[cfg(verus_keep_ghost)]
use super::super::consumer_claim::claim_namespace;
use super::super::consumer_claim::{Checkout, FlagRefused, FlagReleased, HeldClaim};
use super::{Consumer, Multi, SlotStorage};
use std::mem::replace;
pub(in crate::queues) use trusted::singleton;
use trusted::{Claim, Progress, discard_claimed, forget_empty_claims, release_claim, retain_claim};
#[cfg(verus_keep_ghost)]
use trusted::{owner, start_clear};
use vstd::prelude::*;
use vstd::resource::Loc;

use crate::queues::consumer_claim::McIdle;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::MpPublications;
use euhedral_weak_memory::thread_view::ViewSeen;

pub(in crate::queues) use trusted::{ClearPublications, Known, Reservation};
mod trusted;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
pub use trusted::ClearedPrefix;

verus! {

pub(crate) type ClaimAttempt<P> = (P, bool);
type Stores = Map<usize, FlagReleased>;
type Idles = Map<int, McIdle>;

pub(in crate::queues) open spec fn all_reserved<T, S: SlotStorage<T>>(
    consumers: Seq<Consumer<T, Multi, S>>, requests: Idles,
) -> bool {
    &&& (forall |i: int| #[trigger] requests.contains_key(i) <==> 0 <= i < consumers.len())
    &&& (forall |i: int| 0 <= i < consumers.len() ==>
        (#[trigger] consumers[i]).reserved_consumption(requests[i]))
}

pub(in crate::queues) open spec fn pass_at<'a>(passes: Option<&Map<int, &'a Checkout>>, i: int)
    -> Option<&'a Checkout> {
    match passes { Some(map) => map.get(i), None => None }
}

spec fn reservation(input: Option<Idles>, before: ViewSeen, i: int) -> Reservation {
    if input.is_some() { Some((input.unwrap()[i], before)) } else { None }
}

type Prefixes<T, S> = Map<usize, ClearedPrefix<T, S>>;
type Discards<T, S> = Tracked<(Progress<Consumer<T, Multi, S>>, Prefixes<T, S>)>;
type ClaimMap<T, S> = Map<usize, Claim<T, S>>;
type ClaimAttempts<T, S> = (
    Ghost<Seq<ClaimAttempt<Consumer<T, Multi, S>>>>, Tracked<Option<FlagRefused>>,
);

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
struct Prefix<'a, T, S: SlotStorage<T>> {
    consumers: &'a [Consumer<T, Multi, S>],
    claimed: usize,
}

spec fn prefix_matches<T, S: SlotStorage<T>>(
    consumers: Seq<Consumer<T, Multi, S>>,
    claimed: usize,
    tokens: ClaimMap<T, S>,
) -> bool {
    &&& claimed <= consumers.len()
    &&& forall|i: usize| tokens.dom().contains(i) == (i < claimed)
    &&& forall|i: usize| i < claimed ==> owner(#[trigger] tokens[i]) == consumers[i as int]
}

/// The refusal of the claim flag that belongs to the consumer's queue.
spec fn refusal_of<T, S: SlotStorage<T>>(refused: Option<FlagRefused>, consumer: Consumer<T, Multi, S>) -> bool {
    refused matches Some(refusal) && refusal.flag() == consumer.arc().claim_flag()
        && refusal.cell() == consumer.arc().claim_cell()
}

/// The destination history, event index and whether the call covers every partition.
pub(in crate::queues) type ClearDestination = (Loc, nat, bool);

/// A clear retains the release for each acquired claim, including a prefix on refusal.
#[allow(dead_code, reason = "only the proof reads the receipt")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct ClearReceipt<T, S: SlotStorage<T>> {
    ghost destination: Option<ClearDestination>,
    tracked drained: Option<Progress<Consumer<T, Multi, S>>>,
    tracked released: Option<Progress<Consumer<T, Multi, S>>>,
    tracked stores: Stores,
    tracked prefixes: Prefixes<T, S>,
    ghost claims: ClaimMap<T, S>,
    tracked refused: Option<FlagRefused>,
}

spec fn stores_for<T, S: SlotStorage<T>>(stores: Stores, consumers: Seq<Consumer<T, Multi, S>>) -> bool {
    &&& forall|i: usize| stores.dom().contains(i) == (i < consumers.len())
    &&& forall|i: usize| i < consumers.len() ==> {
        &&& (#[trigger] stores[i]).flag() == consumers[i as int].arc().claim_flag()
        &&& stores[i].cell() == consumers[i as int].arc().claim_cell()
    }
}

spec fn released_for<T, S: SlotStorage<T>>(
    stores: Stores, claims: ClaimMap<T, S>, consumers: Seq<Consumer<T, Multi, S>>,
) -> bool {
    &&& stores_for(stores, consumers)
    &&& forall|i: usize| i < consumers.len() ==> {
        &&& claims.dom().contains(i)
        &&& owner(claims[i]) == consumers[i as int]
        &&& claims[i].released_by(#[trigger] stores[i])
    }
}

spec fn returned_intact<T, S: SlotStorage<T>>(
    stores: Stores, claims: ClaimMap<T, S>, consumers: Seq<Consumer<T, Multi, S>>,
) -> bool {
    forall |i: usize| i < consumers.len() ==>
        claims[i].fresh() && claims[i].returned_by(#[trigger] stores[i])
}

spec fn ready_to_release<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>, prior: Claim<T, S>, token: Claim<T, S>,
    batch: ClearedPrefix<T, S>, known: Known<'_, T>,
) -> bool {
    &&& token.reserved() == prior.reserved()
    &&& (forall |later: ThreadView| #[trigger] token.covers(later) ==> later.contains(batch.after))
    &&& batch.stopped_before_unseen(consumer, known, batch.before)
}

spec fn discarded_for<T, S: SlotStorage<T>>(
    batches: Prefixes<T, S>, stores: Stores, claims: ClaimMap<T, S>, consumers: Seq<Consumer<T, Multi, S>>,
) -> bool {
    &&& (forall |i: usize| #[trigger] batches.contains_key(i) <==> i < consumers.len())
    &&& (forall |i: usize| i < consumers.len() ==> {
        let batch = #[trigger] batches[i];
        &&& batch.contiguous(&consumers[i as int])
        &&& claims[i].started(batch.start, batch.before)
        &&& batch.released(stores[i])
    })
}

impl<T, S: SlotStorage<T>> ClearReceipt<T, S> {
    /// An idle checkout pins the starting head. A clear returns it at the new head.
    /// When the caller carries an already visible publication at the stopping ticket,
    /// only the per-call item limit can end the drain there.
    pub open spec fn resumed(
        &self, consumer: &Consumer<T, Multi, S>, idle: McIdle, before: ThreadView,
        known: Option<&MpPublications<T>>, next: Option<(McIdle, ViewSeen)>,
    ) -> bool {
        next matches Some((out, seen)) && out.seen() == seen@
            && self.resumed_at(0, consumer, idle, before, known, out)
    }

    /// Each reservation follows only its own partition through acquisition and release.
    pub open spec fn resumed_at(
        &self, i: usize, consumer: &Consumer<T, Multi, S>, idle: McIdle, before: ThreadView,
        known: Option<&MpPublications<T>>, out: McIdle,
    ) -> bool {
        let b = self.batches()[i];
        &&& self.batches().contains_key(i)
        &&& b.start == idle.published()
        &&& b.before.contains(before)
        &&& (consumer.mp_ready() && b.count < u64::MAX && known.is_some()
            ==> !known.unwrap().visible(consumer, b.end, before))
        &&& consumer.reserved_consumption(out)
        &&& out.published() == b.end
        &&& out.seen().contains(b.after)
        &&& out.seen().contains(before)
    }

    /// One entry per completed discard. A failed attempt leaves this map empty.
    pub closed spec fn batches(&self) -> Map<usize, ClearedPrefix<T, S>> { self.prefixes }

    /// One entry per successful claim, even if a later claim failed.
    pub closed spec fn releases(&self) -> Map<usize, FlagReleased> { self.stores }

    pub closed spec fn release_queue(&self, i: usize) -> Loc { self.stores[i].flag() }

    pub closed spec fn release_view(&self, i: usize) -> ThreadView {
        self.stores[i].store().message_view
    }

    /// The published position held when the claim was acquired, before any discard.
    pub closed spec fn acquired_head(&self, i: usize) -> int { self.claims[i].acquired_head() }

    pub closed spec fn acquired_at(&self, i: usize) -> nat { self.stores[i].acquired() }

    pub closed spec fn refused_queue(&self) -> Option<Loc> {
        match self.refused {
            Some(r) => Some(r.flag()),
            None => None,
        }
    }

    /// The storage is borrowed so that each dequeue can be compared with its original offer.
    pub proof fn batch(tracked &self, i: usize) -> (tracked out: &ClearedPrefix<T, S>)
        requires self.batches().contains_key(i),
        ensures *out == self.batches()[i],
    {
        self.prefixes.tracked_borrow(i)
    }

    pub proof fn release(tracked &self, i: usize) -> (tracked out: &FlagReleased)
        requires self.releases().contains_key(i),
        ensures *out == self.releases()[i],
    {
        self.stores.tracked_borrow(i)
    }

    /// A successful call drains once per claim. A refused call releases its acquired
    /// claims without entering any drain.
    pub open spec fn outcome(
        &self, held: Seq<Consumer<T, Multi, S>>, refusal: Option<Loc>,
    ) -> bool {
        &&& self.refused_queue() == refusal
        &&& (forall |i: usize| #[trigger] self.releases().contains_key(i) <==> i < held.len())
        &&& (forall |i: usize| i < held.len() ==> {
            &&& self.release_queue(i) == (#[trigger] held[i as int]).queue_id()
            &&& self.acquired_at(i) < self.releases()[i].stamp()
        })
        &&& (forall |i: usize| refusal.is_some() && i < held.len() ==>
            ((#[trigger] self.releases()[i]).spsc_progress() matches Some(p) && p.0 == self.acquired_head(i)))
        &&& (forall |i: usize| #[trigger] self.batches().contains_key(i)
            <==> refusal.is_none() && i < held.len())
        &&& (forall |i: usize| self.batches().contains_key(i) ==> {
            let b = #[trigger] self.batches()[i];
            &&& b.contiguous(&held[i as int])
            &&& b.start == self.acquired_head(i)
            &&& self.release_view(i).contains(b.after)
            &&& self.releases()[i].spsc_progress() matches Some(p) && p.0 == b.end
        })
    }

    proof fn identify(&self, held: Seq<Consumer<T, Multi, S>>, refusal: Option<Loc>)
        requires
            self.refused_queue() == refusal,
            released_for(self.stores, self.claims, held),
            refusal.is_some() ==> returned_intact(self.stores, self.claims, held),
            discarded_for(
                self.prefixes, self.stores, self.claims, if refusal.is_some() { Seq::empty() } else { held },
            ),
        ensures self.outcome(held, refusal),
    {
        assert forall |i: usize| i < held.len() implies {
            &&& self.release_queue(i) == (#[trigger] held[i as int]).queue_id()
            &&& self.acquired_at(i) < self.releases()[i].stamp()
        } by {
            held[i as int].bind_arc();
            self.claims[i].release_stamp(self.stores[i]);
        };
        if refusal.is_some() {
            assert forall |i: usize| i < held.len() implies
                ((#[trigger] self.releases()[i]).spsc_progress() matches Some(p) && p.0 == self.acquired_head(i)) by {
                self.claims[i].unchanged_on_release(self.stores[i]);
            };
        }
    }

    /// Expose the evidence from one call to `Consumer::clear`.
    pub proof fn expose(&self, consumer: &Consumer<T, Multi, S>, cleared: bool)
        requires self.backs(*consumer, cleared),
        ensures
            cleared ==> self.outcome(seq![*consumer], None),
            !cleared ==> self.outcome(Seq::empty(), Some(consumer.queue_id())),
    {
        if cleared {
            self.identify(seq![*consumer], None);
        } else {
            consumer.bind_arc();
            self.identify(Seq::empty(), Some(consumer.queue_id()));
        }
    }

    /// Identify the refusing consumer by its position in the original claim order.
    pub proof fn expose_all(
        &self, consumers: Seq<Consumer<T, Multi, S>>, cleared: bool,
        observed: ClearObservation<Consumer<T, Multi, S>>,
    )
        requires self.backs_all(consumers, cleared, observed),
        ensures
            clear_observed(consumers, cleared, observed),
            cleared ==> self.outcome(consumers, None),
            !cleared ==> observed.2.len() < consumers.len()
                && self.outcome(observed.2, Some(consumers[observed.2.len() as int].queue_id())),
    {
        if cleared {
            self.identify(consumers, None);
        } else {
            let blocked = consumers[observed.0.len() - 1];
            blocked.bind_arc();
            assert(observed.1 =~= Seq::empty());
            self.identify(observed.2, Some(blocked.queue_id()));
        }
    }

    pub(in crate::queues) closed spec fn pending(&self, destination: ClearDestination) -> bool {
        self.destination == Some(destination)
    }

    /// Consume the right to record this call, retaining its evidence for the caller.
    pub(in crate::queues) proof fn record(tracked &mut self, destination: ClearDestination)
        requires old(self).pending(destination),
        ensures
            final(self).batches() == old(self).batches(),
            final(self).releases() == old(self).releases(),
            final(self).refused_queue() == old(self).refused_queue(),
            forall|target| !(#[trigger] final(self).pending(target)),
            forall|consumer, cleared| old(self).backs(consumer, cleared)
                ==> #[trigger] final(self).backs(consumer, cleared),
            forall|consumers, cleared, observed| old(self).backs_all(consumers, cleared, observed)
                ==> #[trigger] final(self).backs_all(consumers, cleared, observed),
    {
        self.destination = None;
    }

    /// Whether the receipt backs `cleared` as the result of clearing `consumer`.
    pub closed spec fn backs(&self, consumer: Consumer<T, Multi, S>, cleared: bool) -> bool {
        &&& discarded_for(self.prefixes, self.stores, self.claims, if cleared { seq![consumer] } else { Seq::empty() })
        &&& (cleared ==> self.refused.is_none())
        &&& released_for(self.stores, self.claims, if cleared { seq![consumer] } else { Seq::empty() })
        &&& if cleared {
            self.drained matches Some(done) && done.is_clearing()
                && done.expected() == seq![consumer] && done.completed() == seq![consumer]
        } else {
            refusal_of(self.refused, consumer)
        }
    }

    /// Whether the receipt backs `cleared` as the result of clearing every one of `consumers`
    /// in turn: the finished drain of all of them, or the refusal of the claim flag of the
    /// consumer the attempts stopped at together with the release of exactly the claims taken
    /// before it.
    pub closed spec fn backs_all(
        &self, consumers: Seq<Consumer<T, Multi, S>>, cleared: bool, observed: ClearObservation<Consumer<T, Multi, S>>,
    ) -> bool {
        &&& clear_observed(consumers, cleared, observed)
        &&& discarded_for(self.prefixes, self.stores, self.claims, observed.1)
        &&& (cleared ==> self.refused.is_none())
        &&& released_for(self.stores, self.claims, observed.2)
        &&& if cleared {
            self.drained matches Some(done) && done.is_clearing()
                && done.expected() == consumers && done.completed() == consumers
        } else {
            &&& 0 < observed.0.len() <= consumers.len()
            &&& refusal_of(self.refused, consumers[observed.0.len() - 1])
            &&& returned_intact(self.stores, self.claims, observed.2)
            &&& self.released matches Some(done) && !done.is_clearing()
                && done.completed() == consumers.take(observed.0.len() - 1)
        }
    }
}

/// What a clear of `consumers` reports: one claim attempt per consumer up to the first refusal,
/// and the consumers it drained and released when it cleared them all.
pub open spec fn clear_observed<P>(consumers: Seq<P>, cleared: bool, observed: ClearObservation<P>) -> bool {
    &&& cleared ==> attempted_claims(consumers, consumers.len() as usize, observed.0)
    &&& cleared ==> observed.1 == consumers && observed.2 == consumers
    &&& !cleared ==> observed.1.len() == 0
    &&& !cleared ==> observed.2 == consumers.take(observed.0.len() as int - 1)
    &&& !cleared ==> 0 < observed.0.len() <= consumers.len()
    &&& !cleared ==> attempted_claims(consumers, (observed.0.len() - 1) as usize, observed.0)
}

pub open spec fn attempted_claims<P>(consumers: Seq<P>, count: usize, attempts: Seq<ClaimAttempt<P>>) -> bool {
    &&& count <= consumers.len()
    &&& attempts.len() == if count < consumers.len() { count as int + 1 } else { count as int }
    &&& forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]) == (consumers[i], i < count)
}

/// Releases precisely the acquired prefix, including during unwinding.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
struct ConsumerClaims<'a, T, S: SlotStorage<T>> {
    prefix: Option<Prefix<'a, T, S>>,
    _tokens: Tracked<Option<ClaimMap<T, S>>>,
}

impl<'a, T, S: SlotStorage<T>> ConsumerClaims<'a, T, S> {
    closed spec fn valid(&self) -> bool {
        match (self.prefix, self._tokens@) {
            (Some(prefix), Some(tokens)) => prefix_matches(prefix.consumers@, prefix.claimed, tokens),
            (None, None) => true,
            _ => false,
        }
    }

    closed spec fn count(&self) -> Option<usize> {
        match self.prefix {
            Some(prefix) => Some(prefix.claimed),
            None => None,
        }
    }

    closed spec fn consumers(&self) -> Seq<Consumer<T, Multi, S>> {
        match self.prefix {
            Some(prefix) => prefix.consumers@,
            None => Seq::empty(),
        }
    }

    closed spec fn acquired_prefix(&self) -> Seq<Consumer<T, Multi, S>> {
        match self.count() {
            Some(count) => self.consumers().take(count as int),
            None => Seq::empty(),
        }
    }

    spec fn released_by(&self, stores: Stores) -> bool {
        &&& stores_for(stores, self.acquired_prefix())
        &&& match self._tokens@ {
            Some(tokens) => forall|i: usize| i < self.acquired_prefix().len() ==>
                tokens[i].released_by(#[trigger] stores[i]),
            None => true,
        }
    }

    spec fn returned_by(&self, stores: Stores) -> bool {
        &&& self.released_by(stores)
        &&& match self._tokens@ {
            Some(tokens) => forall|i: usize| i < self.acquired_prefix().len() ==>
                tokens[i].returned_by(#[trigger] stores[i]),
            None => true,
        }
    }

    spec fn renewed(&self, stores: Stores, next: Idles) -> bool {
        let n = self.acquired_prefix().len();
        &&& (forall |k: int| #[trigger] next.contains_key(k) ==> 0 <= k < n)
        &&& (forall |i: usize| i < n ==>
            self._tokens@.unwrap()[i].renewed(#[trigger] stores[i], next.get(i as int)))
    }

    fn new(consumers: &'a [Consumer<T, Multi, S>]) -> (guard: Self)
        ensures guard.valid(), guard.count() == Some(0), guard.consumers() == consumers@,
    {
        let tracked tokens = Some(Map::tracked_empty());
        Self { prefix: Some(Prefix { consumers, claimed: 0 }), _tokens: Tracked(tokens) }
    }

    #[inline]
    fn acquire(
        &mut self, Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>, Tracked(input): Tracked<Option<Idles>>,
        Tracked(before): Tracked<ViewSeen>, Tracked(peer): Tracked<HeldClaim<'_>>,
    ) -> ((attempts, refused): ClaimAttempts<T, S>)
        requires old(self).valid(), old(self).count() == Some(0),
            peer matches Some(other) ==> old(self).consumers().len() == 1
                && other.id() == old(self).consumers()[0].queue_id() && other@.1,
            input.is_none() ==> (forall |i: int| 0 <= i < old(self).consumers().len()
                ==> (#[trigger] old(self).consumers()[i]).permits_shared(pass_at(extra, i))),
            input matches Some(map) ==> all_reserved(old(self).consumers(), map),
        ensures
            peer.is_some() ==> final(self).count() == Some(0usize),
            final(self).valid(),
            final(self).count().is_some(),
            input.is_some() ==> final(self).count().unwrap() == final(self).consumers().len(),
            forall |i: usize| i < final(self).count().unwrap() ==>
                (#[trigger] final(self)._tokens@.unwrap()[i]).accepted(reservation(input, before, i as int))
                    && final(self)._tokens@.unwrap()[i].fresh(),
            final(self).consumers() == old(self).consumers(),
            attempted_claims(final(self).consumers(), final(self).count().unwrap(), attempts@),
            final(self).count().unwrap() < final(self).consumers().len() ==> refusal_of(
                refused@, final(self).consumers()[final(self).count().unwrap() as int]),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        let consumers = match &self.prefix {
            Some(prefix) => prefix.consumers,
            _empty => unreachable!("the claims guard is active"),
        };
        let len = consumers.len();
        let tracked mut waiting: Idles = if input.is_some() {
            input.tracked_unwrap()
        } else { Map::tracked_empty() };
        let mut claimed = 0;
        let ghost mut attempts = Seq::<ClaimAttempt<Consumer<T, Multi, S>>>::empty();
        while claimed < len
            invariant
                self.valid(),
                peer matches Some(other) ==> claimed == 0 && len == 1
                    && other.id() == consumers@[0].queue_id() && other@.1,
                self.count() == Some(claimed),
                self.consumers() == consumers@,
                consumers@ == old(self).consumers(),
                input.is_none() ==> (forall |i: int| 0 <= i < consumers@.len()
                    ==> (#[trigger] consumers@[i]).permits_shared(pass_at(extra, i))),
                input matches Some(map) ==> all_reserved(consumers@, map),
                forall |i: int| input.is_some() && claimed <= i < len ==>
                    #[trigger] waiting.contains_key(i) && waiting[i] == input.unwrap()[i],
                forall |i: usize| i < claimed ==>
                    (#[trigger] self._tokens@.unwrap()[i]).accepted(reservation(input, before, i as int))
                        && self._tokens@.unwrap()[i].fresh(),
                len == consumers@.len(),
                claimed == attempts.len() <= len,
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]) == (consumers@[i], true),
            decreases len - claimed,
        {
            let tracked request = if input.is_some() {
                Some((waiting.tracked_remove(claimed as int), before))
            } else { None };
            proof { assert(request == reservation(input, before, claimed as int)); }
            let tracked permit = if extra.is_some() {
                let tracked map = extra.tracked_unwrap();
                if map.contains_key(claimed as int) {
                    Some(*map.tracked_borrow(claimed as int))
                } else { None }
            } else { None };
            proof { assert(permit == pass_at(extra, claimed as int)); }
            let (acquired, Tracked(token), Tracked(refused)) = retain_claim(
                &consumers[claimed], Tracked(permit), Tracked(request), Tracked(peer),
            );
            proof { attempts = attempts.push((consumers@[claimed as int], acquired)); }
            if !acquired {
                return (Ghost(attempts), Tracked(refused));
            }
            proof {
                let tracked claim = token.tracked_unwrap();
                self._tokens.borrow_mut().tracked_borrow_mut().tracked_insert(claimed, claim);
            }
            claimed += 1;
            self.prefix = Some(Prefix { consumers, claimed });
        }
        (Ghost(attempts), Tracked(None))
    }
}

impl<T, S: SlotStorage<T>> ConsumerClaims<'_, T, S> {
    #[inline]
    #[allow(clippy::mem_replace_option_with_none, reason = "Verus specifies that replacement opens no invariants")]
    fn release(&mut self) -> ((released, done, stores, next): ReleasedClaims<T, S>)
        requires old(self).valid(),
        ensures
            final(self).valid(),
            final(self).count().is_none(),
            released@ == old(self).acquired_prefix(),
            old(self).returned_by(stores@),
            old(self).renewed(stores@, next@),
            !done@.is_clearing(),
            done@.completed() == released@,
        opens_invariants [claim_namespace()]
        no_unwind
    {
        let tracked mut stores = Stores::tracked_empty();
        let tracked mut next: Idles = Map::tracked_empty();
        let prefix = match replace(&mut self.prefix, None) {
            Some(prefix) => prefix,
            _empty => {
                let tracked done = Progress::start_release(Seq::empty());
                proof { assert(done.completed() =~= Seq::<Consumer<T, Multi, S>>::empty()); }
                return (Ghost(Seq::empty()), Tracked(done), Tracked(stores), Tracked(next));
            },
        };
        let mut index = 0;
        let tracked mut tokens = self._tokens.borrow_mut().tracked_take();
        let ghost claims = tokens;
        let ghost expected = prefix.consumers@.take(prefix.claimed as int);
        let tracked mut released = Progress::start_release(expected);
        while index < prefix.claimed
            invariant
                index <= prefix.claimed <= prefix.consumers@.len(),
                expected == prefix.consumers@.take(prefix.claimed as int),
                released.expected() == expected,
                !released.is_clearing(),
                released.completed() == expected.take(index as int),
                stores_for(stores, released.completed()),
                forall |k: int| #[trigger] next.contains_key(k) ==> 0 <= k < index,
                forall |i: usize| i < index ==> claims[i].renewed(#[trigger] stores[i], next.get(i as int)),
                forall|i: usize| i < index ==> claims[i].released_by(#[trigger] stores[i]),
                forall|i: usize| i < index ==> claims[i].returned_by(#[trigger] stores[i]),
                forall|i: usize| index <= i < prefix.claimed ==> (#[trigger] tokens[i]) == claims[i],
                forall|i: usize| tokens.dom().contains(i) == (index <= i < prefix.claimed),
                forall|i: usize| index <= i < prefix.claimed ==>
                    owner(#[trigger] tokens[i]) == prefix.consumers@[i as int],
                self.prefix.is_none(),
                self._tokens@.is_none(),
            decreases prefix.claimed - index,
        {
            let tracked token = tokens.tracked_remove(index);
            let Tracked(result) = release_claim(&prefix.consumers[index], Tracked(token), Tracked(&mut released));
            let tracked (receipt, response) = result;
            proof {
                stores.tracked_insert(index, receipt);
                if response.is_some() {
                    next.tracked_insert(index as int, response.tracked_unwrap());
                }
                assert(next.get(index as int) == response);
            }
            proof { assert(released.completed() =~= expected.take(index as int + 1)); }
            index += 1;
        }
        proof { assert(released.completed() =~= expected); }
        (Ghost(released.completed()), Tracked(released), Tracked(stores), Tracked(next))
    }

    #[inline]
    fn clear_claimed(&mut self, Tracked(known): Tracked<ClearPublications<'_, T>>) -> (cleared: Discards<T, S>)
        requires
            old(self).valid(),
            old(self).count() matches Some(n) && n == old(self).consumers().len(),
            forall |i: usize| i < old(self).consumers().len() ==>
                (#[trigger] old(self)._tokens@.unwrap()[i]).fresh(),
        ensures
            final(self).valid(),
            final(self).count() == old(self).count(),
            final(self).consumers() == old(self).consumers(),
            forall |stores: Stores| #[trigger] final(self).returned_by(stores)
                ==> old(self).released_by(stores) && discarded_for(
                    cleared@.1, stores, old(self)._tokens@.unwrap(), old(self).consumers(),
                ),
            forall |i: usize| i < old(self).consumers().len() ==>
                ready_to_release(&old(self).consumers()[i as int], old(self)._tokens@.unwrap()[i],
                    #[trigger] final(self)._tokens@.unwrap()[i], cleared@.1[i], known.get(i as int)),
            cleared@.0.is_clearing(),
            cleared@.0.expected() == old(self).consumers(),
            cleared@.0.completed() == old(self).consumers(),
        opens_invariants any
    {
        let consumers = match &self.prefix {
            Some(prefix) => prefix.consumers,
            _empty => unreachable!("the claims guard is active"),
        };
        let len = consumers.len();
        let ghost orig_tokens = self._tokens@.unwrap();
        let tracked mut prefixes: Prefixes<T, S> = Map::tracked_empty();
        let tracked mut cleared = start_clear(consumers@, self._tokens.borrow().tracked_borrow());
        let mut index = 0;
        while index < len
            invariant
                self.valid(),
                self.prefix matches Some(p) && p.consumers == consumers && p.claimed == len,
                self._tokens@.is_some(),
                len == consumers@.len(),
                index <= len,
                cleared.expected() == consumers@,
                cleared.is_clearing(),
                cleared.completed() == consumers@.take(index as int),
                forall |i: usize| i < len ==> orig_tokens.dom().contains(i),
                forall |i: usize| i < len ==> (#[trigger] orig_tokens[i]).fresh(),
                forall |i: usize| #[trigger] prefixes.contains_key(i) <==> i < index,
                forall |i: usize| index <= i < len ==> (#[trigger] self._tokens@.unwrap()[i]) == orig_tokens[i],
                forall |i: usize| i < index ==> {
                    let b = #[trigger] prefixes[i];
                    &&& b.contiguous(&consumers@[i as int])
                    &&& orig_tokens[i].started(b.start, b.before)
                },
                forall |i: usize| i < index ==>
                    ready_to_release(&consumers@[i as int], orig_tokens[i],
                        #[trigger] self._tokens@.unwrap()[i], prefixes[i], known.get(i as int)),
                forall |i: usize, r: FlagReleased| i < index
                    && #[trigger] self._tokens@.unwrap()[i].returned_by(r)
                    ==> orig_tokens[i].released_by(r) && prefixes[i].released(r),
            decreases len - index,
        {
            let tracked token = self._tokens.borrow_mut().tracked_borrow_mut().tracked_remove(index);
            let tracked visible = if known.contains_key(index as int) {
                Some(*known.tracked_borrow(index as int))
            } else { None };
            proof { assert(visible == known.get(index as int)); }
            let Tracked(result) = discard_claimed(
                &consumers[index], Tracked(token), Tracked(&mut cleared), Tracked(visible),
            );
            let tracked (next_token, batch) = result;
            proof {
                assert(token == orig_tokens[index]);
                assert(ready_to_release(&consumers@[index as int], token, next_token, batch, visible));
                prefixes.tracked_insert(index, batch);
                self._tokens.borrow_mut().tracked_borrow_mut().tracked_insert(index, next_token);
                assert(cleared.completed() =~= consumers@.take(index as int + 1));
            }
            index += 1;
        }
        proof {
            assert(cleared.completed() =~= consumers@);
            assert forall |stores: Stores| #[trigger] self.returned_by(stores)
                implies old(self).released_by(stores) && discarded_for(prefixes, stores, orig_tokens, consumers@) by {
                assert(self.acquired_prefix() == old(self).acquired_prefix());
                assert forall |i: usize| i < old(self).acquired_prefix().len() implies
                    old(self)._tokens@.unwrap()[i].released_by(#[trigger] stores[i]) by {
                    assert(self._tokens@.unwrap()[i].returned_by(stores[i]));
                };
                assert forall |i: usize| i < consumers@.len() implies {
                    let b = #[trigger] prefixes[i];
                    &&& b.contiguous(&consumers@[i as int])
                    &&& orig_tokens[i].started(b.start, b.before)
                    &&& b.released(stores[i])
                } by {
                    assert(self._tokens@.unwrap()[i].returned_by(stores[i]));
                };
            };
        }
        Tracked((cleared, prefixes))
    }

    #[inline]
    fn finish(mut self) -> ((released, done, stores, next): ReleasedClaims<T, S>)
        requires self.valid(),
        ensures
            released@ == self.acquired_prefix(),
            self.returned_by(stores@),
            self.renewed(stores@, next@),
            !done@.is_clearing(),
            done@.completed() == released@,
        opens_invariants [claim_namespace()]
        no_unwind
    {
        let (released, Tracked(done), stores, next) = self.release();
        forget_empty_claims(self);
        (released, Tracked(done), stores, next)
    }

}

type ReleasedClaims<T, S> = (
    Ghost<Seq<Consumer<T, Multi, S>>>, Tracked<Progress<Consumer<T, Multi, S>>>,
    Tracked<Stores>, Tracked<Idles>,
);
pub(in crate::queues) type ClearObservation<P> = (Seq<ClaimAttempt<P>>, Seq<P>, Seq<P>);
type ResumedClear<T, S> = (
    bool, Ghost<ClearObservation<Consumer<T, Multi, S>>>, Tracked<ClearReceipt<T, S>>, Tracked<Reservation>,
);
type ClearedSet<T, S> = (
    bool, Ghost<ClearObservation<Consumer<T, Multi, S>>>, Tracked<ClearReceipt<T, S>>, Tracked<Idles>,
);

/// Acquire every claim before the first discard. Shared access can lose any attempt.
/// With all reservations present each partition returns its own new idle position.
#[inline]
pub(in crate::queues) fn clear_all<T, S: SlotStorage<T>>(
    consumers: &[Consumer<T, Multi, S>], Ghost(destination): Ghost<Option<ClearDestination>>,
    Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>, Tracked(input): Tracked<Option<Idles>>,
    Tracked(before): Tracked<ViewSeen>, Tracked(known): Tracked<ClearPublications<'_, T>>,
    Tracked(peer): Tracked<HeldClaim<'_>>,
) -> ((cleared, observed, receipt, next): ClearedSet<T, S>)
    requires
        peer matches Some(other) ==> consumers@.len() == 1
            && other.id() == consumers@[0].queue_id() && other@.1,
        input.is_none() ==> (forall |i: int| 0 <= i < consumers@.len()
            ==> (#[trigger] consumers@[i]).permits_shared(pass_at(extra, i))),
        input matches Some(map) ==> all_reserved(consumers@, map),
    ensures
        peer.is_some() ==> !cleared,
        destination matches Some(target) ==> receipt@.pending(target),
        clear_observed(consumers@, cleared, observed@),
        receipt@.backs_all(consumers@, cleared, observed@),
        input.is_none() ==> next@.dom().is_empty(),
        input matches Some(map) ==> {
            &&& cleared
            &&& all_reserved(consumers@, next@)
            &&& forall |i: usize| i < consumers@.len() ==> #[trigger] receipt@.resumed_at(
                i, &consumers@[i as int], map[i as int], before@, known.get(i as int), next@[i as int],
            )
        },
    opens_invariants any
{
    let mut claims = ConsumerClaims::new(consumers);
    let (Ghost(attempts), Tracked(refused)) = claims.acquire(Tracked(extra), Tracked(input), Tracked(before), Tracked(peer));
    let ghost acquired = claims._tokens@.unwrap();
    let count = match &claims.prefix {
        Some(prefix) => prefix.claimed,
        _empty => unreachable!("the claims guard is active"),
    };
    let len = consumers.len();
    if count != len {
        let (Ghost(released), Tracked(done), Tracked(stores), _) = claims.finish();
        let tracked receipt = ClearReceipt {
            destination, stores, claims: acquired, drained: None, released: Some(done), refused,
            prefixes: Map::tracked_empty(),
        };
        return (false, Ghost((attempts, Seq::empty(), released)), Tracked(receipt), Tracked(Map::tracked_empty()));
    }
    let Tracked(result) = claims.clear_claimed(Tracked(known));
    let tracked (cleared, prefixes) = result;
    let ghost parked = claims._tokens@.unwrap();
    let (Ghost(released), Tracked(_done), Tracked(stores), Tracked(next)) = claims.finish();
    let ghost completed = cleared.completed();
    proof { assert(released =~= consumers@); }
    let tracked receipt = ClearReceipt {
        destination, stores, prefixes, claims: acquired, drained: Some(cleared), released: None, refused: None,
    };
    proof {
        assert forall |i: usize| i < consumers@.len() implies {
            &&& #[trigger] next.contains_key(i as int) == input.is_some()
            &&& (input matches Some(map) ==> receipt.resumed_at(
                i, &consumers@[i as int], map[i as int], before@, known.get(i as int), next[i as int],
            ))
        } by {
            let k = i as int;
            let request = reservation(input, before, k);
            assert(acquired[i].accepted(request));
            acquired[i].reservation_matches(request);
            assert(parked[i].renewed(stores[i], next.get(k)));
            assert(ready_to_release(&consumers@[k], acquired[i], parked[i], prefixes[i], known.get(k)));
            assert(parked[i].reserved() == acquired[i].reserved());
            if input.is_some() {
                let b = prefixes[i];
                assert(acquired[i].started(b.start, b.before));
                acquired[i].identify_start(request, b.start, b.before);
                b.carry_stop(&consumers@[k], known.get(k), before@);
                let returned = next[k].seen();
                assert(parked[i].covers(returned));
                assert(returned.contains(b.after));
                ThreadView::contains_trans(returned, b.after, b.before);
                ThreadView::contains_trans(returned, b.before, before@);
            }
        };
        assert forall |k: int| #[trigger] next.contains_key(k) <==>
            input.is_some() && 0 <= k < consumers@.len() by {
            if 0 <= k < consumers@.len() {
                assert(next.contains_key((k as usize) as int) == input.is_some());
            }
        };
        if input.is_some() {
            assert forall |k: int| 0 <= k < consumers@.len() implies
                (#[trigger] consumers@[k]).reserved_consumption(next[k]) by {
                assert(receipt.resumed_at(k as usize, &consumers@[k],
                    input.unwrap()[k], before@, known.get(k), next[k]));
            };
        } else {
            assert(next.dom() =~= Set::<int>::empty());
        }
    }
    (true, Ghost((attempts, completed, released)), Tracked(receipt), Tracked(next))
}

impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    #[inline]
    pub(in crate::queues) fn clear_single_for(
        &self, Ghost(destination): Ghost<Option<ClearDestination>>,
        Tracked(extra): Tracked<Option<&Checkout>>, Tracked(input): Tracked<Reservation>,
        Tracked(known): Tracked<Known<'_, T>>, Tracked(peer): Tracked<HeldClaim<'_>>,
    ) -> ((cleared, observed, receipt, next): ResumedClear<T, S>)
        requires
            peer matches Some(other) ==> other.id() == self.queue_id() && other@.1,
            input.is_none() ==> self.permits_shared(extra),
            input matches Some((idle, _)) ==> self.reserved_consumption(idle),
        ensures
            peer.is_some() ==> !cleared,
            destination matches Some(target) ==> receipt@.pending(target),
            observed@.0 == seq![(*self, cleared)],
            cleared ==> observed@.1 == seq![*self] && observed@.2 == seq![*self],
            !cleared ==> observed@.1.len() == 0 && observed@.2.len() == 0,
            receipt@.backs(*self, cleared),
            input.is_some() == next@.is_some(),
            input matches Some((idle, seen)) ==> cleared && receipt@.resumed(self, idle, seen@, known, next@),
    {
        let consumers = singleton(self);
        proof { assert(consumers@ =~= seq![*self]); }
        let tracked (requests, before) = if input.is_some() {
            let tracked (idle, seen) = input.tracked_unwrap();
            let tracked mut ids = Map::<int, McIdle>::tracked_empty();
            ids.tracked_insert(0, idle);
            (Some(ids), seen)
        } else { (None, ViewSeen::new()) };
        let tracked mut visible = Map::tracked_empty();
        proof { if known.is_some() { visible.tracked_insert(0int, known.tracked_unwrap()); } }
        let tracked mut passes = Map::tracked_empty();
        proof { if extra.is_some() { passes.tracked_insert(0int, extra.tracked_unwrap()); } }
        let (cleared, observed, receipt, Tracked(mut after)) = clear_all(
            consumers, Ghost(destination), Tracked(Some(&passes)), Tracked(requests), Tracked(before),
            Tracked(visible), Tracked(peer),
        );
        proof {
            assert(visible.get(0) == known);
            if requests.is_some() {
                assert(receipt@.resumed_at(0usize, &consumers@[0], requests.unwrap()[0],
                    before@, visible.get(0), after[0]));
            }
        }
        let tracked next = if after.contains_key(0) {
            let tracked idle = after.tracked_remove(0);
            let tracked seen = idle.borrow_view();
            Some((idle, seen))
        } else { None };
        (cleared, observed, receipt, Tracked(next))
    }


}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Drains the available FIFO prefix under one consumer claim. An unpublished front item
    /// ends the drain and leaves later items queued.
    /// Returns false without draining if a consumer is active.
    #[verus_spec(cleared =>
        with Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(input): Tracked<Option<(McIdle, ViewSeen)>>,
            Tracked(known): Tracked<Option<&MpPublications<T>>>,
            Tracked(peer): Tracked<HeldClaim<'_>>
            -> evidence: (
                Ghost<ClearObservation<Self>>, Tracked<ClearReceipt<T, S>>, Tracked<Option<(McIdle, ViewSeen)>>,
            )
        requires
            peer matches Some(other) ==> other.id() == self.queue_id() && other@.1,
            input.is_none() ==> self.permits_shared(extra),
            input matches Some((idle, _)) ==> self.reserved_consumption(idle),
        ensures
            peer.is_some() ==> !cleared,
            evidence.0@.0 == seq![(*self, cleared)],
            cleared ==> evidence.0@.1 == seq![*self] && evidence.0@.2 == seq![*self],
            !cleared ==> evidence.0@.1.len() == 0 && evidence.0@.2.len() == 0,
            evidence.1@.backs(*self, cleared),
            input.is_some() == evidence.2@.is_some(),
            input matches Some((idle, seen)) ==>
                cleared && evidence.1@.resumed(self, idle, seen@, known, evidence.2@),
    )]
    #[inline]
    pub fn clear(&self) -> bool {
        let (cleared, _observed, _receipt, _next) = verus_exec_expr! {
            self.clear_single_for(Ghost(None), Tracked(extra), Tracked(input), Tracked(known), Tracked(peer))
        };
        proof_with! { |= (_observed, _receipt, _next) }
        cleared
    }
}
