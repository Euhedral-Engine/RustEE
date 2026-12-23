// verus: proven
//! Nonblocking acquisition and release of a prefix of consumer claims.

#[cfg(verus_keep_ghost)]
use super::super::consumer_claim::claim_namespace;
use super::super::consumer_claim::{FlagRefused, FlagReleased};
use super::{Consumer, Multi, SlotStorage};
use std::mem::replace;
pub(in crate::queues) use trusted::singleton;
use trusted::{Claim, Progress, discard_claimed, forget_empty_claims, release_claim, retain_claim};
#[cfg(verus_keep_ghost)]
use trusted::{owner, start_clear};
use vstd::prelude::*;
use vstd::resource::Loc;

mod trusted;

verus! {

pub(crate) type ClaimAttempt<P> = (P, bool);
type Stores = Map<usize, FlagReleased>;
type ClaimMap<T, S> = Map<usize, Claim<T, S>>;
type ClaimAttempts<T, S> = (
    Ghost<Seq<ClaimAttempt<Consumer<T, Multi, S>>>>, Tracked<Option<FlagRefused>>,
);

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
struct Prefix<'a, T, S: SlotStorage<T>> {
    consumers: &'a [Consumer<T, Multi, S>],
    claimed: usize,
    _tokens: Tracked<ClaimMap<T, S>>,
}

impl<'a, T, S: SlotStorage<T>> Prefix<'a, T, S> {
    spec fn valid(&self) -> bool {
        prefix_matches(self.consumers@, self.claimed, self._tokens@)
    }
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

impl<T, S: SlotStorage<T>> ClearReceipt<T, S> {
    pub(in crate::queues) closed spec fn pending(&self, destination: ClearDestination) -> bool {
        self.destination == Some(destination)
    }

    /// Consume the right to record this call, retaining its evidence for the caller.
    pub(in crate::queues) proof fn record(tracked &mut self, destination: ClearDestination)
        requires old(self).pending(destination),
        ensures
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
        &&& released_for(self.stores, self.claims, observed.2)
        &&& if cleared {
            self.drained matches Some(done) && done.is_clearing()
                && done.expected() == consumers && done.completed() == consumers
        } else {
            &&& 0 < observed.0.len() <= consumers.len()
            &&& refusal_of(self.refused, consumers[observed.0.len() - 1])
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
}

impl<'a, T, S: SlotStorage<T>> ConsumerClaims<'a, T, S> {
    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        self.prefix is Some ==> self.prefix.unwrap().valid()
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
        &&& forall|i: usize| i < self.acquired_prefix().len() ==>
            self.prefix.unwrap()._tokens@[i].released_by(#[trigger] stores[i])
    }

    fn new(consumers: &'a [Consumer<T, Multi, S>]) -> (guard: Self)
        ensures guard.count() == Some(0), guard.consumers() == consumers@,
    {
        let tracked tokens = Map::tracked_empty();
        Self { prefix: Some(Prefix { consumers, claimed: 0, _tokens: Tracked(tokens) }) }
    }

    #[inline]
    #[allow(clippy::mem_replace_option_with_none, reason = "Verus specifies that replacement opens no invariants")]
    fn acquire(&mut self) -> ((attempts, refused): ClaimAttempts<T, S>)
        requires old(self).count() == Some(0),
        ensures
            final(self).count().is_some(),
            final(self).consumers() == old(self).consumers(),
            attempted_claims(final(self).consumers(), final(self).count().unwrap(), attempts@),
            final(self).count().unwrap() < final(self).consumers().len() ==> refusal_of(
                refused@, final(self).consumers()[final(self).count().unwrap() as int]),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let consumers = match &self.prefix {
            Some(prefix) => prefix.consumers,
            _empty => unreachable!("the claims guard is active"),
        };
        let len = consumers.len();
        let mut claimed = 0;
        let ghost mut attempts = Seq::<ClaimAttempt<Consumer<T, Multi, S>>>::empty();
        while claimed < len
            invariant
                self.valid(),
                self.count() == Some(claimed),
                self.consumers() == consumers@,
                consumers@ == old(self).consumers(),
                len == consumers@.len(),
                claimed == attempts.len() <= len,
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]) == (consumers@[i], true),
            decreases len - claimed,
        {
            let (acquired, Tracked(token), Tracked(refused)) = retain_claim(&consumers[claimed]);
            proof { attempts = attempts.push((consumers@[claimed as int], acquired)); }
            if !acquired {
                return (Ghost(attempts), Tracked(refused));
            }
            let _prefix = match replace(&mut self.prefix, None) {
                Some(prefix) => prefix,
                _empty => unreachable!("the claims guard is active"),
            };
            let tracked mut tokens = _prefix._tokens.get();
            proof {
                let tracked claim = token.tracked_unwrap();
                tokens.tracked_insert(claimed, claim);
            }
            claimed += 1;
            self.prefix = Some(Prefix { consumers, claimed, _tokens: Tracked(tokens) });
        }
        (Ghost(attempts), Tracked(None))
    }
}

impl<T, S: SlotStorage<T>> ConsumerClaims<'_, T, S> {
    #[inline]
    #[allow(clippy::mem_replace_option_with_none, reason = "Verus specifies that replacement opens no invariants")]
    fn release(&mut self) -> ((released, done, stores): ReleasedClaims<T, S>)
        ensures
            final(self).count().is_none(),
            released@ == old(self).acquired_prefix(),
            old(self).released_by(stores@),
            !done@.is_clearing(),
            done@.completed() == released@,
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let tracked mut stores = Stores::tracked_empty();
        let prefix = match replace(&mut self.prefix, None) {
            Some(prefix) => prefix,
            _empty => {
                let tracked done = Progress::start_release(Seq::empty());
                proof { assert(done.completed() =~= Seq::<Consumer<T, Multi, S>>::empty()); }
                return (Ghost(Seq::empty()), Tracked(done), Tracked(stores));
            },
        };
        let mut index = 0;
        let tracked mut tokens = prefix._tokens.get();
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
                forall|i: usize| i < index ==> claims[i].released_by(#[trigger] stores[i]),
                forall|i: usize| index <= i < prefix.claimed ==> (#[trigger] tokens[i]) == claims[i],
                forall|i: usize| tokens.dom().contains(i) == (index <= i < prefix.claimed),
                forall|i: usize| index <= i < prefix.claimed ==>
                    owner(#[trigger] tokens[i]) == prefix.consumers@[i as int],
            decreases prefix.claimed - index,
        {
            let tracked token = tokens.tracked_remove(index);
            let Tracked(receipt) = release_claim(&prefix.consumers[index], Tracked(token), Tracked(&mut released));
            proof { stores.tracked_insert(index, receipt); }
            proof { assert(released.completed() =~= expected.take(index as int + 1)); }
            index += 1;
        }
        proof { assert(released.completed() =~= expected); }
        (Ghost(released.completed()), Tracked(released), Tracked(stores))
    }

    #[inline]
    fn finish(mut self) -> ((released, done, stores): ReleasedClaims<T, S>)
        ensures
            released@ == self.acquired_prefix(),
            self.released_by(stores@),
            !done@.is_clearing(),
            done@.completed() == released@,
        opens_invariants [claim_namespace()]
        no_unwind
    {
        let (released, Tracked(done), stores) = self.release();
        forget_empty_claims(self);
        (released, Tracked(done), stores)
    }

}

type ReleasedClaims<T, S> = (Ghost<Seq<Consumer<T, Multi, S>>>, Tracked<Progress<Consumer<T, Multi, S>>>, Tracked<Stores>);
pub(in crate::queues) type ClearObservation<P> = (Seq<ClaimAttempt<P>>, Seq<P>, Seq<P>);
pub(in crate::queues) type ClearReceived<T, S> = (
    bool, Ghost<ClearObservation<Consumer<T, Multi, S>>>, Tracked<ClearReceipt<T, S>>,
);

/// Clears every consumer in turn, stopping at the first claim that is refused. The receipt
/// carries the finished drain of all of them, or the refusal that stopped it.
#[inline]
pub(in crate::queues) fn clear_all<T, S: SlotStorage<T>>(
    consumers: &[Consumer<T, Multi, S>], Ghost(destination): Ghost<Option<ClearDestination>>,
)
    -> ((cleared, observed, receipt): ClearReceived<T, S>)
    ensures
        destination matches Some(target) ==> receipt@.pending(target),
        clear_observed(consumers@, cleared, observed@),
        receipt@.backs_all(consumers@, cleared, observed@),
    opens_invariants any
{
    let mut claims = ConsumerClaims::new(consumers);
    let (Ghost(attempts), Tracked(refused)) = claims.acquire();
    proof { use_type_invariant(&claims); }
    let _prefix = claims.prefix.as_ref().expect("the claims guard is active");
    proof { assert(_prefix.valid()); }
    let ghost acquired = _prefix._tokens@;
    let count = _prefix.claimed;
    let len = consumers.len();
    if count != len {
        let (Ghost(released), Tracked(done), Tracked(stores)) = claims.finish();
        let tracked receipt = ClearReceipt { destination, stores, claims: acquired, drained: None, released: Some(done), refused };
        return (false, Ghost((attempts, Seq::empty(), released)), Tracked(receipt));
    }
    let tracked mut cleared = start_clear(consumers@, _prefix._tokens.borrow());
    let mut index = 0;
    while index < len
        invariant
            len == consumers@.len(),
            index <= len,
            cleared.expected() == consumers@,
            cleared.is_clearing(),
            cleared.completed() == consumers@.take(index as int),
            _prefix.valid(),
            _prefix.consumers == consumers,
            _prefix.claimed == len,
        decreases len - index,
    {
        let tracked token = _prefix._tokens.borrow().tracked_borrow(index);
        discard_claimed(&consumers[index], Tracked(token), Tracked(&mut cleared));
        proof { assert(cleared.completed() =~= consumers@.take(index as int + 1)); }
        index += 1;
    }
    proof { assert(cleared.completed() =~= consumers@); }
    let (Ghost(released), Tracked(_done), Tracked(stores)) = claims.finish();
    let ghost completed = cleared.completed();
    let tracked receipt = ClearReceipt { destination, stores, claims: acquired, drained: Some(cleared), released: None, refused: None };
    (true, Ghost((attempts, completed, released)), Tracked(receipt))
}

impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    #[inline]
    pub(crate) fn clear_single_evidence(&self) -> ((cleared, observed, receipt): ClearReceived<T, S>)
        ensures
            observed@.0 == seq![(*self, cleared)],
            cleared ==> observed@.1 == seq![*self] && observed@.2 == seq![*self],
            !cleared ==> observed@.1.len() == 0 && observed@.2.len() == 0,
            receipt@.backs(*self, cleared),
    {
        self.clear_single_for(Ghost(None))
    }

    #[inline]
    pub(in crate::queues) fn clear_single_for(&self, Ghost(destination): Ghost<Option<ClearDestination>>) -> ((cleared, observed, receipt): ClearReceived<T, S>)
        ensures
            destination matches Some(target) ==> receipt@.pending(target),
            observed@.0 == seq![(*self, cleared)],
            cleared ==> observed@.1 == seq![*self] && observed@.2 == seq![*self],
            !cleared ==> observed@.1.len() == 0 && observed@.2.len() == 0,
            receipt@.backs(*self, cleared),
    {
        let consumers = singleton(self);
        proof { assert(consumers@ =~= seq![*self]); }
        clear_all(consumers, Ghost(destination))
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Drains the available FIFO prefix under one consumer claim. An unpublished front item
    /// ends the drain and leaves later items queued.
    /// Returns false without draining if a consumer is active.
    #[verus_spec(cleared =>
        with -> evidence: (Ghost<ClearObservation<Self>>, Tracked<ClearReceipt<T, S>>)
        ensures
            evidence.0@.0 == seq![(*self, cleared)],
            cleared ==> evidence.0@.1 == seq![*self] && evidence.0@.2 == seq![*self],
            !cleared ==> evidence.0@.1.len() == 0 && evidence.0@.2.len() == 0,
            evidence.1@.backs(*self, cleared),
    )]
    #[inline]
    pub fn clear(&self) -> bool {
        let (cleared, _observed, _receipt) = self.clear_single_evidence();
        proof_with! { |= (_observed, _receipt) }
        cleared
    }
}
