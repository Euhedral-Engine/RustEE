// verus: proven
//! Nonblocking acquisition and release of a prefix of consumer claims.

#[cfg(verus_keep_ghost)]
use super::super::consumer_claim::claim_namespace;
use super::super::partitioned::ClearPermit;
use super::{Consumer, Multi, SlotStorage};
use std::mem::replace;
pub(in crate::queues) use trusted::singleton;
use trusted::{Claim, discard_claimed, forget_empty_claims, release_claim, retain_claim};
#[cfg(verus_keep_ghost)]
use trusted::{Progress, owner, start_clear};
use vstd::prelude::*;

mod trusted;

verus! {

pub(crate) type ClaimAttempt<P> = (P, bool);
type ClaimMap<T, S> = Map<usize, Claim<T, S>>;
type ClaimAttempts<T, S> = Ghost<Seq<ClaimAttempt<Consumer<T, Multi, S>>>>;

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

    fn new(consumers: &'a [Consumer<T, Multi, S>]) -> (guard: Self)
        ensures guard.count() == Some(0), guard.consumers() == consumers@,
    {
        let tracked tokens = Map::tracked_empty();
        Self { prefix: Some(Prefix { consumers, claimed: 0, _tokens: Tracked(tokens) }) }
    }

    #[inline]
    #[allow(clippy::mem_replace_option_with_none, reason = "Verus specifies that replacement opens no invariants")]
    fn acquire(&mut self) -> (attempts: ClaimAttempts<T, S>)
        requires old(self).count() == Some(0),
        ensures
            final(self).count().is_some(),
            final(self).consumers() == old(self).consumers(),
            attempted_claims(final(self).consumers(), final(self).count().unwrap(), attempts@),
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
            let (acquired, Tracked(token)) = retain_claim(&consumers[claimed]);
            proof { attempts = attempts.push((consumers@[claimed as int], acquired)); }
            if !acquired {
                return Ghost(attempts);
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
        Ghost(attempts)
    }
}

impl<T, S: SlotStorage<T>> ConsumerClaims<'_, T, S> {
    #[inline]
    #[allow(clippy::mem_replace_option_with_none, reason = "Verus specifies that replacement opens no invariants")]
    fn release(&mut self) -> (released: Ghost<Seq<Consumer<T, Multi, S>>>)
        ensures
            final(self).count().is_none(),
            released@ == old(self).acquired_prefix(),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let prefix = match replace(&mut self.prefix, None) {
            Some(prefix) => prefix,
            _empty => return Ghost(Seq::empty()),
        };
        let mut index = 0;
        let tracked mut tokens = prefix._tokens.get();
        let ghost expected = prefix.consumers@.take(prefix.claimed as int);
        let tracked mut released = Progress::start_release(expected);
        while index < prefix.claimed
            invariant
                index <= prefix.claimed <= prefix.consumers@.len(),
                expected == prefix.consumers@.take(prefix.claimed as int),
                released.expected() == expected,
                !released.is_clearing(),
                released.completed() == expected.take(index as int),
                forall|i: usize| tokens.dom().contains(i) == (index <= i < prefix.claimed),
                forall|i: usize| index <= i < prefix.claimed ==>
                    owner(#[trigger] tokens[i]) == prefix.consumers@[i as int],
            decreases prefix.claimed - index,
        {
            let tracked token = tokens.tracked_remove(index);
            release_claim(&prefix.consumers[index], Tracked(token), Tracked(&mut released));
            proof { assert(released.completed() =~= expected.take(index as int + 1)); }
            index += 1;
        }
        proof { assert(released.completed() =~= expected); }
        Ghost(released.completed())
    }

    #[inline]
    fn finish(mut self) -> (released: Ghost<Seq<Consumer<T, Multi, S>>>)
        ensures released@ == self.acquired_prefix(),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        let released = self.release();
        forget_empty_claims(self);
        released
    }

}

pub(in crate::queues) type ClearObservation<P> = (Seq<ClaimAttempt<P>>, Seq<P>, Seq<P>);
type ClearResult<T, S> = (bool, Ghost<ClearObservation<Consumer<T, Multi, S>>>);

#[inline]
pub(in crate::queues) fn clear_all<T, S: SlotStorage<T>>(
    consumers: &[Consumer<T, Multi, S>],
    Tracked(permit): Tracked<ClearPermit<Consumer<T, Multi, S>>>,
)
    -> ((cleared, observed): ClearResult<T, S>)
    requires permit.consumers() == consumers@,
    ensures
        cleared ==> attempted_claims(consumers@, consumers@.len() as usize, observed@.0),
        cleared ==> observed@.1 == consumers@ && observed@.2 == consumers@,
        !cleared ==> observed@.1.len() == 0,
        !cleared ==> observed@.2 == consumers@.take(observed@.0.len() as int - 1),
        !cleared ==> 0 < observed@.0.len() <= consumers@.len(),
        !cleared ==> attempted_claims(consumers@, (observed@.0.len() - 1) as usize, observed@.0),
    opens_invariants any
{
    let mut claims = ConsumerClaims::new(consumers);
    let Ghost(attempts) = claims.acquire();
    proof { use_type_invariant(&claims); }
    let _prefix = claims.prefix.as_ref().expect("the claims guard is active");
    let count = _prefix.claimed;
    let len = consumers.len();
    if count != len {
        let Ghost(released) = claims.finish();
        return (false, Ghost((attempts, Seq::empty(), released)));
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
    let Ghost(released) = claims.finish();
    (true, Ghost((attempts, cleared.completed(), released)))
}

impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    #[inline]
    pub(crate) fn clear_single_observed(&self)
        -> ((cleared, observed): ClearResult<T, S>)
        ensures
            observed@.0 == seq![(*self, cleared)],
            cleared ==> observed@.1 == seq![*self] && observed@.2 == seq![*self],
            !cleared ==> observed@.1.len() == 0 && observed@.2.len() == 0,
    {
        let consumers = singleton(self);
        let tracked permit = ClearPermit::for_consumer(*self);
        clear_all(consumers, Tracked(permit))
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Drains the available FIFO prefix under one consumer claim. An unpublished front item
    /// ends the drain and leaves later items queued.
    /// Returns false without draining if a consumer is active.
    #[verus_spec(cleared =>
        with Tracked(permit): Tracked<ClearPermit<Self>> -> observed: Ghost<ClearObservation<Self>>
        requires permit.consumers() == seq![*self],
        ensures
            observed@.0 == seq![(*self, cleared)],
            cleared ==> observed@.1 == seq![*self] && observed@.2 == seq![*self],
            !cleared ==> observed@.1.len() == 0 && observed@.2.len() == 0,
    )]
    #[inline]
    pub fn clear(&self) -> bool {
        let (cleared, _observed) = self.clear_single_observed();
        proof_with! { |= _observed }
        cleared
    }
}
