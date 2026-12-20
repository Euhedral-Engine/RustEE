// verus: proven
//! Nonblocking acquisition and release of a prefix of consumer claims.

use super::{Consumer, Multi, SlotStorage};
use std::mem::replace;
use trusted::{Claim, discard_claimed, release_claim, retain_claim, singleton};
#[cfg(verus_keep_ghost)]
use trusted::{Progress, start_clear};
use vstd::prelude::*;

mod trusted;

verus! {

pub(crate) type ClaimAttempt<P> = (P, bool);
type ClaimMap<T, S> = Map<usize, Claim<T, S>>;
type ClaimAttempts<T, S> = Ghost<Seq<ClaimAttempt<Consumer<T, Multi, S>>>>;
type AcquiredPrefix<'a, T, S> = (Prefix<'a, T, S>, ClaimAttempts<T, S>);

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
    &&& forall|i: usize| i < claimed ==> (#[trigger] tokens[i]).owner() == consumers[i as int]
}

pub open spec fn attempted_claims<P>(consumers: Seq<P>, count: usize, attempts: Seq<ClaimAttempt<P>>) -> bool {
    &&& count <= consumers.len()
    &&& attempts.len() == if count < consumers.len() { count as int + 1 } else { count as int }
    &&& forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]) == (consumers[i], i < count)
}

#[inline]
fn acquire<'a, T, S: SlotStorage<T>>(consumers: &'a [Consumer<T, Multi, S>])
    -> ((prefix, attempts): AcquiredPrefix<'a, T, S>)
    ensures prefix.valid(), prefix.consumers == consumers, attempted_claims(consumers@, prefix.claimed, attempts@),
    no_unwind
{
    let len = consumers.len();
    let mut next = 0;
    let tracked mut tokens = Map::tracked_empty();
    let ghost mut attempts = Seq::<ClaimAttempt<Consumer<T, Multi, S>>>::empty();
    while next < len
        invariant
            len == consumers@.len(),
            next == attempts.len() <= len,
            prefix_matches(consumers@, next, tokens),
            forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]) == (consumers@[i], true),
        decreases len - next,
    {
        let (acquired, Tracked(token)) = retain_claim(&consumers[next]);
        proof { attempts = attempts.push((consumers@[next as int], acquired)); }
        if !acquired {
            return (Prefix { consumers, claimed: next, _tokens: Tracked(tokens) }, Ghost(attempts));
        }
        proof {
            let tracked claim = token.tracked_unwrap();
            tokens.tracked_insert(next, claim);
        }
        next += 1;
    }
    (Prefix { consumers, claimed: next, _tokens: Tracked(tokens) }, Ghost(attempts))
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
}

impl<T, S: SlotStorage<T>> Drop for ConsumerClaims<'_, T, S> {
    #[inline]
    #[allow(clippy::mem_replace_option_with_none, reason = "Verus specifies that replacement opens no invariants")]
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let prefix = match replace(&mut self.prefix, None) {
            Some(prefix) => prefix,
            _empty => return,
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
                    (#[trigger] tokens[i]).owner() == prefix.consumers@[i as int],
            decreases prefix.claimed - index,
        {
            let tracked token = tokens.tracked_remove(index);
            release_claim(&prefix.consumers[index], Tracked(token), Tracked(&mut released));
            proof { assert(released.completed() =~= expected.take(index as int + 1)); }
            index += 1;
        }
        proof { assert(released.completed() =~= expected); }
    }
}

pub(in crate::queues) type ClearObservation<P> = (Seq<ClaimAttempt<P>>, Seq<P>);
type ClearResult<T, S> = (bool, Ghost<ClearObservation<Consumer<T, Multi, S>>>);

#[inline]
pub(in crate::queues) fn clear_all<T, S: SlotStorage<T>>(consumers: &[Consumer<T, Multi, S>])
    -> ((cleared, observed): ClearResult<T, S>)
    ensures
        cleared ==> attempted_claims(consumers@, consumers@.len() as usize, observed@.0),
        cleared ==> observed@.1 == consumers@,
        !cleared ==> observed@.1.len() == 0,
        !cleared ==> 0 < observed@.0.len() <= consumers@.len(),
        !cleared ==> attempted_claims(consumers@, (observed@.0.len() - 1) as usize, observed@.0),
{
    let (prefix, Ghost(attempts)) = acquire(consumers);
    let count = prefix.claimed;
    let claims = ConsumerClaims { prefix: Some(prefix) };
    let len = consumers.len();
    if count != len {
        return (false, Ghost((attempts, Seq::empty())));
    }
    proof { use_type_invariant(&claims); }
    let _prefix = claims.prefix.as_ref().expect("the claims guard is active");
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
    (true, Ghost((attempts, cleared.completed())))
}

impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Removes published elements, returning false without draining if a consumer is active.
    #[inline]
    pub fn clear(&self) -> bool {
        clear_all(singleton(self)).0
    }
}

} // verus!
