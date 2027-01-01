// verus: proven
//! A submitting thread trades one unit of capacity for one outstanding offer.

use super::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub open spec fn ticket(active: bool) -> Balance {
    if active { Balance { active: 1, free: 0 } }
    else { Balance { active: 0, free: 1 } }
}

pub open spec fn count(word: u64) -> nat { (word & MASK) as nat }

pub open spec fn held(word: u64) -> Balance {
    Balance { active: (MASK - count(word)) as nat, free: count(word) }
}

pub proof fn exchange(tracked bank: &mut Credit, tracked unit: Credit, word: u64, entering: bool)
    -> (tracked result: Credit)
    requires
        old(bank).loc() == unit.loc(), old(bank).value() == held(word),
        unit.value() == ticket(!entering),
        entering ==> word & CLOSED == 0,
    ensures
        final(bank).loc() == unit.loc(), result.loc() == unit.loc(),
        result.value() == ticket(entering),
        entering ==> count(word) < MASK && count((word + 1) as u64) == count(word) + 1
            && (word + 1) as u64 & CLOSED == 0 && final(bank).value() == held((word + 1) as u64),
        !entering ==> count(word) > 0 && word > 0 && count((word - 1) as u64) + 1 == count(word)
            && (word - 1) as u64 & CLOSED == word & CLOSED && final(bank).value() == held((word - 1) as u64),
{
    let tracked combined = bank.extract().join(unit);
    combined.validate();
    assert((word & MASK) <= MASK) by(bit_vector);
    if entering {
        assert(count(word) < MASK);
        assert(word & CLOSED == 0 && word & MASK < MASK ==> {
            &&& (word + 1) as u64 & MASK == (word & MASK) + 1
            &&& (word + 1) as u64 & CLOSED == 0
        }) by(bit_vector);
    } else {
        assert(count(word) > 0);
        assert(word & MASK > 0 ==> {
            &&& word > 0
            &&& ((word - 1) as u64 & MASK) + 1 == word & MASK
            &&& ((word - 1) as u64 & CLOSED) == (word & CLOSED)
        }) by(bit_vector);
    }
    let next = if entering { (word + 1) as u64 } else { (word - 1) as u64 };
    let tracked (rest, issued) = combined.split(held(next), ticket(entering));
    *bank = rest;
    issued
}

pub open spec fn chain(h: AtomicHistory<u64>, base: nat, tip: nat) -> bool {
    &&& base <= tip
    &&& h.is_max_timestamp(tip)
    &&& forall|t: nat| base <= t && #[trigger] h.get(t).is_some() ==>
        (t < tip ==> h.get(t + 1).is_some()) && h.thread_view(tip).contains(h.thread_view(t))
        && (h.value(t) & CLOSED != 0 ==> h.value(tip) & CLOSED != 0)
}

pub proof fn append(h: AtomicHistory<u64>, base: nat, tip: nat, source: nat, value: u64, msg: ThreadView)
    requires
        chain(h, base, tip), base <= source,
        h.get(source).is_some(), !h.contains_timestamp(source + 1),
        msg.contains(h.thread_view(source)),
        h.value(source) & CLOSED != 0 ==> value & CLOSED != 0,
    ensures source == tip, chain(h.insert(source + 1, value, msg), base, source + 1),
{
    let next = h.insert(source + 1, value, msg);
    if source < tip { assert(h.get(source + 1).is_some()); }
    assert forall|t: nat| #[trigger] next.contains_timestamp(t) implies t <= source + 1 by {
        if t != source + 1 { assert(h.contains_timestamp(t)); }
    }
    assert forall|t: nat| base <= t && #[trigger] next.get(t).is_some() implies
        (t < source + 1 ==> next.get(t + 1).is_some()) && next.thread_view(source + 1).contains(next.thread_view(t))
        && (next.value(t) & CLOSED != 0 ==> next.value(source + 1) & CLOSED != 0) by {
        if t != source + 1 {
            assert(h.get(t).is_some());
            assert(h.thread_view(tip).contains(h.thread_view(t)));
            if t < source { assert(h.get(t + 1).is_some()); }
        }
    }
}


impl Gate {
    pub open spec fn capacity(&self, credit: Credit, units: nat) -> bool {
        &&& credit.loc() == self.bank()
        &&& credit.value() == (Balance { active: 0, free: units })
    }

    /// Separate one submitter's right without duplicating the remaining capacity.
    pub proof fn split(&self, tracked capacity: Credit, units: nat)
        -> (tracked pair: (Credit, Credit))
        requires self.capacity(capacity, units), units > 0
        ensures self.token(pair.0, false), self.capacity(pair.1, (units - 1) as nat)
    {
        capacity.split(ticket(false), Balance { active: 0, free: (units - 1) as nat })
    }
}

} // verus!
