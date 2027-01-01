// verus: proven
//! Relaxed samples govern only whether another blind poll is due.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::axiom_u128_leading_zeros;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::u128_leading_zeros;

verus! {

broadcast use group_view_history;

pub struct Pacing {
    not_before: PAtomicWeakU64,
    step: PAtomicWeakU32,
    polled: PAtomicWeakU64,
}

type History<T> = AtomicPointsTo<T>;
type Initial<T> = (History<T>, ViewSeen, Ghost<nat>);
type Start = (Initial<u64>, Initial<u64>, Initial<u32>);

pub open spec fn initial<T>(state: Initial<T>, value: T) -> bool {
    state.0.hist().is_singleton(state.2@, (value, state.1@))
}

impl Pacing {
    #[inline]
    pub fn new() -> ((pacing, state): (Self, Tracked<Start>))
        ensures pacing.matches(state@.0.0, state@.1.0, state@.2.0),
            initial(state@.0, 0u64), initial(state@.1, 0u64), initial(state@.2, 0u32),
    {
        let (not_before, Tracked(deadline), Tracked(d), Ghost(dt)) = PAtomicWeakU64::new(0);
        let (step, Tracked(level), Tracked(l), Ghost(lt)) = PAtomicWeakU32::new(0);
        let (polled, Tracked(events), Tracked(e), Ghost(et)) = PAtomicWeakU64::new(0);
        (Pacing { polled, not_before, step }, Tracked(((events, e, Ghost(et)), (deadline, d, Ghost(dt)), (level, l, Ghost(lt)))))
    }

    pub open spec fn matches(&self, e: History<u64>, d: History<u64>, l: History<u32>) -> bool {
        self.polled_history(e) && self.not_before_history(d) && self.step_history(l)
    }

    pub closed spec fn polled_history(&self, h: History<u64>) -> bool { self.polled.loc() == h.loc() }
    pub closed spec fn not_before_history(&self, h: History<u64>) -> bool { self.not_before.loc() == h.loc() }
    pub closed spec fn step_history(&self, h: History<u32>) -> bool { self.step.loc() == h.loc() }
}

#[inline]
pub fn valid(base: u128, max: u128) -> (ok: bool)
    ensures ok == (0 < base && base <= max),
{
    base != 0 && max != 0 && base <= max
}

pub open spec fn duration(base: u128, max: u128, step: u32) -> u128 {
    if step < u128_leading_zeros(base) && (base << step) < max { base << step } else { max }
}

pub open spec fn clamp(nanos: u128) -> u64 {
    if nanos > u64::MAX { u64::MAX } else { nanos as u64 }
}

#[inline]
pub fn nanos(value: u128) -> (out: u64)
    ensures out == clamp(value),
{
    if value > u64::MAX as u128 { u64::MAX } else { value as u64 }
}

#[inline]
pub fn window(base: u128, max: u128, step: u32) -> (out: (Option<u32>, u64))
    requires 0 < base <= max,
    ensures
        out.1 == clamp(duration(base, max, step)), out.1 <= clamp(max),
        out.0.is_some() == (duration(base, max, step) < max),
        out.0 matches Some(next) ==> next == step + 1 && next < 128,
{
    proof { axiom_u128_leading_zeros(base); }
    let window = if step < base.leading_zeros() { (base << step).min(max) } else { max };
    let advance = if window < max { Some(step + 1) } else { None };
    (advance, nanos(window))
}

#[inline]
pub fn deadline(now: u64, wait: u64) -> (until: u64)
    ensures until > 0, until as int == if now + wait + 1 > u64::MAX { u64::MAX as int } else { now + wait + 1 },
{
    now.saturating_add(wait).saturating_add(1)
}

#[inline]
pub fn ready(until: u64, now: u64) -> (due: bool)
    ensures due == (now + 1 >= until),
{
    now.saturating_add(1) >= until
}

} // verus!

#[verus_verify]
impl Pacing {
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(pt): Tracked<&History<u64>> -> load: Ghost<LoadData>
        requires self.polled_history(*pt),
        ensures load@.order == Ordering::Relaxed,
            load_relaxed(*pt, old(view)@, final(view)@, result, load@.timestamp, load@.message_view),
    )]
    pub fn polled(&self) -> u64 {
        let (value, _load) =
            verus_exec_expr! { self.polled.load(Ordering::Relaxed, Tracked(view), Tracked(pt)) };
        proof_with! { |= _load }
        value
    }

    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(pt): Tracked<&mut History<u64>> -> write: Ghost<StoreData>
        requires self.polled_history(*old(pt)),
        ensures self.polled_history(*final(pt)), write@.order == Ordering::Relaxed,
            store_relaxed(*old(pt), *final(pt), old(view)@, final(view)@, events, write@.timestamp, write@.message_view),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof receipt is paired with the unit result"
    )]
    pub fn record(&self, events: u64) {
        let _write = verus_exec_expr! { self.polled.store(events, Ordering::Relaxed, Tracked(view), Tracked(pt)) };
        proof_with! { |= _write }
        ()
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(pt): Tracked<&History<u64>> -> load: Ghost<LoadData>
        requires self.not_before_history(*pt),
        ensures load@.order == Ordering::Relaxed,
            load_relaxed(*pt, old(view)@, final(view)@, result, load@.timestamp, load@.message_view),
    )]
    pub fn not_before(&self) -> u64 {
        let (value, _load) = verus_exec_expr! { self.not_before.load(Ordering::Relaxed, Tracked(view), Tracked(pt)) };
        proof_with! { |= _load }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(pt): Tracked<&History<u32>> -> load: Ghost<LoadData>
        requires self.step_history(*pt),
        ensures load@.order == Ordering::Relaxed,
            load_relaxed(*pt, old(view)@, final(view)@, result, load@.timestamp, load@.message_view),
    )]
    pub fn step(&self) -> u32 {
        let (value, _load) =
            verus_exec_expr! { self.step.load(Ordering::Relaxed, Tracked(view), Tracked(pt)) };
        proof_with! { |= _load }
        value
    }
}

verus! {

#[allow(dead_code, reason = "used only in erased receipts")]
pub type Backoff = Ghost<(u32, LoadData, Option<StoreData>, StoreData)>;
#[allow(dead_code, reason = "used only in erased receipts")]
pub type Reset = Ghost<(u64, Option<u32>, Option<(StoreData, StoreData)>)>;

pub open spec fn wrote<T>(start: History<T>, end: History<T>, write: StoreData, value: T) -> bool {
    &&& write.order == Ordering::Relaxed
    &&& store_insert_history(start, end, value, write.timestamp, write.message_view)
}

} // verus!

#[verus_verify]
impl Pacing {
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(pt): Tracked<&History<u64>>
            -> read: Ghost<(u64, LoadData)>
        requires self.polled_history(*pt),
        ensures read@.1.order == Ordering::Relaxed,
            load_relaxed(*pt, old(view)@, final(view)@, read@.0, read@.1.timestamp, read@.1.message_view),
            result == (events != read@.0),
    )]
    pub fn fresh(&self, events: u64) -> bool {
        let (polled, _read) =
            verus_exec_expr! { self.polled.load(Ordering::Relaxed, Tracked(view), Tracked(pt)) };
        proof_decl! { let ghost receipt = (polled, _read@); }
        proof_with! { |= Ghost(receipt) }
        events != polled
    }

    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(level): Tracked<&mut History<u32>>,
            Tracked(until): Tracked<&mut History<u64>> -> receipt: Backoff
        requires self.step_history(*old(level)), self.not_before_history(*old(until)), 0 < base <= max,
        ensures
            self.step_history(*final(level)), self.not_before_history(*final(until)),
            final(view)@.contains(old(view)@),
            ({
                let (step, load, advance, write) = receipt@;
                let delay = duration(base, max, step);
                &&& load.order == Ordering::Relaxed
                &&& old(level).hist().get_value(load.timestamp) == Some(step)
                &&& advance.is_some() == (delay < max)
                &&& advance.is_none() ==> *final(level) == *old(level)
                &&& advance matches Some(s) ==> step < 127 && wrote(*old(level), *final(level), s, (step + 1) as u32)
                &&& wrote(*old(until), *final(until), write, now.saturating_add(clamp(delay)).saturating_add(1))
            }),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof receipt is paired with the unit result"
    )]
    pub fn delay(&self, base: u128, max: u128, now: u64) {
        let _receipt = verus_exec_expr! {{
            let (value, Ghost(read)) = self.step.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(&*level));
            let (advance, wait) = window(base, max, value);
            let ghost mut changed = None;
            if let Some(next) = advance {
                let Ghost(write) = self.step.store(next, Ordering::Relaxed, Tracked(&mut *view), Tracked(level));
                proof { changed = Some(write); }
            }
            let Ghost(write) = self.not_before.store(deadline(now, wait), Ordering::Relaxed, Tracked(view), Tracked(until));
            Ghost((value, read, changed, write))
        }};
        proof_with! { |= _receipt }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(level): Tracked<&mut History<u32>>,
            Tracked(until): Tracked<&mut History<u64>> -> receipt: Reset
        requires self.step_history(*old(level)), self.not_before_history(*old(until)),
        ensures
            self.step_history(*final(level)), self.not_before_history(*final(until)),
            final(view)@.contains(old(view)@),
            ({
                let (time, step, writes) = receipt@;
                &&& exists|t: nat| #[trigger] old(until).hist().get_value(t) == Some(time)
                &&& step.is_some() == (time == 0)
                &&& step matches Some(s) ==> exists|t: nat| #[trigger] old(level).hist().get_value(t) == Some(s)
                &&& writes.is_some() == (step != Some(0u32))
                &&& writes.is_none() ==> *final(level) == *old(level) && *final(until) == *old(until)
                &&& writes matches Some((s, d)) ==> wrote(*old(level), *final(level), s, 0u32)
                    && wrote(*old(until), *final(until), d, 0u64)
            }),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof receipt is paired with the unit result"
    )]
    pub fn reset(&self) {
        let _receipt = verus_exec_expr! {{
            let (time, Ghost(t)) = self.not_before.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(&*until));
            assert(old(until).hist().get_value(t.timestamp) == Some(time));
            let ghost mut sampled = None;
            let change = if time != 0 { true } else {
                let (step, Ghost(s)) = self.step.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(&*level));
                assert(old(level).hist().get_value(s.timestamp) == Some(step));
                proof { sampled = Some(step); }
                step != 0
            };
            let ghost mut writes = None;
            if change {
                let Ghost(s) = self.step.store(0, Ordering::Relaxed, Tracked(&mut *view), Tracked(level));
                let Ghost(d) = self.not_before.store(0, Ordering::Relaxed, Tracked(view), Tracked(until));
                proof { writes = Some((s, d)); }
            }
            Ghost((time, sampled, writes))
        }};
        proof_with! { |= _receipt }
        ()
    }
}
