// verus: proven
//! A claim token and the modification order that determines when it may be issued.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use super::slot_occupancy::SlotSide;
use super::{PayloadPointsTo, RecordedSite, SlotToken};
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo, group_view_history};
use euhedral_weak_memory::objective_tokens;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub ghost enum ReleaseRole {
    Standalone,
    Registration,
    Drain,
}

pub ghost struct ReleaseOwner {
    pub role: ReleaseRole,
    pub operation: nat,
}

impl ReleaseOwner {
    pub open spec fn standalone() -> Self {
        Self { role: ReleaseRole::Standalone, operation: 0 }
    }

    pub open spec fn registration(operation: nat) -> Self {
        Self { role: ReleaseRole::Registration, operation }
    }

    pub open spec fn drain(operation: nat) -> Self {
        Self { role: ReleaseRole::Drain, operation }
    }

    pub open spec fn is_registration(self) -> bool {
        self.role == ReleaseRole::Registration
    }

    pub open spec fn is_drain(self) -> bool {
        self.role == ReleaseRole::Drain
    }
}

pub ghost struct ReleaseData {
    pub stamp: nat,
    pub view: ThreadView,
    pub owner: ReleaseOwner,
    pub acquired: (nat, ThreadView),
    pub payload: vstd::resource::Loc,
    pub published: bool,
    pub publication_view: ThreadView,
}

pub ghost struct ClaimSample {
    pub released: ReleaseData,
    pub tip: nat,
    pub held: bool,
    pub history: AtomicHistory<bool>,
}

pub open spec fn release_still_in_history(history: AtomicHistory<bool>, release: ReleaseData) -> bool {
    &&& history.get(release.stamp) == Some((false, release.view))
    &&& history.get(release.acquired.0) == Some((true, release.acquired.1))
    &&& release.acquired.0 < release.stamp
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) && t < release.stamp
        ==> t <= release.acquired.0
}

proof fn retain_release(
    history: AtomicHistory<bool>,
    release: ReleaseData,
    at: nat,
    value: bool,
    view: ThreadView,
)
    requires
        release_still_in_history(history, release),
        release.stamp < at,
    ensures release_still_in_history(history.insert(at, value, view), release),
{
    broadcast use group_view_history;
    let updated = history.insert(at, value, view);
    assert forall|t: nat| #[trigger] updated.contains_timestamp(t) && t < release.stamp
        implies t <= release.acquired.0 by {
        assert(history.contains_timestamp(t));
    }
}

tokenized_state_machine!(ClaimOwnership {
    fields {
        #[sharding(constant)]
        pub atomic: AtomicPointsTo<bool>,

        #[sharding(constant)]
        pub initial_stamp: nat,

        #[sharding(variable)]
        pub current: (nat, bool, ThreadView, AtomicHistory<bool>, Option<ReleaseData>),

        #[sharding(persistent_set)]
        pub failed_reads: Set<nat>,

        #[sharding(persistent_set)]
        pub released_messages: Set<ReleaseData>,

        #[sharding(option)]
        pub guard: Option<(nat, ThreadView, Option<ReleaseData>)>,

        #[sharding(persistent_set)]
        pub samples: Set<ClaimSample>,

        #[sharding(option)]
        pub unshared: Option<()>,

        #[sharding(persistent_option)]
        pub shared: Option<()>,

        #[sharding(persistent_set)]
        pub observed_states: Set<(nat, bool)>,
    }

    init! {
        start(initial: nat, message: ThreadView, atomic: AtomicPointsTo<bool>) {
            require atomic.hist().is_singleton(initial, (false, message));
            init atomic = atomic;
            init initial_stamp = initial;
            init current = (initial, false, message, atomic.hist(), None);
            init failed_reads = Set::empty();
            init released_messages = Set::empty();
            init guard = None;
            init samples = Set::empty();
            init unshared = Some(());
            init shared = None;
            init observed_states = Set::empty();
        }
    }

    transition! {
        share() {
            remove unshared -= Some(());
            add shared (union)= Some(());
        }
    }

    transition! {
        claim(source: nat, message: ThreadView) {
            have shared >= Some(());
            require pre.current.0 == source && !pre.current.1;
            require !pre.current.3.contains_timestamp(source + 1);
            require forall|t: nat| #[trigger] pre.current.3.contains_timestamp(t) ==> t <= source;
            update current = (source + 1, true, message, pre.current.3.insert(source + 1, true, message), None);
            add guard += Some((source + 1, message, pre.current.4));
        }
    }

    transition! {
        claim_initial(source: nat, message: ThreadView) {
            remove unshared -= Some(());
            add shared (union)= Some(());
            require pre.current.0 == source && !pre.current.1;
            require !pre.current.3.contains_timestamp(source + 1);
            require forall|t: nat| #[trigger] pre.current.3.contains_timestamp(t) ==> t <= source;
            update current = (source + 1, true, message, pre.current.3.insert(source + 1, true, message), None);
            add guard += Some((source + 1, message, pre.current.4));
        }
    }

    property! {
        unshared_is_initial() {
            have unshared >= Some(());
            assert pre.current.0 == pre.initial_stamp
                && !pre.current.1
                && pre.current.4.is_none()
                && (forall|t: nat| #[trigger] pre.current.3.contains_timestamp(t) ==> t == pre.initial_stamp);
        }
    }

    transition! {
        release(data: ReleaseData, previous: Option<ReleaseData>) {
            require pre.current.0 == data.acquired.0 && pre.current.1 && pre.current.2 == data.acquired.1;
            require data.acquired.0 < data.stamp;
            require pre.current.3.get(data.acquired.0) == Some((true, data.acquired.1));
            require forall|t: nat| #[trigger] pre.current.3.contains_timestamp(t) ==> t <= data.acquired.0;
            remove guard -= Some((data.acquired.0, data.acquired.1, previous));
            require !pre.current.3.contains_timestamp(data.stamp);
            update current = (
                data.stamp, false, data.view, pre.current.3.insert(data.stamp, false, data.view), Some(data),
            );
            add released_messages (union)= set { data };
        }
    }

    transition! {
        sample_after_release(released: ReleaseData) {
            have released_messages >= set { released };
            add samples (union)= set { ClaimSample {
                released, tip: pre.current.0, held: pre.current.1, history: pre.current.3,
            } };
        }
    }

    property! {
        guard_is_current(claim: (nat, ThreadView, Option<ReleaseData>)) {
            have guard >= Some(claim);
            assert pre.current.0 == claim.0 && pre.current.1 && pre.current.2 == claim.1;
        }
    }

    property! {
        immediate_predecessor(claim: (nat, ThreadView, Option<ReleaseData>), released: ReleaseData) {
            have guard >= Some(claim);
            have released_messages >= set { released };
            assert released.stamp + 1 == claim.0 ==> claim.2 == Some(released);
        }
    }

    transition! {
        observe_failure(source: nat) {
            require pre.current.3.get_value(source) == Some(true);
            add failed_reads (union)= set { source };
        }
    }

    property! {
        failure_is_in_history(source: nat) {
            have failed_reads >= set { source };
            assert pre.current.3.get_value(source) == Some(true);
        }
    }

    property! {
        release_is_in_history(released: ReleaseData) {
            have released_messages >= set { released };
            assert release_still_in_history(pre.current.3, released);
            assert pre.current.4.is_some() && pre.current.0 == released.stamp ==> pre.current.4.unwrap() == released;
        }
    }

    property! {
        latest_release() {
            assert pre.current.4.is_some() ==> {
                &&& (pre.current.0, pre.current.1) == (pre.current.4.unwrap().stamp, false)
                &&& release_still_in_history(pre.current.3, pre.current.4.unwrap())
            };
        }
    }

    transition! {
        observe_state(stamp: nat, claimed: bool) {
            require pre.current.3.get_value(stamp) == Some(claimed);
            add observed_states (union)= set { (stamp, claimed) };
        }
    }

    property! {
        observed_state_in_history(entry: (nat, bool)) {
            have observed_states >= set { entry };
            assert pre.current.3.get_value(entry.0) == Some(entry.1);
        }
    }

    #[invariant]
    pub fn unshared_excludes_claims(&self) -> bool {
        &&& self.unshared.is_some() != self.shared.is_some()
        &&& self.unshared.is_some() ==> {
            &&& self.current.0 == self.initial_stamp
            &&& !self.current.1
            &&& self.current.3.get_value(self.initial_stamp) == Some(false)
            &&& self.current.4.is_none()
            &&& self.guard.is_none()
            &&& self.released_messages.is_empty()
            &&& self.failed_reads.is_empty()
            &&& forall|t: nat| #[trigger] self.current.3.contains_timestamp(t) ==> t == self.initial_stamp
        }
    }

    #[invariant]
    pub fn observed_states_stay_in_history(&self) -> bool {
        forall|entry: (nat, bool)| #[trigger] self.observed_states.contains(entry)
            ==> self.current.3.get_value(entry.0) == Some(entry.1)
    }

    #[invariant]
    pub fn release_messages_stay_in_history(&self) -> bool {
        forall|released: ReleaseData| #[trigger] self.released_messages.contains(released)
            ==> release_still_in_history(self.current.3, released)
    }

    #[invariant]
    pub fn final_release(&self) -> bool {
        &&& self.current.4.is_some() ==> {
            &&& !self.current.1
            &&& self.current.4.unwrap().stamp == self.current.0
            &&& self.released_messages.contains(self.current.4.unwrap())
        }
        &&& forall|released: ReleaseData| #[trigger] self.released_messages.contains(released)
            && self.current.4.is_some() && self.current.0 == released.stamp ==> self.current.4.unwrap() == released
    }

    #[invariant]
    pub fn failed_reads_stay_true(&self) -> bool {
        forall|source: nat| #[trigger] self.failed_reads.contains(source)
            ==> self.current.3.get_value(source) == Some(true)
    }

    #[invariant]
    pub fn guard_matches_current(&self) -> bool {
        &&& self.guard.is_some() == self.current.1
        &&& self.guard.is_some() ==> {
            let claim = self.guard.unwrap();
            &&& claim.0 == self.current.0 && claim.1 == self.current.2
            &&& forall|released: ReleaseData| #[trigger] self.released_messages.contains(released)
                && released.stamp + 1 == claim.0 ==> claim.2 == Some(released)
        }
        &&& !self.current.1 && self.current.4.is_none() ==> self.released_messages.is_empty()
    }

    #[inductive(start)]
    fn start_inductive(post: Self, initial: nat, message: ThreadView, atomic: AtomicPointsTo<bool>) {
        broadcast use group_view_history;
    }

    #[inductive(share)]
    fn share_inductive(pre: Self, post: Self) {}

    #[inductive(claim)]
    fn claim_inductive(pre: Self, post: Self, source: nat, message: ThreadView) {
        broadcast use group_view_history;
        assert forall|old: ReleaseData| #[trigger] post.released_messages.contains(old)
            implies release_still_in_history(post.current.3, old)
                && (old.stamp == source ==> pre.current.4 == Some(old)) by {
            assert(pre.current.3.get(old.stamp).is_some());
            assert(pre.current.3.contains_timestamp(old.stamp));
            retain_release(pre.current.3, old, source + 1, true, message);
        }
        assert forall|entry: (nat, bool)| #[trigger] post.observed_states.contains(entry)
            implies post.current.3.get_value(entry.0) == Some(entry.1) by {
            assert(pre.current.3.get(entry.0).is_some());
            assert(pre.current.3.contains_timestamp(entry.0));
        }
    }

    #[inductive(claim_initial)]
    fn claim_initial_inductive(pre: Self, post: Self, source: nat, message: ThreadView) {
        broadcast use group_view_history;
        assert forall|old: ReleaseData| #[trigger] post.released_messages.contains(old)
            implies release_still_in_history(post.current.3, old)
                && (old.stamp == source ==> pre.current.4 == Some(old)) by {
            assert(pre.current.3.get(old.stamp).is_some());
            assert(pre.current.3.contains_timestamp(old.stamp));
            retain_release(pre.current.3, old, source + 1, true, message);
        }
        assert forall|entry: (nat, bool)| #[trigger] post.observed_states.contains(entry)
            implies post.current.3.get_value(entry.0) == Some(entry.1) by {
            assert(pre.current.3.get(entry.0).is_some());
            assert(pre.current.3.contains_timestamp(entry.0));
        }
    }

    #[inductive(release)]
    fn release_inductive(pre: Self, post: Self, data: ReleaseData, previous: Option<ReleaseData>) {
        broadcast use group_view_history;
        assert forall|source: nat| #[trigger] post.failed_reads.contains(source)
            implies post.current.3.get_value(source) == Some(true) by {
            assert(pre.current.3.get(source).is_some());
            assert(pre.current.3.contains_timestamp(source));
        }
        assert forall|entry: (nat, bool)| #[trigger] post.observed_states.contains(entry)
            implies post.current.3.get_value(entry.0) == Some(entry.1) by {
            assert(pre.current.3.get(entry.0).is_some());
            assert(pre.current.3.contains_timestamp(entry.0));
        }
        let history = post.current.3;
        assert forall|t: nat| #[trigger] history.contains_timestamp(t) && t < data.stamp
            implies t <= data.acquired.0 by {
            assert(pre.current.3.contains_timestamp(t));
        }
        assert(release_still_in_history(history, data));
        assert forall|old: ReleaseData| #[trigger] post.released_messages.contains(old) && old != data
            implies release_still_in_history(history, old) && old.stamp < data.stamp by {
            assert(pre.current.3.get(old.stamp).is_some());
            assert(pre.current.3.contains_timestamp(old.stamp));
            retain_release(pre.current.3, old, data.stamp, false, data.view);
        }
    }

    #[inductive(sample_after_release)]
    fn sample_after_release_inductive(pre: Self, post: Self, released: ReleaseData) {}

    #[inductive(observe_failure)]
    fn observe_failure_inductive(pre: Self, post: Self, source: nat) {
        broadcast use group_view_history;
        if pre.unshared.is_some() {
            assert(pre.current.3.get(source).is_some());
            assert(pre.current.3.contains_timestamp(source));
            assert(source == pre.initial_stamp);
        }
    }

    #[inductive(observe_state)]
    fn observe_state_inductive(pre: Self, post: Self, stamp: nat, claimed: bool) {}
});

objective_tokens!(ClaimOwnership { current, guard, failed_reads, released_messages, samples, unshared, shared, observed_states });

pub struct FlagPredicate;

impl<T> InvariantPredicate<
    (CellId, InstanceId, CellId, super::flag::PayloadPolicy<T>, Option<InstanceId>, spec_fn(T, Option<ReleaseOwner>) -> bool, Option<InstanceId>, spec_fn(T) -> Option<nat>, vstd::resource::Loc, (ThreadView, nat, ThreadView)),
    (AtomicPointsTo<bool>, (ClaimOwnership::current, ((Option<ViewAt<PayloadPointsTo<T>>>, Option<RecordedSite>), (Option<SlotToken>, (super::flag::PayloadAuthority<T>, Option<super::flag::ValueAuthority<T>>))))),
> for FlagPredicate {
    open spec fn inv(
        key: (CellId, InstanceId, CellId, super::flag::PayloadPolicy<T>, Option<InstanceId>, spec_fn(T, Option<ReleaseOwner>) -> bool, Option<InstanceId>, spec_fn(T) -> Option<nat>, vstd::resource::Loc, (ThreadView, nat, ThreadView)),
        state: (AtomicPointsTo<bool>, (ClaimOwnership::current, ((Option<ViewAt<PayloadPointsTo<T>>>, Option<RecordedSite>), (Option<SlotToken>, (super::flag::PayloadAuthority<T>, Option<super::flag::ValueAuthority<T>>))))),
    ) -> bool {
        let (point, (current, ((stored, site), (occupancy, (authority, latest))))) = state;
        let entry = current.value();
        let (exclusive_view, last_edit, initial_view) = key.9;
        &&& key.0 == point.loc()
        &&& authority.id() == key.8
        &&& last_edit <= entry.0
        &&& latest.is_some() == (!entry.1 && last_edit < entry.0)
        &&& latest.is_some() ==> {
            let published = latest.unwrap();
            &&& entry.4.is_some()
            &&& entry.4.unwrap().stamp == entry.0
            &&& entry.4.unwrap().view == entry.2
            &&& entry.4.unwrap().payload == published.id()
            &&& published@@ == *stored.unwrap().value().value()
        }
        &&& authority@.is_some() && authority@.unwrap().1.is_some() ==> {
            let access = authority@.unwrap();
            &&& stored.is_some()
            &&& access.0 == entry.0
            &&& access.1.unwrap().0@ == *stored.unwrap().value().value()
            &&& access.1.unwrap().1.contains(stored.unwrap().thread_view())
        }
        &&& key.1 == current.instance_id()
        &&& entry.3 == point.hist()
        &&& claim_history(point.hist(), (entry.0, entry.1))
        &&& point.hist().get_thread_view(entry.0) == Some(entry.2)
        &&& ordered_messages(point.hist())
        &&& site.is_some() == (
            entry.4.is_some() && entry.4.unwrap().owner.is_registration()
        )
        &&& site.is_some() ==> {
            let tag = entry.4.unwrap();
            &&& key.4 == Some(site.unwrap().instance_id())
            &&& site.unwrap().element() == (tag.owner.operation, Some(tag))
        }
        &&& occupancy.is_some() == key.6.is_some()
        &&& occupancy.is_some() ==> if stored.is_some() {
            &&& occupancy.unwrap().holds_slot(key.6.unwrap())
            &&& occupancy.unwrap().value() == (key.7)(*stored.unwrap().value().value())
        } else {
            occupancy.unwrap().holds_visit(key.6.unwrap())
        }
        &&& stored.is_some() == !entry.1
        &&& stored.is_some() ==> {
            let value = *stored.unwrap().value().value();
            &&& stored.unwrap().value().id() == key.2
            &&& (key.3.0)(value)
            &&& entry.0 == last_edit || entry.4.unwrap().published ==> {
                let v = if entry.0 == last_edit { initial_view } else { entry.4.unwrap().publication_view };
                &&& (key.3.1)(value, v)
                &&& stored.unwrap().thread_view().contains(v)
            }
            &&& (key.5)(
                *stored.unwrap().value().value(),
                if entry.4.is_some() { Some(entry.4.unwrap().owner) } else { None },
            )
            &&& entry.2.contains(stored.unwrap().thread_view())
                || exclusive_view.contains(stored.unwrap().thread_view())
        }
    }
}

pub open spec fn claim_history(history: AtomicHistory<bool>, current: (nat, bool)) -> bool {
    &&& history.get_value(current.0) == Some(current.1)
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> t <= current.0
    &&& forall|t: nat| #[trigger] history.get_value(t) == Some(false) && t < current.0
        ==> history.get_value(t + 1) == Some(true)
}

pub open spec fn ordered_messages(history: AtomicHistory<bool>) -> bool {
    forall|older: nat, later: nat| #![trigger history.get(older), history.get(later)]
        older <= later && history.get(older).is_some() && history.get(later).is_some()
        ==> history.thread_view(later).contains(history.thread_view(older))
}

pub proof fn append_message(
    before: AtomicHistory<bool>,
    current: (nat, bool),
    timestamp: nat,
    value: bool,
    message: ThreadView,
)
    requires
        claim_history(before, current),
        ordered_messages(before),
        current.0 < timestamp,
        message.contains(before.thread_view(current.0)),
    ensures
        ordered_messages(before.insert(timestamp, value, message)),
{
    broadcast use group_view_history;
    let after = before.insert(timestamp, value, message);
    assert forall|older: nat, later: nat| #![trigger after.get(older), after.get(later)]
        older <= later && after.get(older).is_some() && after.get(later).is_some()
        implies after.thread_view(later).contains(after.thread_view(older)) by {
        if older != timestamp {
            assert(before.get(older).is_some());
            assert(before.contains_timestamp(older));
        }
        if later != timestamp {
            assert(before.get(later).is_some());
            assert(before.contains_timestamp(later));
        }
        if later == timestamp {
            if older != timestamp {
                assert(before.get(current.0).is_some());
                assert(before.thread_view(current.0).contains(before.thread_view(older)));
            }
        }
    }
}

pub proof fn initialized(history: AtomicHistory<bool>, initial: nat, message: ThreadView)
    requires
        history.is_singleton(initial, (false, message)),
    ensures
        claim_history(history, (initial, false)),
        ordered_messages(history),
{
    broadcast use group_view_history;
    assert(history.get(initial) == Some((false, message)));
    assert forall|t: nat| #[trigger] history.get_value(t) == Some(false)
        implies t == initial by {
        assert(history.get(t).is_some());
    }
    assert forall|older: nat, later: nat| #![trigger history.get(older), history.get(later)]
        older <= later && history.get(older).is_some() && history.get(later).is_some()
        implies history.thread_view(later).contains(history.thread_view(older)) by {
        assert(history.contains_timestamp(older));
        assert(history.contains_timestamp(later));
    }
}

pub proof fn successful_claim(
    before: AtomicHistory<bool>,
    current: (nat, bool),
    source: nat,
    message: ThreadView,
)
    requires
        claim_history(before, current),
        before.get_value(source) == Some(false),
        !before.contains_timestamp(source + 1),
    ensures
        current == (source, false),
        claim_history(before.insert(source + 1, true, message), (source + 1, true)),
{
    broadcast use group_view_history;
    let next = source + 1;
    let after = before.insert(next, true, message);
    assert(before.contains_timestamp(source)) by {
        assert(before.get(source).is_some());
    }
    if source < current.0 {
        assert(before.get_value(next) == Some(true));
        assert(before.get(next).is_some());
        assert(before.contains_timestamp(next));
    }
    assert forall|t: nat| #[trigger] after.contains_timestamp(t)
        implies t <= next by {
        if t != next {
            assert(before.contains_timestamp(t));
        }
    }
    assert forall|t: nat| #[trigger] after.get_value(t) == Some(false) && t < next
        implies after.get_value(t + 1) == Some(true) by {
        if t + 1 != next {
            assert(before.get_value(t) == Some(false));
            assert(before.get_value(t + 1) == Some(true));
        }
    }
}

pub proof fn released_claim(
    before: AtomicHistory<bool>,
    held: nat,
    released: nat,
    message: ThreadView,
)
    requires
        claim_history(before, (held, true)),
        held < released,
    ensures
        claim_history(before.insert(released, false, message), (released, false)),
{
    broadcast use group_view_history;
    let after = before.insert(released, false, message);
    assert forall|t: nat| #[trigger] after.contains_timestamp(t)
        implies t <= released by {
        if t != released {
            assert(before.contains_timestamp(t));
        }
    }
    assert forall|t: nat| #[trigger] after.get_value(t) == Some(false) && t < released
        implies after.get_value(t + 1) == Some(true) by {
        assert(before.get_value(t) == Some(false));
        assert(before.get(t).is_some());
        assert(before.contains_timestamp(t));
        assert(t < held);
        assert(before.get_value(t + 1) == Some(true));
    }
}

/// At a free cut, every actual failed claim read before the last free modification.
pub proof fn failure_precedes_free_tip(history: AtomicHistory<bool>, free: nat, source: nat)
    requires
        claim_history(history, (free, false)),
        history.get_value(source) == Some(true),
    ensures
        source < free,
{
    broadcast use group_view_history;
    assert(history.get(source).is_some());
    assert(history.contains_timestamp(source));
}

} // verus!
