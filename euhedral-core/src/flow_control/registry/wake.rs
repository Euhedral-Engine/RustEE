// verus: proven
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::ReleaseOwner;
use euhedral_data_structures::sync::{ClaimCell, Mailbox};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::{MailboxCompleted, MailboxObservation, ValueAuth};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{
    EventKind, execution, recheck_after_publication, records, sequenced_before,
    sequenced_before_transitive,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakU64};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::thread::IsThread;

verus! {

broadcast use group_view_history;

type EpochHistory = (AtomicPointsTo<u64>, Ghost<nat>);
struct EpochCounter;

impl InvariantPredicate<(CellId, nat), EpochHistory> for EpochCounter {
    closed spec fn inv(key: (CellId, nat), state: EpochHistory) -> bool {
        let history = state.0.hist();
        &&& state.0.loc() == key.0
        &&& history.is_max_timestamp(state.1@)
        &&& forall|stamp: nat| #[trigger] history.contains_timestamp(stamp)
            <==> key.1 <= stamp <= state.1@
        &&& forall|stamp: nat| (#[trigger] history.get_value(stamp)).is_some()
            && stamp <= key.1 + u64::MAX
            ==> history.get_value(stamp).unwrap() as int == stamp - key.1
    }
}

pub(super) struct WakeEpoch {
    word: PAtomicWeakU64,
    #[allow(dead_code, reason = "erased epoch history")]
    history: Tracked<ObjectiveInvariant<(CellId, nat), EpochHistory, EpochCounter>>,
}

impl WakeEpoch {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.word.loc() == self.history@.constant().0
    }

    pub(super) closed spec fn location(&self) -> CellId {
        self.history@.constant().0
    }

    pub(super) closed spec fn initial(&self) -> nat {
        self.history@.constant().1
    }

    pub(super) fn new() -> Self {
        let (word, Tracked(points), _, Ghost(start)) = PAtomicWeakU64::new(0);
        let tracked history = ObjectiveInvariant::new(
            (word.loc(), start), (points, Ghost(start)), 0,
        );
        Self { word, history: Tracked(history) }
    }

    #[inline]
    pub(super) fn increment(
        &self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (Ghost<Event>, Tracked<IsThread>))
        ensures
            records(*old(order), *final(order), out.1@, out.0@),
            out.0@.kind() matches EventKind::Write { location, timestamp, seq_cst }
                && location == self.location() && timestamp > self.initial() && seq_cst,
    {
        proof { use_type_invariant(self); }
        let ghost start = self.initial();
        let ghost event;
        let tracked thread;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let ghost tip = state.1@;
            let (_previous, Ghost(change), Ghost(increment), Tracked(site)) =
                self.word.fetch_add_sc_event(1, order, Tracked(view), Tracked(&mut state.0));
            proof {
                event = increment;
                thread = site;
                let stamp = change.load_timestamp;
                assert(before.is_max_timestamp(stamp));
                assert(stamp == tip);
                let after = state.0.hist();
                state.1 = Ghost(tip + 1);
                assert forall|t: nat| #[trigger] after.contains_timestamp(t)
                    <==> start <= t <= tip + 1 by {
                    if t != tip + 1 {
                        assert(after.contains_timestamp(t) == before.contains_timestamp(t));
                    }
                }
                assert forall|t: nat| (#[trigger] after.get_value(t)).is_some()
                    && t <= start + u64::MAX
                    implies after.get_value(t).unwrap() as int == t - start by {
                    if t == tip + 1 {
                        assert(before.get_value(tip) == Some(_previous));
                        assert(_previous < u64::MAX);
                        assert(vstd::wrapping::u64_specs::wrapping_add(_previous, 1) as int == _previous as int + 1);
                    } else {
                        assert(after.get_value(t) == before.get_value(t));
                    }
                }
            }
        });
        (Ghost(event), Tracked(thread))
    }

    #[inline]
    pub(super) fn sample(
        &self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (u64, Ghost<Event>, Tracked<IsThread>))
        ensures
            records(*old(order), *final(order), out.2@, out.1@),
            out.1@.is_sc_load(),
            out.1@.kind() matches EventKind::Load { location, source }
                && location == self.location() && self.initial() <= source
                && (source <= self.initial() + u64::MAX ==> out.0 as int == source - self.initial()),
    {
        proof { use_type_invariant(self); }
        let value;
        let ghost event;
        let tracked thread;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let (observed, Ghost(load), Ghost(sample), Tracked(site)) =
                self.word.load_sc_event(order, Tracked(view), Tracked(&state.0));
            value = observed;
            proof {
                event = sample;
                thread = site;
                assert(state.0.hist().get_value(load.timestamp) == Some(observed));
                assert(state.0.hist().contains_timestamp(load.timestamp));
            }
        });
        (value, Ghost(event), Tracked(thread))
    }

    #[inline]
    pub(super) fn load(&self) -> u64 {
        self.sample(&mut LocalOrder::begin(), Tracked(&mut ViewSeen::new())).0
    }
}

/// Advances the served epoch when the installed snapshot must be woken.
#[inline]
pub(super) fn serve_epoch(served: &mut u64, epoch: u64, replaced_snapshot: bool) -> (wake: bool)
    ensures
        wake <==> epoch != *old(served) || (replaced_snapshot && epoch != 0),
        *final(served) == epoch,
{
    let wake = epoch != *served || (replaced_snapshot && epoch != 0);
    if wake {
        *served = epoch;
    }
    wake
}

} // verus!

/// Installs the exact snapshot removed from the mailbox, if one was pending.
#[inline]
#[verus_spec(replaced =>
    with -> outcome: Tracked<(MailboxObservation, Option<ValueAuth<T>>, ViewSeen, MailboxCompleted)>
    requires mailbox.wf(), mailbox.accepts(None),
    ensures
        outcome@.0.instance_id() == mailbox.history_id(),
        outcome@.0.element().1.is_some() == replaced,
        outcome@.1.is_some() == replaced,
        if replaced {
            &&& outcome@.0.element().1 == Some(outcome@.1.unwrap().id())
            &&& *final(installed) == outcome@.1.unwrap()@@
        } else {
            *final(installed) == *old(installed)
        },
    opens_invariants any
)]
pub(super) fn install_snapshot<T>(mailbox: &Mailbox<T>, installed: &mut T) -> bool {
    proof_decl! {
        let tracked mut cursor = None;
    }
    proof_with! { Tracked(None), Ghost(None), Tracked(&mut cursor) => Tracked(outcome) }
    let latest = mailbox.take();
    let replaced = if let Some(latest) = latest {
        *installed = latest;
        true
    } else {
        false
    };
    proof_with! { |= Tracked(outcome) }
    replaced
}

verus! {

pub(super) struct WakeState<T> {
    pub(super) threads: T,
    pub(super) served_epoch: u64,
}

#[allow(dead_code, reason = "only Verus reads the wake drain receipt")]
pub(super) ghost enum DrainStep<T> {
    ClaimedElsewhere(euhedral_weak_memory::atomic_weak::full_fence::Event),
    Released {
        previous_snapshot: T,
        snapshot: T,
        incoming: Option<T>,
        old_epoch: u64,
        served: u64,
        observed: u64,
        served_read: Event,
        recheck_read: Event,
        notified: bool,
        release: euhedral_weak_memory::atomic_weak::full_fence::Event,
        fence: euhedral_weak_memory::atomic_weak::full_fence::Event,
        recheck: Option<(euhedral_weak_memory::atomic_weak::full_fence::Event, bool)>,
    },
}


} // verus!

verus! {

/// The claim and mailbox for one registry's worker snapshots.
#[verifier::reject_recursive_types(T)]
pub(super) struct WakeHandles<T> {
    pub(super) threads: ClaimCell<WakeState<T>>,
    pub(super) pending: Mailbox<T>,
}

} // verus!

#[verus_verify]
impl<T> WakeHandles<T> {
    #[verus_spec(handles =>
        ensures
            handles.threads.wf(), handles.threads.shared_access(),
            handles.pending.wf(), handles.pending.shared(), handles.pending.accepts(None),
            forall|state: WakeState<T>| #[trigger] handles.threads.valid(state),
            forall|state: WakeState<T>| #[trigger] handles.threads.valid_release(state, Some(ReleaseOwner::standalone())),
        opens_invariants any
    )]
    pub(super) fn new(initial: T) -> Self {
        proof_decl! {
            let ghost accepts = |_: WakeState<T>, _: ThreadView| true;
            let tracked view = ViewSeen::new();
        }
        let threads = {
            proof_with! { Ghost(accepts), Tracked(view), Ghost(0int) }
            ClaimCell::new_for_view(WakeState {
                threads: initial,
                served_epoch: 0,
            })
        };
        proof_decl! { let tracked initial_view; }
        #[allow(
            unused_mut,
            reason = "Verus converts the initial mailbox into shared custody"
        )]
        let mut pending = {
            proof_with! { Ghost(0int) => Tracked(initial_view) }
            Mailbox::new()
        };
        proof! {
            let tracked (_, head) = pending.take_initial();
            pending.share(create_open_invariant_credit(), head);
        }
        Self { threads, pending }
    }
}

#[verus_spec(done =>
    with -> outcome: Ghost<(Option<Event>, DrainStep<T>)>
    requires
        slot.wf(), slot.shared_access(),
        mailbox.wf(), mailbox.accepts(None),
        forall|state: WakeState<T>| #[trigger] slot.valid(state),
        forall|state: WakeState<T>| #[trigger] slot.valid_release(state, Some(ReleaseOwner::standalone())),
        forall|snapshot: &T| #[trigger] notify.requires((snapshot,)),
    ensures
        outcome@.0.is_some() == publish_epoch,
        outcome@.0 matches Some(publication) ==> {
            &&& publication.occurred()
            &&& publication.execution() == execution()
            &&& publication.kind() matches EventKind::Write { location, timestamp, seq_cst }
                && location == epoch.location() && timestamp > epoch.initial() && seq_cst
        },
        match outcome@.1 {
            DrainStep::ClaimedElsewhere(attempt) => {
                &&& done
                &&& attempt.occurred()
                &&& attempt.execution() == execution()
                &&& outcome@.0.is_some() ==> sequenced_before(outcome@.0.unwrap(), attempt)
                &&& match attempt.kind() {
                    EventKind::FailedCas { location, .. } => location == slot.location(),
                    _ => false,
                }
            },
            DrainStep::Released { previous_snapshot, snapshot, incoming, old_epoch, served, observed, served_read, recheck_read, notified, release, fence, recheck } => {
                &&& snapshot == incoming.unwrap_or(previous_snapshot)
                &&& served_read.occurred() && recheck_read.occurred()
                &&& served_read.execution() == execution() && recheck_read.execution() == execution()
                &&& served_read.kind() matches EventKind::Load { location, source }
                    && location == epoch.location() && source >= epoch.initial()
                    && (source <= epoch.initial() + u64::MAX ==> served as int == source - epoch.initial())
                &&& recheck_read.kind() matches EventKind::Load { location, source }
                    && location == epoch.location() && source >= epoch.initial()
                    && (source <= epoch.initial() + u64::MAX ==> observed as int == source - epoch.initial())
                &&& sequenced_before(fence, recheck_read)
                &&& notified == (old_epoch != served || (incoming.is_some() && served != 0))
                &&& notified ==> notify.ensures((&snapshot,), ())
                &&& release.occurred() && fence.occurred()
                &&& release.execution() == execution() && fence.execution() == execution()
                &&& fence.kind() == EventKind::Fence
                &&& match release.kind() {
                    EventKind::Write { location, seq_cst, .. } => location == slot.location() && !seq_cst,
                    _ => false,
                }
                &&& sequenced_before(release, fence)
                &&& recheck.is_some() == (served == observed)
                &&& match recheck {
                    Some((event, empty)) => {
                        &&& event.occurred()
                        &&& event.execution() == execution()
                        &&& match event.kind() {
                            EventKind::Load { location, .. } => location == mailbox.loc(),
                            _ => false,
                        }
                        &&& sequenced_before(fence, event)
                        &&& sequenced_before(recheck_read, event)
                        &&& done == empty
                    },
                    None => !done,
                }
            },
        },
    opens_invariants any
)]
pub(super) fn drain_step<T>(
    slot: &ClaimCell<WakeState<T>>,
    mailbox: &Mailbox<T>,
    epoch: &WakeEpoch,
    publish_epoch: bool,
    notify: impl FnOnce(&T),
) -> bool {
    let mut order = LocalOrder::begin();
    proof_decl! {
        let tracked mut seen = ViewSeen::new();
        let ghost mut publication = None;
        let tracked mut publisher = None;
    }
    if publish_epoch {
        let (_increment, _publisher) = verus_exec_expr! {
            epoch.increment(&mut order, Tracked(&mut seen))
        };
        proof! {
            publication = Some(_increment@);
            publisher = Some(_publisher.get());
        }
    }
    let (guard, _attempt, _claim_thread, _) = verus_exec_expr! {
        slot.try_claim_event(&mut order, Tracked(&mut seen))
    };
    proof! {
        if let Some(site) = &publisher {
            site.agrees(*_claim_thread.borrow());
            assert(sequenced_before(publication.unwrap(), _attempt@));
        }
    }
    if let Some(mut state) = guard {
        proof_decl! {
            let ghost old_epoch = state.payload_value().served_epoch;
            let ghost previous_snapshot = state.payload_value().threads;
            let ghost mut recheck = None;
        }
        proof_with! { => Tracked(_taken) }
        let replaced = install_snapshot(mailbox, &mut state.threads);
        let (sample, _served_read, _) = verus_exec_expr! {
            epoch.sample(&mut order, Tracked(&mut seen))
        };
        let notified = serve_epoch(&mut state.served_epoch, sample, replaced);
        if notified {
            notify(&state.threads);
        }
        proof_decl! { let ghost snapshot = state.payload_value().threads; }
        let served = state.served_epoch;
        let (_release, _fence, _thread, _, _) = state.release_seq_cst_event(&mut order);
        let (observed, _recheck_read, _recheck_thread) = verus_exec_expr! {
            epoch.sample(&mut order, Tracked(&mut seen))
        };
        proof! {
            _thread.get().agrees(*_recheck_thread.borrow());
            assert(sequenced_before(_fence@, _recheck_read@));
        }
        let done = if observed == served {
            let (empty, _read, _event, _reader) = verus_exec_expr! {
                mailbox.is_empty_seq_cst_event(&mut order, Tracked(None))
            };
            proof! {
                _recheck_thread.get().agrees(_reader.get());
                sequenced_before_transitive(_fence@, _recheck_read@, _event@);
                recheck = Some((_event@, _read@.element().1.is_none()));
            }
            empty
        } else {
            false
        };
        proof_decl! {
            let ghost incoming = match _taken.1 {
                Some(value) => Some(value@@),
                None => None,
            };
            let ghost step = DrainStep::Released {
                previous_snapshot, snapshot, incoming, old_epoch, served, observed, notified,
                served_read: _served_read@, recheck_read: _recheck_read@,
                release: _release@, fence: _fence@, recheck,
            };
        }
        proof_with! { |= Ghost((publication, step)) }
        done
    } else {
        proof_decl! { let ghost step = DrainStep::ClaimedElsewhere(_attempt@); }
        proof_with! { |= Ghost((publication, step)) }
        true
    }
}

/// Publishes the registered snapshot with the same ordering the wake recheck uses.
#[inline]
#[verus_spec(
    with -> event: Ghost<Event>
    requires mailbox.wf(), mailbox.shared(),
    ensures event@.occurred(), event@.execution() == execution(),
        event@.kind() matches EventKind::Write { location, seq_cst, .. }
            && location == mailbox.loc() && seq_cst,
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "Verus attaches the mailbox publication event"
)]
pub(super) fn publish_snapshot<T>(mailbox: &Mailbox<T>, snapshot: T) {
    let (_, _, _event, _, _, _) = mailbox.replace_seq_cst_event(snapshot, &mut LocalOrder::begin());
    proof_decl! { let ghost event = _event@.unwrap(); }
    proof_with! { |= Ghost(event) }
    ()
}

verus! {

/// A bounded epoch cannot be missed by the later recheck if its claim saw the held slot.
pub(super) proof fn caught_wake_epoch(
    epoch: &WakeEpoch,
    publication: Event,
    failure: Event,
    release: Event,
    fence: Event,
    served: Event,
    recheck: Event,
    served_value: u64,
    rechecked_value: u64,
    claim_location: CellId,
    published_at: nat,
    failed_source: nat,
    release_at: nat,
    served_source: nat,
    recheck_source: nat,
)
    requires
        publication.occurred(), failure.occurred(), release.occurred(),
        fence.occurred(), recheck.occurred(),
        publication.execution() == execution(), failure.execution() == execution(),
        release.execution() == execution(), fence.execution() == execution(),
        recheck.execution() == execution(),
        publication.kind() == (EventKind::Write {
            location: epoch.location(), timestamp: published_at, seq_cst: true,
        }),
        failure.kind() == (EventKind::FailedCas { location: claim_location, source: failed_source }),
        release.kind() == (EventKind::Write { location: claim_location, timestamp: release_at, seq_cst: false }),
        fence.kind() == EventKind::Fence,
        served.kind() == (EventKind::Load { location: epoch.location(), source: served_source }),
        recheck.kind() == (EventKind::Load { location: epoch.location(), source: recheck_source }),
        sequenced_before(publication, failure),
        sequenced_before(release, fence), sequenced_before(fence, recheck),
        failed_source < release_at,
        epoch.initial() <= served_source <= epoch.initial() + u64::MAX,
        epoch.initial() <= recheck_source <= epoch.initial() + u64::MAX,
        served_value as int == served_source - epoch.initial(),
        rechecked_value as int == recheck_source - epoch.initial(),
    ensures
        published_at <= recheck_source,
        served_value == rechecked_value ==> published_at <= served_source,
{
    recheck_after_publication(
        publication, failure, release, fence, recheck, epoch.location(),
        claim_location, published_at, failed_source, release_at, recheck_source,
    );
}

} // verus!
