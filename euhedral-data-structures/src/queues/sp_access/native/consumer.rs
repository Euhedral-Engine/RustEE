// verus: proven
//! Native consumer head reads, cursor updates, and releases.

use super::QueueWord;
use crate::queues::queue_utils::INCREMENT;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    BoundaryHead, ConsumerPosition, EntryRight, HeadCursor, HeadFloor, HeadRight, consumer_fields,
    head_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    exact_ticket_backstep, exact_wrapping_credit, published_latest, represents, sees_latest,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_relaxed, store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {
broadcast use {group_view_history, head_fields, consumer_fields};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(right): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(limit): Ghost<u64> -> read: (Tracked<HeadCursor>, Ghost<LoadData>)
        requires
            self.loc() == right.word().loc(),
            right.valid(),
            sees_latest(right.word(), old(view)@, right.tip()),
        ensures
            read.1@.order == Ordering::Relaxed,
            read.1@.timestamp == right.tip(),
            load_relaxed(right.word(), old(view)@, final(view)@, value, read.1@.timestamp, read.1@.message_view),
            sees_latest(right.word(), final(view)@, right.tip()),
            read.0@.current_for(*right),
            read.0@.at(value),
            read.0@.position() == (ConsumerPosition {
                word: self.loc(), first: right.positions()[right.tip()], published_stamp: right.tip(),
                limit, completed: 0, pending: false,
            }),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_load_head(&self) -> i64 {
        proof_decl! { let ghost observed; }
        let value = {
            proof_with! { Tracked(&right.point), Tracked(view), Ghost(right.tip@) => Ghost(observed) }
            self.load_latest_relaxed()
        };
        proof_decl! {
            let tracked cursor = HeadCursor { position: ConsumerPosition {
                word: self.loc(), first: right.logical@[right.tip@], published_stamp: right.tip@,
                limit, completed: 0, pending: false,
            } };
        }
        proof_with! { |= (Tracked(cursor), Ghost(observed)) }
        value
    }

    #[inline(always)]
    #[verus_spec(more =>
        with Tracked(cursor): Tracked<&HeadCursor>
        requires
            cursor.valid(),
            !cursor.position().pending,
            cursor.position().completed == total,
            cursor.position().limit == limit,
        ensures
            more == (total < limit),
            !more ==> cursor.position().completed == cursor.position().limit,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_continue(total: u64, limit: u64) -> bool {
        total < limit
    }

    #[inline(always)]
    #[verus_spec(next =>
        with Tracked(cursor): Tracked<&mut HeadCursor>
        requires
            old(cursor).at(ticket),
            !old(cursor).position().pending,
            old(cursor).position().completed < old(cursor).position().limit,
        ensures
            final(cursor).at(next),
            final(cursor).position().logical() == old(cursor).position().logical() + INCREMENT,
            final(cursor).position() == (ConsumerPosition {
                completed: if PENDING { old(cursor).position().completed } else { (old(cursor).position().completed + 1) as u64 },
                pending: PENDING,
                ..old(cursor).position()
            }),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_advance<const PENDING: bool>(ticket: i64) -> i64 {
        proof! {
            assert(INCREMENT == 2) by (compute);
            let logical = cursor.position.logical();
            exact_wrapping_credit(ticket, ticket, INCREMENT, logical, logical);
            cursor.position = ConsumerPosition {
                completed: if PENDING { cursor.position.completed } else { (cursor.position.completed + 1) as u64 },
                pending: PENDING,
                ..cursor.position
            };
        }
        ticket.wrapping_add(INCREMENT)
    }

    #[inline(always)]
    #[verus_spec(accepted =>
        with Tracked(cursor): Tracked<&mut HeadCursor>
        requires
            old(cursor).valid(),
            old(cursor).position().pending,
            old(cursor).position().completed == total,
        ensures
            final(cursor).valid(),
            accepted == total + 1,
            final(cursor).position().logical() == old(cursor).position().logical(),
            final(cursor).position() == (ConsumerPosition {
                completed: accepted,
                pending: false,
                ..old(cursor).position()
            }),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_accept(total: u64) -> u64 {
        let accepted = total + 1;
        proof! {
            cursor.position = ConsumerPosition { completed: accepted, pending: false, ..cursor.position };
        }
        accepted
    }

    #[inline(always)]
    #[verus_spec(restored =>
        with Tracked(cursor): Tracked<&mut HeadCursor>
        requires old(cursor).at(ticket), old(cursor).position().pending,
        ensures
            final(cursor).at(restored),
            final(cursor).position() == (ConsumerPosition { pending: false, ..old(cursor).position() }),
            final(cursor).position().logical() == old(cursor).position().logical() - INCREMENT,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_restore(ticket: i64) -> i64 {
        proof! {
            assert(INCREMENT == 2) by (compute);
            exact_ticket_backstep(ticket, cursor.position.logical());
            cursor.position = ConsumerPosition { pending: false, ..cursor.position };
        }
        ticket.wrapping_sub(INCREMENT)
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cursor): Tracked<HeadCursor> -> publication: Ghost<(HeadFloor, StoreData)>
        requires
            self.loc() == old(right).word().loc(),
            cursor.current_for(*old(right)),
            cursor.at(value),
            !cursor.position().pending,
            sees_latest(old(right).word(), old(view)@, old(right).tip()),
        ensures
            final(right).valid(),
            final(right).word().loc() == self.loc(),
            final(right).positions() == old(right).positions().insert(publication@.0.stamp, cursor.position().logical()),
            old(right).tip() < publication@.0.stamp == final(right).tip(),
            publication@.0.matches(*final(right)),
            publication@.0.position == cursor.position().logical(),
            publication@.0.seen == final(view)@,
            publication@.1.order == Ordering::Release,
            publication@.1.timestamp == publication@.0.stamp,
            store_release(old(right).word(), final(right).word(), old(view)@, final(view)@,
                value, publication@.1.timestamp, publication@.1.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the head receipt with unit"
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the head receipt"
    )]
    pub(in crate::queues) fn sc_publish_head(&self, value: i64) {
        proof_decl! { let ghost output; }
        {
            proof_with! { Tracked(right), Tracked(view), Ghost(cursor.position.logical()) => Ghost(output) }
            self.publish_head(value)
        };
        proof_with! { |= Ghost(output) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(position): Ghost<int> -> publication: Ghost<(HeadFloor, StoreData)>
        requires
            self.loc() == old(right).word().loc(),
            old(right).valid(),
            old(right).positions()[old(right).tip()] <= position,
            represents(value, position),
            position % 2 == 0,
            old(right).word().get_timestamp(old(view)@).is_some(),
            old(right).tip() <= old(right).word().get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(right).word().loc() == self.loc(),
            final(right).positions() == old(right).positions().insert(publication@.0.stamp, position),
            old(right).tip() < publication@.0.stamp == final(right).tip(),
            publication@.0.matches(*final(right)),
            publication@.0.position == position,
            publication@.0.seen == final(view)@,
            publication@.1.order == Ordering::Release,
            publication@.1.timestamp == publication@.0.stamp,
            store_release(old(right).word(), final(right).word(), old(view)@, final(view)@, value,
                publication@.1.timestamp, publication@.1.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the head receipt with unit"
    )]
    fn publish_head(&self, value: i64) {
        proof_decl! { let ghost publication; }
        verus_exec_expr! {{
            let ghost prior = *right;
            let Ghost(write) = self.0.store(value, Ordering::Release, Tracked(view), Tracked(&mut right.point));
            proof {
                assert(prior.tip@ < write.timestamp);
                right.logical = Ghost(prior.logical@.insert(write.timestamp, position));
                right.tip = Ghost(write.timestamp);
                assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                    implies stamp <= write.timestamp by {
                    if stamp != write.timestamp {
                        assert(prior.point.hist().contains_timestamp(stamp));
                    }
                }
                assert(right.logical@.dom() =~= right.point.hist().dom());
                assert forall|stamp: nat| #[trigger] right.logical@.contains_key(stamp) implies {
                    &&& represents(right.point.hist().value(stamp), right.logical@[stamp])
                    &&& right.logical@[stamp] % 2 == 0
                } by {
                    if stamp != write.timestamp {
                        assert(prior.logical@.contains_key(stamp));
                    }
                }
                assert forall|older: nat, newer: nat|
                    #![trigger right.logical@[older], right.logical@[newer]]
                    older <= newer && right.logical@.contains_key(older)
                    && right.logical@.contains_key(newer) implies
                        right.logical@[older] <= right.logical@[newer] by {
                    if older != write.timestamp {
                        if newer == write.timestamp {
                            assert(prior.logical@.contains_key(older));
                            assert(prior.point.hist().contains_timestamp(older));
                            assert(older <= prior.tip@);
                            assert(prior.logical@[older] <= prior.logical@[prior.tip@]);
                        } else {
                            assert(prior.logical@.contains_key(older));
                            assert(prior.logical@.contains_key(newer));
                            assert(prior.logical@[older] <= prior.logical@[newer]);
                        }
                    } else {
                        assert(right.point.hist().contains_timestamp(newer));
                        assert(newer <= write.timestamp);
                        assert(newer == write.timestamp);
                    }
                }
                let floor = HeadFloor { head: self.loc(), stamp: write.timestamp, position, seen: view@ };
                publication = (floor, write);
            }
        }};
        proof_with! { |= Ghost(publication) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cursor): Tracked<&mut HeadCursor>, Tracked(entry): Tracked<&EntryRight>
            -> publication: (Tracked<BoundaryHead>, Ghost<StoreData>)
        requires
            self.loc() == old(right).word().loc(),
            old(cursor).current_for(*old(right)),
            old(cursor).at(value),
            !old(cursor).position().pending,
            entry.valid(),
            entry.owner().is_some() ==> entry.owner() == Some(self.loc()),
            old(cursor).position().logical() == entry.start(),
            sees_latest(old(right).word(), old(view)@, old(right).tip()),
        ensures
            final(right).valid(),
            final(cursor).at(value),
            final(cursor).current_for(*final(right)),
            final(cursor).position() == (ConsumerPosition {
                published_stamp: publication.1@.timestamp, ..old(cursor).position()
            }),
            final(right).word().loc() == self.loc(),
            final(right).positions() == old(right).positions().insert(publication.0@.floor().stamp, old(cursor).position().logical()),
            old(right).tip() < publication.0@.floor().stamp == final(right).tip(),
            publication.0@.activation() == entry.activation(),
            publication.0@.floor().matches(*final(right)),
            publication.0@.floor().position == old(cursor).position().logical(),
            publication.0@.floor().seen == final(view)@,
            publication.1@.order == Ordering::Release,
            publication.1@.timestamp == publication.0@.floor().stamp,
            store_release(old(right).word(), final(right).word(), old(view)@, final(view)@, value,
                publication.1@.timestamp, publication.1@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the boundary receipt with unit"
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the head write receipt"
    )]
    pub(in crate::queues) fn publish_boundary(&self, value: i64) {
        proof_decl! { let ghost output; }
        {
            proof_with! { Tracked(right), Tracked(view), Ghost(cursor.position.logical()) => Ghost(output) }
            self.publish_head(value)
        };
        proof! {
            cursor.position = ConsumerPosition { published_stamp: output.1.timestamp, ..cursor.position };
        }
        proof_decl! { let tracked boundary = BoundaryHead::new(entry.activation(), output.0); let ghost write = output.1; }
        proof_with! { |= (Tracked(boundary), Ghost(write)) }
        ()
    }
}
