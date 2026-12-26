// verus: proven
//! Relaxed sampling of the bounded consumer's actual advertised head.

mod commit;

use super::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    ConsumerPosition, HeadCursor, HeadRight, HeadSample, consumer_fields, head_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalReader, live::live_parts_valid, physical_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::Window;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, consumer_fields, head_fields};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the bounded read carries erased slot and cursor permissions"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(reader): Tracked<&PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>
            -> sample: (Tracked<HeadCursor>, Ghost<HeadSample>)
        requires
            shared.is_bounded(),
            self.loc() == shared.constant().window.head,
            reader.id() == shared.constant().reader,
            !reader@.parked,
            old(view)@.contains(reader@.seen),
        ensures
            sample.0@.at(value),
            sample.1@.word == value,
            sample.1@.at(self.loc(), reader@.published, old(view)@, final(view)@),
            sample.0@.position() == (ConsumerPosition {
                word: self.loc(), first: 2 * reader@.published,
                published_stamp: sample.1@.read.timestamp, limit: 1, completed: 0, pending: false,
            }),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn sc_sample_bounded_head<R: Objective, E: Objective, V>(&self) -> i64 {
        proof_decl! { let tracked cursor; let ghost receipt; }
        let result = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                let ghost key = shared.constant();
                let tracked parts = &live.0.0.0.0;
                let ghost right = HeadRight::from_parts(*parts);
                let ghost before = view@;
                proof {
                    live_parts_valid(key, *live);
                    physical_parts_valid(key, live.0);
                    live.0.1.1.1.0.0.agree(reader);
                    let ghost window = Window::from_parts(live.0.0);
                    Window::original_head(live.0.0);
                    assert(right == window.head);
                    assert(right.word() == parts.0);
                    assert(self.loc() == right.word().loc());
                    right.word().get_timestamp_monotonic(view@, reader@.seen);
                    assert(sees_latest(right.word(), view@, right.tip()));
                }
                let (raw, Ghost(read)) =
                    (self.0).load(Ordering::Relaxed, Tracked(view), Tracked(&parts.0));
                value = raw;
                proof {
                    assert(right.word().hist().contains_timestamp(read.timestamp));
                    assert(read.timestamp == right.tip());
                    assert(right.positions()[right.tip()] == 2 * reader@.published);
                    cursor = HeadCursor { position: ConsumerPosition {
                        word: self.loc(), first: right.positions()[right.tip()],
                        published_stamp: read.timestamp, limit: 1, completed: 0, pending: false,
                    } };
                    assert(cursor.at(raw));
                    receipt = HeadSample {
                        head: right, word: raw, ticket: reader@.published, before, after: view@, read,
                    };
                }
            });
            value
        }};
        proof_with! { |= (Tracked(cursor), Ghost(receipt)) }
        result
    }
}
