// verus: proven
#![cfg(verus_keep_ghost)]
//! A Remove winner still holding its release right while another caller samples the head.

use super::tagged::{TaggedHead, census::CensusSource, cohort_encoding};
use super::trusted::backings::ReleaseRight;
use super::trusted::inventory::Revision;
use super::trusted::root_records::CohortSample;
use super::trusted::tags::CohortReady;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(
    with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&CohortReady>,
        Tracked(source): Tracked<CensusSource<'_>>, Tracked(right): Tracked<&ReleaseRight>
        -> observation: Tracked<(CohortSample, Ghost<nat>)>
    requires
        head.wf(), ready.instance_id() == head.history_id(),
        source.authority_visible(old(vs)@),
        source.registered(head.record_registry(), head.registered_epochs(),
            head.actor_registration().0, head.capacity(), head.namespace(), head.backing_id(), head.debt_id()),
        right.instance_id() == head.backing_id(), right.value().is_some(),
    ensures
        observation@.0.census.is_some(),
        {
            let ghost census = observation@.0.census.unwrap();
            let ghost actor = observation@.1@;
            let occupation = right.value().unwrap().occupation();
            &&& actor < head.capacity() && !census.parked().dom().contains(actor)
            &&& census.memberships().enrolled().get(actor) == Some(right.key())
            &&& census.memberships().ledger().get(right.key()) == right.value()
            &&& census.second_position(actor) == if Revision::of(census.records()).has_occupation(occupation) {
                Some(occupation)
            } else { None }
            &&& census.second_position(actor).is_some() ==> !census.raw_lanes().dom().contains(actor)
        },
    no_unwind
)]
pub(in crate::pool::banked_lifo) fn completed_member_remains_counted(head: &TaggedHead) -> u64 {
    proof_decl! {
        let tracked source = CensusSource { completed: Some(right), ..source };
        let tracked evidence;
    }
    let word = {
        proof_with! {
            Tracked(vs), Tracked(ready), Tracked(None), Tracked(None), Ghost((0, 0)), Tracked(Some(source)), Tracked(&mut None), Tracked(None)
                => Tracked(evidence)
        }
        head.current()
    };
    proof_decl! {
        let ghost census = evidence.census.unwrap();
        let ghost encoding = cohort_encoding(head.capacity());
        let ghost identity = (head.actor_registration().0, head.actor_registration().1, head.history_id());
        let ghost pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == word
            && census.at(source, identity, head.capacity(), pair.0, evidence.stored);
        let ghost actor = census.project_completed(source, identity, head.capacity(), pair.0, evidence.stored, *right);
    }
    proof_with! { |= Tracked((evidence, Ghost(actor))) }
    word
}
