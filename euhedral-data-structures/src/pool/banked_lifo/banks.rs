// verus: proven
//! Guarded fast-head access and rollover.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

use super::fast::FastHead;
use super::gate::BankReader;
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::link::valid_successor;
#[cfg(verus_keep_ghost)]
use super::tagged::{bank_of, in_range, tag};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{ChainEdit, ChainEditResult, owns_write};
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{SeenLink, TaggedPop};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{DependentRead, MarkObservation};
use super::word::{CLOSED, COHORT, END, FROZEN, MAX_READERS};

verus! {

broadcast use group_thread_view_axioms;

impl FastHead {
    pub(super) open spec fn uses_links(&self, links: Seq<NextLink>, ns: int) -> bool {
        &&& links.len() == self.capacity()
        &&& forall|i: int| 0 <= i < links.len() ==> {
            let link = #[trigger] links[i];
            &&& link.wf()
            &&& link.namespace() == ns
            &&& link.capacity() == self.capacity()
            &&& self.tagged.directory().dom().contains(i as nat)
            &&& self.tagged.directory()[i as nat] == (link.loc(), link.history_id())
        }
    }
}

} // verus!

#[verus_verify]
impl FastHead {
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> receipt: Tracked<Option<MarkObservation>>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            match out {
                Ok((word, reader)) => receipt@.is_some()
                    && self.ready_for_pop(&reader, word, receipt@.unwrap())
                    && receipt@.unwrap().element().1.carries_links(final(vs)@),
                Err(word) => receipt@.is_none() && in_range(word, self.capacity()) && tag(word) == COHORT,
            },
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace()]
        no_unwind
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn guard_current(&self) -> Result<(u64, BankReader<'_>), u64> {
        proof_decl! {
            let ghost initial = vs@;
            let tracked _initial;
        }
        let mut expected = {
            proof_with! { Tracked(&mut *vs), Tracked(None) => Tracked(_initial) }
            self.tagged.load()
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.wf(), in_range(expected, self.capacity()),
                initial == old(vs)@, vs@.contains(initial),
        ))]
        'attempt: loop {
            proof! { assert((expected >> 32) <= u32::MAX as u64) by (bit_vector); }
            let current_tag = (expected >> 32) as u32;
            if current_tag == COHORT {
                return {
                    proof_with! { |= Tracked(None) }
                    Err(expected)
                };
            }
            if current_tag == FROZEN {
                proof_with! { Tracked(&mut *vs) }
                self.change_bank(expected);
                proof_decl! { let ghost _observed; }
                expected = {
                    proof_with! { Tracked(&mut *vs) => Ghost(_observed) }
                    self.tagged.sample()
                };
                continue;
            }
            let bank = current_tag & 1;
            proof! { assert(bank < 2) by (bit_vector) requires bank == current_tag & 1,; }
            let gate = &self.banks[bank as usize];
            let mut state = {
                proof_with! { Tracked(&mut *vs) }
                gate.load()
            };
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    initial == old(vs)@,
                    vs@.contains(initial),
                    in_range(expected, self.capacity()),
                    current_tag == tag(expected) && current_tag < FROZEN,
                    bank == current_tag & 1,
                    bank < 2,
                    *gate == self.banks[bank as int],
            ))]
            loop {
                if state & CLOSED != 0 {
                    proof_decl! { let ghost _observed; }
                    expected = {
                        proof_with! { Tracked(&mut *vs) => Ghost(_observed) }
                        self.tagged.sample()
                    };
                    continue 'attempt;
                }
                if state == MAX_READERS {
                    proof_with! { Tracked(&mut *vs) }
                    self.use_fallback(expected);
                    proof_decl! { let ghost _observed; }
                    expected = {
                        proof_with! { Tracked(&mut *vs) => Ghost(_observed) }
                        self.tagged.sample()
                    };
                    continue 'attempt;
                }
                proof! {
                    assert(state < MAX_READERS) by (bit_vector)
                        requires state & 0x8000_0000_0000_0000u64 == 0,
                            state != 0x7fff_ffff_ffff_ffffu64,;
                }
                let attempt = {
                    proof_with! { Tracked(&mut *vs) }
                    gate.try_enter(state)
                };
                match attempt {
                    Ok(reader) => {
                        // The first load chose a bank. This load chooses the head to dereference.
                        proof_decl! { let tracked stamp; }
                        let fresh = {
                            proof_with! { Tracked(&mut *vs) => Tracked(stamp) }
                            self.load_for_reader(&reader)
                        };
                        proof! { assert((fresh >> 32) <= u32::MAX as u64) by (bit_vector); }
                        let fresh_tag = (fresh >> 32) as u32;
                        if fresh_tag < FROZEN && fresh_tag & 1 == bank {
                            proof! { assert(self.ready_for_pop(&reader, fresh, stamp)); }
                            proof_decl! { let tracked receipt = Some(stamp); }
                            return {
                                proof_with! { |= Tracked(receipt) }
                                Ok((fresh, reader))
                            };
                        }
                        proof_with! { Tracked(&mut *vs) }
                        reader.release();
                        proof_decl! { let ghost _observed; }
                        expected = {
                            proof_with! { Tracked(&mut *vs) => Ghost(_observed) }
                            self.tagged.sample()
                        };
                        continue 'attempt;
                    }
                    Err(actual) => state = actual,
                }
            }
        }
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Ghost(links_ns): Ghost<int>
            -> replaced: Tracked<Option<TaggedPop>>
        requires
            self.wf(),
            self.uses_links(links@, links_ns),
        ensures
            final(vs)@.contains(old(vs)@),
            match out {
                Ok(Some(slot)) => {
                    &&& replaced@.is_some()
                    &&& slot < self.capacity()
                    &&& replaced@.unwrap().slot == slot
                    &&& valid_successor(replaced@.unwrap().seen.receipt.element().1, self.capacity())
                    &&& replaced@.unwrap().seen.point.loc() == links@[slot as int].loc()
                    &&& replaced@.unwrap().seen.receipt.instance_id() == links@[slot as int].history_id()
                    &&& replaced@.unwrap().seen.witnessed()
                    &&& replaced@.unwrap().effect.popped().is_some()
                    &&& {
                        let owner = replaced@.unwrap().effect.popped().unwrap();
                        let seen = replaced@.unwrap().seen;
                        &&& owns_write(self.tagged.directory(), slot as nat, owner, final(vs)@)
                        &&& owner.publication().id == links@[slot as int].history_id()
                        &&& owner.publication().point.loc() == links@[slot as int].loc()
                        &&& owner.write.value().at == seen.load.timestamp
                        &&& owner.write.value().successor == seen.receipt.element().1
                    }
                },
                Ok(None) => replaced@.is_none(),
                Err(cohort) =>
                    replaced@.is_none() && in_range(cohort, self.capacity()) && tag(cohort) == COHORT,
            },
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace(), links_ns]
        no_unwind
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn pop_tagged(&self, links: &[NextLink]) -> Result<Option<u32>, u64> {
        proof_decl! { let ghost initial = vs@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                initial == old(vs)@,
                vs@.contains(initial),
                self.uses_links(links@, links_ns),
        ))]
        loop {
            proof_decl! { let tracked admission; }
            let current = {
                proof_with! { Tracked(&mut *vs) => Tracked(admission) }
                self.guard_current()
            };
            let (word, reader) = match current {
                Ok(current) => current,
                Err(cohort) => {
                    return {
                        proof_with! { |= Tracked(None) }
                        Err(cohort)
                    };
                }
            };
            proof! {
                let bank = tag(word) & 1;
                assert(bank < 2) by (bit_vector) requires bank == tag(word) & 1,;
                assert(reader.namespace() == self.banks[0].namespace() || reader.namespace() == self.banks[1].namespace());
            }
            let index = word & u32::MAX as u64;
            proof! {
                assert(index <= u32::MAX as u64) by (bit_vector)
                    requires index == word & 0xffff_ffffu64,;
                assert(index as u32 == word as u32) by (bit_vector)
                    requires index == word & 0xffff_ffffu64,;
            }
            let slot = index as u32;
            if slot == END {
                proof_decl! { let ghost _sample; }
                let confirmed = {
                    proof_with! { Tracked(&mut *vs) => Ghost(_sample) }
                    self.tagged.sample()
                };
                proof_with! { Tracked(&mut *vs) }
                reader.release();
                if confirmed == word {
                    return {
                        proof_with! { |= Tracked(None) }
                        Ok(None)
                    };
                }
                continue;
            }
            let link = &links[slot as usize];
            proof_decl! {
                let tracked observed;
                let ghost read_view = vs@;
            }
            let next = {
                proof_with! { Tracked(&mut *vs) => Tracked(observed) }
                link.load()
            };
            proof_decl! {
                let tracked stamp = admission.tracked_unwrap();
                let tracked copied = observed.duplicate();
                let tracked changed_at;
            }
            proof! {
                let publication = stamp.element().1.successor.unwrap();
                publication.point.get_timestamp_loc(observed.point, read_view);
            }
            let changed = {
                proof_with! { Tracked(&mut *vs), Tracked(stamp), Tracked(copied), Ghost(read_view) => Tracked(changed_at) }
                self.replace_guarded(&reader, word, next)
            };
            proof_with! { Tracked(&mut *vs) }
            reader.release();
            if changed {
                proof_decl! {
                    let tracked effect = changed_at.1;
                    let ghost owner = effect.popped().unwrap();
                    let ghost published = changed_at.0@.1;
                    owner.publication().preserve(published, vs@);
                    let tracked replaced = Some(TaggedPop { slot, revision: changed_at.0@.0.unwrap(), seen: observed, effect });
                }
                return {
                    proof_with! { |= Tracked(replaced) }
                    Ok(Some(slot))
                };
            }
        }
    }

    #[verus_spec(changed =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Tracked(seen): Tracked<SeenLink>, Ghost(read_view): Ghost<ThreadView>
            -> result: Tracked<(Ghost<(Option<nat>, ThreadView)>, ChainEditResult)>
        requires
            self.wf(), self.ready_for_pop(_reader, expected, stamp),
            slot == END || slot < self.capacity(),
            ChainEdit::Pop(seen, read_view).valid(self.tagged.directory(), old(vs)@, expected as u32, slot,
                stamp.element().1.successor),
        ensures
            final(vs)@.contains(old(vs)@),
            changed == result@.0@.0.is_some(),
            final(vs)@.contains(result@.0@.1),
            changed ==> result@.0@.0 == Some(stamp.element().1.revision),
            result@.1.describes(ChainEdit::Pop(seen, read_view), changed, expected as u32, self.tagged.directory(), result@.0@.1),
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace()]
        no_unwind
    )]
    pub(super) fn replace_guarded(
        &self,
        _reader: &BankReader<'_>,
        expected: u64,
        slot: u32,
    ) -> bool {
        proof_decl! {
            let tracked dependency = DependentRead { lease: _reader.lease(), observation: stamp };
            let tracked edit = ChainEdit::Pop(seen, read_view);
            let tracked result;
        }
        proof! {
            let bank = tag(expected) & 1;
            assert(bank < 2) by (bit_vector) requires bank == tag(expected) & 1,;
            assert(bank_of(self.tagged.banks(), expected) == dependency.lease.instance_id());
        }
        let changed = {
            proof_with! { Tracked(vs), Tracked(Some(dependency)), Tracked(edit) => Tracked(result) }
            self.advance(expected, slot)
        };
        proof_with! { |= Tracked(result) }
        changed
    }
}
