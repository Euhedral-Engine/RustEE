// verus: proven
//! Guarded fast-head access and rollover.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

use super::fast::FastHead;
use super::gate::BankReader;
#[cfg(verus_keep_ghost)]
use super::tagged::{bank_of, in_range, tag};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{DependentRead, MarkObservation};
#[cfg(verus_keep_ghost)]
use super::word::END;
use super::word::{CLOSED, COHORT, FROZEN, MAX_READERS};

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[verus_verify]
impl FastHead {
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> receipt: Tracked<Option<MarkObservation>>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            match out {
                Ok((word, reader)) => receipt@.is_some() && self.ready_for_pop(&reader, word, receipt@.unwrap()),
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

    #[verus_spec(changed =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>
            -> result: Ghost<Option<nat>>
        requires self.wf(), self.ready_for_pop(_reader, expected, stamp),
            slot == END || slot < self.capacity(),
        ensures
            final(vs)@.contains(old(vs)@),
            changed == result@.is_some(),
            changed ==> result@ == Some(stamp.element().1.revision),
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
            let ghost result;
        }
        proof! {
            let bank = tag(expected) & 1;
            assert(bank < 2) by (bit_vector) requires bank == tag(expected) & 1,;
            assert(bank_of(self.tagged.banks(), expected) == dependency.lease.instance_id());
        }
        let changed = {
            proof_with! { Tracked(vs), Tracked(Some(dependency)) => Ghost(result) }
            self.advance(expected, slot)
        };
        proof_with! { |= Ghost(result) }
        changed
    }
}
