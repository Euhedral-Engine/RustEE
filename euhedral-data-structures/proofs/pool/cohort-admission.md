# Cohort pop admission

A pop samples the packed cohort root with an acquire read-modify-write. A
sample with zero available entries can end the pop. A positive sample gives
the expected word for a strong comparison that reserves one entry. The
successful comparison supplies the live record generation and its matching
epoch membership. A reservation takes its reference from the
comparison's current record even when the packed word recurs. The historical
predecessor receipt, when present, retains the record and epoch identities
required for settlement.
[Admission](../../src/pool/banked_lifo/cohort_admission.rs)

The sample records both the load message and the message written by its
read-modify-write. The comparison's failure records the message at its
actual acquire load timestamp. Coherence keeps that timestamp at or after
the sample's store. Persistent messages from the same history agree at the
same timestamp. A failure reads a different packed word, so it must observe
a later change to the root. A strong comparison succeeds when the root
word stays unchanged after the sample. Continued concurrent
updates can keep a particular pop retrying.
[Sampling](../../src/pool/banked_lifo/tagged/cohort/sample.rs) | [Comparison](../../src/pool/banked_lifo/tagged/cohort/update.rs)
