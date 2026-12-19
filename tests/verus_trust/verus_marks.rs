//! What marks Verus code: a cfg predicate that names Verus or negates it, and a file that holds `verus!`,
//! `#[verus_verify]` or `#[verus_spec]`.

use super::items::group;
use super::tokens::{Token, is};

/// Whether a cfg predicate (the tokens of its group) names Verus: `verus_keep_ghost`, `verus_keep_ghost_body` (set
/// while Verus checks bodies, not while it compiles them) or `feature = "verus"`.
pub(super) fn names_verus(predicate: &[Token]) -> bool {
    predicate.iter().any(|t| {
        matches!(
            t.text.as_str(),
            "verus_keep_ghost" | "verus_keep_ghost_body" | "@verus"
        )
    })
}

/// Whether a cfg predicate holds a `not(..)` of Verus: the plain build compiles what it gates and Verus does not.
pub(super) fn negates_verus(predicate: &[Token]) -> bool {
    (0..predicate.len()).any(|k| {
        predicate[k].text == "not"
            && is(predicate, k + 1, "(")
            && names_verus(group(predicate, k + 1))
    })
}

/// Whether a file holds code Verus verifies: `verus!`, `#[verus_verify]` or `#[verus_spec]`.
pub(super) fn holds_verus_code(tokens: &[Token]) -> bool {
    (0..tokens.len()).any(|k| {
        (is(tokens, k, "verus") && is(tokens, k + 1, "!"))
            || is(tokens, k, "verus_verify")
            || is(tokens, k, "verus_spec")
    })
}
