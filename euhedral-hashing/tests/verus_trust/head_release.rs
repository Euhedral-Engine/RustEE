//! Source check for the queue's checked, shared head-store leaf.

use super::tokens::{Token, tokens};

pub(super) const SOURCE: &str = "euhedral-data-structures/src/queues/sp_access/native/consumer.rs";

const LEAF: &str = "verus! {
    impl QueueWord {
        #[verifier::atomic]
        #[inline(always)]
        pub(super) fn release_head_word(
            &self, value: i64, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(point): Tracked<&mut AtomicPointsTo<i64>>,
        ) -> (write: Ghost<StoreData>)
            requires self.0.loc() == old(point).loc(),
            ensures write@.order == Ordering::Release,
                store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view),
            opens_invariants none
            no_unwind
        {
            self.0.store(value, Ordering::Release, Tracked(view), Tracked(point))
        }
    }
}";

/// Finds the permitted annotation on the one top-level implementation and exact body.
pub(super) fn attribute(source: &[Token]) -> Option<usize> {
    let leaf = tokens(LEAF);
    let mark = leaf.iter().position(|token| token.text == "verifier")?;
    let mut matching = source
        .windows(leaf.len())
        .enumerate()
        .filter(|(_, candidate)| {
            candidate
                .iter()
                .map(|token| &token.text)
                .eq(leaf.iter().map(|token| &token.text))
        });
    let (start, _) = matching.next()?;
    let depth = source[..start]
        .iter()
        .fold(0, |depth, token| match token.text.as_str() {
            "(" | "[" | "{" => depth + 1,
            ")" | "]" | "}" => depth - 1,
            _ => depth,
        });
    (matching.next().is_none() && depth == 0).then_some(start + mark)
}

#[test]
fn the_checked_head_store_is_scoped_to_its_exact_single_release_leaf() {
    use super::rules::{cleanup_effect_problems, proven_problems};
    use super::workspace::workspace;
    use std::fs;

    let source = fs::read_to_string(workspace().join(SOURCE)).unwrap();
    let source_tokens = tokens(&source);
    assert!(proven_problems(SOURCE, &source_tokens, false, true, None).is_empty());
    assert!(cleanup_effect_problems(SOURCE, &source_tokens).is_empty());
    let misplaced = "euhedral-data-structures/src/queues/sp_access/native/other.rs";
    assert!(
        proven_problems(misplaced, &source_tokens, false, true, None)
            .iter()
            .any(|(_, problem)| problem.contains("`verifier::atomic`"))
    );

    let store = "self.0.store(value, Ordering::Release, Tracked(view), Tracked(point))";
    let owner = "impl QueueWord {\n    #[verifier::atomic]";
    assert_eq!(source.matches(store).count(), 1);
    assert_eq!(source.matches(owner).count(), 1);
    for mutant in [
        source.replacen("fn release_head_word(", "fn unrelated(", 1),
        source.replacen(owner, &owner.replace("QueueWord", "OtherWord"), 1),
        format!("mod concealed {{ {source} }}"),
        source.replacen(
            "#[verifier::atomic]\n    #[inline(always)]",
            "#[verifier::atomic]\n    #[inline(never)]",
            1,
        ),
        source.replacen(store, &store.replace("Release", "Relaxed"), 1),
        source.replacen(store, &store.replace(".store(", ".swap("), 1),
        source.replacen(store, &store.replace("self.0", "self.1"), 1),
        source.replacen(store, "Ghost(write)", 1),
        source.replacen(store, &format!("{store}; {store}"), 1),
        source.replacen(store, &format!("let _position = self.loc(); {store}"), 1),
        source.replacen("#[verifier::atomic]", "", 1),
    ] {
        assert_ne!(mutant, source, "the control must change the source");
        let mutant_tokens = tokens(&mutant);
        assert!(
            cleanup_effect_problems(SOURCE, &mutant_tokens)
                .iter()
                .any(|(_, problem)| problem == "queue head store must be one checked Release"),
            "{mutant}"
        );
        if mutant.contains("#[verifier::atomic]") {
            assert!(
                proven_problems(SOURCE, &mutant_tokens, false, true, None)
                    .iter()
                    .any(|(_, problem)| problem.contains("`verifier::atomic`")),
                "{mutant}"
            );
        }
    }

    let publish = "self.release_head_word(value, Tracked(view), Tracked(&mut right.point))";
    assert_eq!(source.matches(publish).count(), 1);
    for mutant in [
        source.replacen(publish, "Ghost(write)", 1),
        source.replacen(publish, &format!("{publish}; {publish}"), 1),
        source.replacen(publish, &format!("{store}; {publish}"), 1),
        source.replacen(
            publish,
            &format!("self.0.load(Ordering::Relaxed, Tracked(view), Tracked(point)); {publish}"),
            1,
        ),
    ] {
        assert_ne!(mutant, source, "the caller control must change the source");
        assert!(
            cleanup_effect_problems(SOURCE, &tokens(&mutant))
                .iter()
                .any(|(_, problem)| problem == "queue head publication must use the shared Release")
        );
    }
}
