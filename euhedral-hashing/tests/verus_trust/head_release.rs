//! Source check for the queue's checked head and slot operations.

use super::tokens::{Token, tokens};

pub(super) const SOURCE: &str = "euhedral-data-structures/src/queues/sp_access/native/consumer.rs";

pub(super) const TAG_SOURCE: &str =
    "euhedral-data-structures/src/queues/chunk/slot_link/tagged_release.rs";

pub(super) const OBSERVE_SOURCE: &str = "euhedral-data-structures/src/queues/chunk/slot_link.rs";

pub(super) const COMPACT_SOURCE: &str = "euhedral-weak-memory/src/atomic_weak/pointer/peek.rs";

const COMPACT_LEAF: &str = "verus! {

impl PAtomicWeakPtr<u8> {
    #[verifier::atomic]
    #[inline(always)]
    pub fn store_for_peek(
        &self, value: *mut u8, Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (publication: Tracked<PeekPublication>)
        requires self.loc() == old(point).loc(),
        ensures
            publication@.recorded_by(*final(point)),
            publication@.value() == value,
            store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                publication@.timestamp(), publication@.message_view()),
        opens_invariants none
        no_unwind
    {
        let Ghost(release) = self.store(value, Ordering::Release, Tracked(view), Tracked(point));
        proof {
            assert(point.hist().contains_timestamp(release.timestamp));
        }
        Tracked(PeekPublication { location: self.loc(), value, release })
    }
}

}";

const OBSERVE_LEAF: &str = r#"verus! {

impl ByteTag {
    #[verifier::atomic]
    #[inline(always)]
    #[allow(clippy::type_complexity, reason = "the receipts erase from the physical access")]
    pub(super) fn observe_link<T>(
        &self, Tracked(point): Tracked<&AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(published): Tracked<Option<&LinkPublication<T, u8>>>,
    ) -> (observed: (u8, (Tracked<Option<LinkHandoff<T>>>, Ghost<LoadData>)))
        requires
            self.loc() == point.loc(),
            published matches Some(release) ==> release.recorded_by(*point),
        ensures
            observed.1.1@.order == Ordering::Acquire,
            load_acquire(*point, old(view)@, final(view)@, observed.0, observed.1.1@.timestamp, observed.1.1@.message_view),
            observed.1.0@.is_some() == (
                published matches Some(release) && observed.1.1@.timestamp == release.receipt().timestamp
            ),
            observed.1.0@ matches Some(handoff) ==> {
                &&& observed.0 == published.unwrap().marker()
                &&& handoff.receipt() == observed.1.1@
                &&& handoff.acquired_from(published.unwrap(), final(view)@)
            },
        opens_invariants none
        no_unwind
    {
        native::observe_byte_link::<T>(&self.atomic, Tracked(point), Tracked(view), Tracked(published))
    }
}

}"#;

const TAG_LEAF: &str = "verus! {

impl ByteTag {
    #[verifier::atomic]
    #[inline(always)]
    pub(in crate::queues::chunk) fn publish_tag(
        &self, Tracked(point): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (written: Tracked<TaggedRelease>)
        requires self.loc() == old(point).loc(),
        ensures written@.records(*final(point)), written@.word() == FULL,
            store_release(*old(point), *final(point), old(view)@, final(view)@, FULL,
                written@.receipt().timestamp, written@.receipt().message_view),
        opens_invariants none
        no_unwind
    {
        let Ghost(receipt) = self.atomic.store(FULL, Ordering::Release, Tracked(view), Tracked(point));
        Tracked(TaggedRelease { location: self.loc(), word: FULL, receipt })
    }
}

}";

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
pub(super) fn attribute(path: &str, source: &[Token]) -> Option<usize> {
    let (body, name, count) = match path {
        SOURCE => (LEAF, "release_head_word", 1),
        COMPACT_SOURCE => (COMPACT_LEAF, "store_for_peek", 1),
        TAG_SOURCE => (TAG_LEAF, "publish_tag", 1),
        // PointerTag retains its own checked implementation.
        OBSERVE_SOURCE => (OBSERVE_LEAF, "observe_link", 2),
        _ => return None,
    };
    let leaf = tokens(body);
    let mark = leaf.iter().position(|token| token.text == "verifier")?;
    let start = super::rules::unconditional_item_start(source, &leaf)?;
    let declarations = source
        .windows(2)
        .filter(|pair| pair[0].text == "fn" && pair[1].text == name);
    (declarations.count() == count).then_some(start + mark)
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

#[test]
fn the_shared_tag_store_publishes_full_once_with_release() {
    use super::rules::{cleanup_effect_problems, proven_problems};
    use super::workspace::workspace;
    use std::fs;

    let source = fs::read_to_string(workspace().join(TAG_SOURCE)).unwrap();
    let store = "self.atomic.store(FULL, Ordering::Release, Tracked(view), Tracked(point))";
    assert_eq!(source.matches(store).count(), 1);
    let checked = tokens(&source);
    assert!(proven_problems(TAG_SOURCE, &checked, false, true, None).is_empty());
    assert!(cleanup_effect_problems(TAG_SOURCE, &checked).is_empty());
    for mutant in [
        source.replacen(store, &store.replace("Release", "Relaxed"), 1),
        source.replacen(store, &store.replace("FULL", "EMPTY"), 1),
        source.replacen(store, &format!("{store}; {store}"), 1),
        source.replacen(store, "Ghost(receipt)", 1),
        source.replacen("fn publish_tag(", "fn unrelated(", 1),
        source.replacen(TAG_LEAF, &format!("#[cfg(any())] {TAG_LEAF}"), 1),
        format!("{source} fn publish_tag() {{}}"),
        format!("mod concealed {{ {source} }}"),
    ] {
        assert_ne!(mutant, source);
        let changed = tokens(&mutant);
        assert!(
            proven_problems(TAG_SOURCE, &changed, false, true, None)
                .iter()
                .any(|(_, issue)| issue.contains("`verifier::atomic`"))
        );
        assert!(
            cleanup_effect_problems(TAG_SOURCE, &changed)
                .iter()
                .any(|(_, issue)| issue == "queue tag store must be one checked FULL Release")
        );
    }
    let caller = "euhedral-data-structures/src/queues/chunk/tagged_payload.rs";
    let source = fs::read_to_string(workspace().join(caller)).unwrap();
    let call = "self.state.publish_tag(Tracked(tag), Tracked(view))";
    assert_eq!(source.matches(call).count(), 1);
    for mutant in [
        source.replacen(call, "Tracked(seal)", 1),
        source.replacen(call, &format!("{call}; {call}"), 1),
        source.replacen(call, "self.state.store(FULL, Ordering::Release)", 1),
    ] {
        assert!(
            cleanup_effect_problems(caller, &tokens(&mutant))
                .iter()
                .any(|(_, issue)| issue.contains("publish_payload must execute"))
        );
    }
}

#[test]
fn the_tagged_front_returns_the_word_from_its_one_acquire() {
    use super::rules::{cleanup_effect_problems, proven_problems};
    use super::workspace::workspace;
    use std::fs;

    let source = fs::read_to_string(workspace().join(OBSERVE_SOURCE)).unwrap();
    let call = "native::observe_byte_link::<T>(&self.atomic, Tracked(point), Tracked(view), Tracked(published))";
    assert_eq!(source.matches(call).count(), 1);
    for mutant in [
        source.replacen(call, &format!("{call}; {call}"), 1),
        source.replacen(call, &format!("let (_, proof) = {call}; (FULL, proof)"), 1),
        source.replacen(call, &call.replace("&self.atomic", "&other.atomic"), 1),
        source.replacen(OBSERVE_LEAF, &format!("#[cfg(any())] {OBSERVE_LEAF}"), 1),
    ] {
        assert_ne!(source, mutant);
        let changed = tokens(&mutant);
        assert!(
            proven_problems(OBSERVE_SOURCE, &changed, false, true, None)
                .iter()
                .any(|(_, issue)| issue.contains("`verifier::atomic`"))
        );
        assert!(
            cleanup_effect_problems(OBSERVE_SOURCE, &changed)
                .iter()
                .any(|(_, issue)| issue == "tagged front must use the checked Acquire")
        );
    }
    let caller = "euhedral-data-structures/src/queues/chunk/slot_link/bounded_consumer.rs";
    let source = fs::read_to_string(workspace().join(caller)).unwrap();
    let call = "self.observe_link::<()>(Tracked(point), Tracked(view), Tracked(None))";
    assert_eq!(source.matches(call).count(), 1);
    for mutant in [
        source.replacen(call, &format!("{call}; {call}"), 1),
        source.replacen(
            call,
            "self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(point))",
            1,
        ),
        source.replacen(
            call,
            &format!("{call}; core::sync::atomic::fence(Ordering::SeqCst)"),
            1,
        ),
        source.replacen(
            call,
            &format!("{call}; self.atomic.fetch_add(0, Ordering::Acquire)"),
            1,
        ),
        source.replacen("observed = raw;", "observed = FULL;", 1),
    ] {
        assert_ne!(source, mutant);
        assert!(
            cleanup_effect_problems(caller, &tokens(&mutant))
                .iter()
                .any(|(_, issue)| issue.contains("bounded slot state must read"))
        );
    }
}

#[test]
fn the_compact_publication_seals_one_release_of_the_given_pointer() {
    use super::rules::{cleanup_effect_problems, proven_problems};
    use super::workspace::workspace;
    use std::fs;

    let source = fs::read_to_string(workspace().join(COMPACT_SOURCE)).unwrap();
    let store = "self.store(value, Ordering::Release, Tracked(view), Tracked(point))";
    let checked = tokens(&source);
    assert!(proven_problems(COMPACT_SOURCE, &checked, false, false, None).is_empty());
    assert!(cleanup_effect_problems(COMPACT_SOURCE, &checked).is_empty());
    assert_eq!(source.matches(store).count(), 1);
    for mutant in [
        source.replacen(store, &store.replace("Release", "Relaxed"), 1),
        source.replacen(store, &store.replace("value", "other"), 1),
        source.replacen(store, &format!("{store}; {store}"), 1),
        source.replacen(store, "Ghost(release)", 1),
        source.replacen("fn store_for_peek(", "fn unrelated(", 1),
        source.replacen(COMPACT_LEAF, &format!("#[cfg(any())] {COMPACT_LEAF}"), 1),
        format!("{source} fn store_for_peek() {{}}"),
        format!("mod concealed {{ {source} }}"),
        source.replacen("#[verifier::atomic]", "", 1),
    ] {
        assert_ne!(mutant, source);
        let changed = tokens(&mutant);
        if mutant.contains("#[verifier::atomic]") {
            assert!(
                proven_problems(COMPACT_SOURCE, &changed, false, false, None)
                    .iter()
                    .any(|(_, issue)| issue.contains("`verifier::atomic`"))
            );
        }
        assert!(
            cleanup_effect_problems(COMPACT_SOURCE, &changed)
                .iter()
                .any(|(_, issue)| issue == "compact peek publication must store once with Release")
        );
    }
    let widened = source.replace(
        "pub fn store_for_peek_in",
        "#[verifier::atomic] pub fn store_for_peek_in",
    );
    assert!(
        proven_problems(COMPACT_SOURCE, &tokens(&widened), false, false, None)
            .iter()
            .any(|(_, issue)| issue.contains("`verifier::atomic`"))
    );
}
