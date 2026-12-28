//! A failed update's history also describes a load. Audit the operation and its callers separately.

use std::collections::BTreeMap;

use super::rules::{method_sha, unconditional_private_module, unique_item_body, unique_item_start};
use super::sha256::sha256;
use super::tokens::{Token, tokens};
use super::workspace::Source;

const ROOT: &str = "euhedral-data-structures/src/queues/";
const CLAIM: &str = "consumer_claim.rs";
const RECEIPT: &str = "consumer_claim/receipt.rs";
const TEARDOWN: &str = "consumer_claim/teardown.rs";
const ROLES: &str = "role_access.rs";
const HANDLES: &str = "queue/role_types/handle_assembly.rs";

// A helper anywhere in this module could construct a refusal from its private fields.
const RECEIPT_SHA: &str = "e42b96bba0ee7f048ca2273636493eea67ade33cb1e806646a496a046ece3f85";

// Withdrawal opens the private flag invariant. As a sibling of receipt it can also see both mint methods.
const TEARDOWN_SHA: &str = "0e276db68a74abc900ce3b07ac67df8cdaf4413e1cbcf152e4dfef12b12c0df4";

const MOUNTS: &[(&str, &[&str])] = &[
    (
        "mod.rs",
        &[
            "mod consumer_claim;",
            "mod role_access;",
            "pub mod queue;",
            "mod core;",
        ],
    ),
    ("queue.rs", &["pub(super) mod role_types;"]),
    ("queue/role_types.rs", &["mod handle_assembly;"]),
    ("core.rs", &["pub(super) mod assembly;"]),
    ("core/assembly.rs", &["mod bounded_protocol;"]),
    (
        CLAIM,
        &["mod receipt;", "pub(in crate::queues) mod teardown;"],
    ),
];

// Keep the proof bindings in the pins so a second receipt cannot replace the CAS observation.
const METHODS: &[(&str, &str, &str)] = &[
    (
        CLAIM,
        "try_acquire",
        "598d40fbbfe23b40df4e8bee642844941e36d7f25758b9db49de2c0aedd228eb",
    ),
    (
        CLAIM,
        "try_acquire_inner",
        "44575cb7423d48cbe44b3b67535290316ca1c55101fe80d495a008d58a76bba4",
    ),
    (
        CLAIM,
        "roles_disjoint",
        "9c973b24433f04aea1018e38374808adba17fc3bcef713388d52b4c556f1435f",
    ),
    (
        ROLES,
        "producer",
        "a800c717f2da3b9ff0b16963575fce00eece8ebb5ecb9d4f2e1401947c7eda01",
    ),
    (
        ROLES,
        "consumer",
        "d059ff69173073a13b66142ef5c6287b130d3fca38aa5b7e648b8854795c6574",
    ),
    (
        ROLES,
        "try_take",
        "576fcab3eb235c5162211ca45d885fa4663ffd77585ac159e156a83481a78ece",
    ),
    (
        "core/assembly.rs",
        "role_flags",
        "7234a4b04b2e9cb0645aba5feda718f3dabdfd5e4a1a7320d0a9dc15c39206cc",
    ),
    (
        "core/assembly/bounded_protocol.rs",
        "reader_enrollment",
        "dc436139f7ee3f8a1273fa838a533a17e35f24a0474246012d294f93341cc5e6",
    ),
    (
        "core/assembly/bounded_protocol.rs",
        "writer_enrollment",
        "e810a23ff26ab30425a3e1418ea14fd458fd0c26b8acdb211b4c693b2ded05be",
    ),
    (
        HANDLES,
        "producer_handle",
        "092c4daddd52d64b0a4bac7e16fe9ef839db4d3c21c31ac314e810ed6695f677",
    ),
    (
        HANDLES,
        "consumer_handle",
        "9ab49eb2768dd81726cc74f87a1e3c71e1ecd75227577edf934c64b4716b8c8e",
    ),
    (
        HANDLES,
        "acquire_producer",
        "93a62adb50871755268d4b059f3ab2f39665685394a9dbfeb701e73d69584268",
    ),
    (
        HANDLES,
        "acquire_consumer",
        "9a7b4102894dff5c9e6a3148a0276f17d9be27bff8a9476a5cd397fbd158d5e7",
    ),
    (
        HANDLES,
        "try_issue_producer",
        "e4a5e2cb5adb82a23c2a83fad1752765394ef5fdfb8baafd5841dba1fec25f71",
    ),
    (
        HANDLES,
        "try_issue_consumer",
        "822194051278daf49d65902c966f15ab34c0bbac7f02be2d324b8ccd88578c26",
    ),
    (
        HANDLES,
        "try_producer",
        "754348fb06c4b3d572ed4699ae2d0e5c9b52f6f4a471af3ecd91814f3505aff8",
    ),
    (
        HANDLES,
        "try_consumer",
        "fb173edf38b3cbfe2f8e30685641b8dc821eaa31143159e856b2880e831bc9a5",
    ),
];

fn owner(name: &str, method: &str) -> &'static str {
    match (name, method) {
        (CLAIM, _) => "impl QueueClaim {",
        (ROLES, "try_take") => "#[verus_verify] impl RoleFlag {",
        (ROLES, _) => "impl RoleFlags {",
        (HANDLES, "try_consumer") => {
            "#[verus_verify] impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Single, S> {"
        }
        (HANDLES, "try_producer") => {
            "#[verus_verify] impl<T, C: Role, S: SlotStorage<T>> Queue<T, Single, C, S> {"
        }
        (HANDLES, _) => {
            "#[verus_verify] impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {"
        }
        ("core/assembly.rs", _) => "#[verus_verify] impl<T, S: SlotStorage<T>> Core<T, S> {",
        _ => "verus! { impl<T, S: SlotStorage<T>> Core<T, S> {",
    }
}

fn occurs_once(source: &[Token], expected: &str) -> bool {
    unique_item_start(source, &tokens(expected)).is_some()
}

pub(super) fn problems(sources: &[Source], tokenized: &[Vec<Token>]) -> Vec<String> {
    let files = sources
        .iter()
        .zip(tokenized)
        .filter_map(|(file, words)| {
            Some((
                file.path.strip_prefix(ROOT)?,
                (&file.text, words.as_slice()),
            ))
        })
        .collect::<BTreeMap<_, _>>();
    if !files.contains_key("mod.rs") && !files.contains_key(CLAIM) && !files.contains_key(HANDLES) {
        return Vec::new();
    }
    let mut problems = Vec::new();
    let mut report =
        |file: &str, error: &str| problems.push(format!("{ROOT}{file}:1: role checkout: {error}"));
    for &(name, mounts) in MOUNTS {
        for mount in mounts {
            if !files
                .get(name)
                .is_some_and(|(_, words)| unconditional_private_module(words, mount))
            {
                report(name, &format!("expected unconditional {mount}"));
            }
        }
    }
    if !files
        .get(RECEIPT)
        .is_some_and(|(source, _)| sha256(source.as_bytes()) == RECEIPT_SHA)
    {
        report(
            RECEIPT,
            "private receipt construction differs from the audited source",
        );
    }
    if !files
        .get(TEARDOWN)
        .is_some_and(|(source, _)| sha256(source.as_bytes()) == TEARDOWN_SHA)
    {
        report(TEARDOWN, "role withdrawal differs from the audited source");
    }
    // Only this parent and its two pinned children can call the pub(super) constructors.
    if !files.get(CLAIM).is_some_and(|(_, words)| {
        words.iter().filter(|word| word.text == "mod").count() == 2
            && words.iter().filter(|word| word.text == "mint").count() == 2
            && occurs_once(words, "FlagReleased::mint(")
            && occurs_once(words, "FlagRefused::mint(")
            && occurs_once(words, "struct QueueClaim { native: PAtomicWeakBool,")
            && occurs_once(words, "use euhedral_weak_memory::atomic_weak::{ AtomicHistory, AtomicPointsTo, PAtomicWeakBool, StoreData, UpdateData, };")
    }) {
        report(CLAIM, "expected the native flag and one mint site per receipt");
    }
    if !files.get(ROLES).is_some_and(|(_, words)| {
        occurs_once(words, "struct RoleFlag(QueueClaim);")
            && occurs_once(
                words,
                "use super::consumer_claim::{Checkout, Claim, QueueClaim};",
            )
    }) {
        report(ROLES, "the role must project the native QueueClaim");
    }
    // An extension trait on Arc can take precedence over an inherent Core method.
    for (&name, (_, words)) in &files {
        for pair in words.windows(2) {
            if pair[0].text != "fn" {
                continue;
            }
            let expected = match pair[1].text.as_str() {
                "role_flags" => "core/assembly.rs",
                "reader_enrollment" | "writer_enrollment" => "core/assembly/bounded_protocol.rs",
                _ => continue,
            };
            if name != expected {
                report(name, &format!("unexpected projection {}", pair[1].text));
            }
        }
    }
    for &(name, method, pin) in METHODS {
        let before_brace =
            matches!(method, "try_acquire" | "try_acquire_inner").then_some("no_unwind");
        let digest = files.get(name).and_then(|(source, words)| {
            let implementation = unique_item_body(words, owner(name, method))?;
            if !occurs_once(implementation, &format!("fn {method}")) {
                return None;
            }
            method_sha(
                &source.lines().collect::<Vec<_>>(),
                words,
                method,
                before_brace,
            )
        });
        if digest.as_deref() != Some(pin) {
            report(
                name,
                &format!("{method} differs from the audited single strong CAS path"),
            );
        }
    }
    problems
}

#[test]
fn both_single_roles_forward_one_strong_checkout_and_its_refusal() {
    use super::read_workspace;

    const CAS: &str = "self.native.compare_exchange(
                false, true, Ordering::Acquire, Ordering::Relaxed,
                Tracked(view), Tracked(&mut points),
            )";
    const MINT: &str =
        "FlagRefused::mint(&authority, points_before, points, view_before, view@, update)";
    let (_, _, mut files) = read_workspace();
    files.retain(|file| file.path.starts_with(ROOT));
    let mut words: Vec<_> = files.iter().map(|file| tokens(&file.text)).collect();
    assert!(problems(&files, &words).is_empty());
    for (name, before, after, expected) in [
        (CLAIM, CAS, "(Err(true), Ghost(fake))", "try_acquire"),
        (CLAIM, CAS, &format!("{{ {CAS}; {CAS} }}"), "try_acquire"),
        (
            CLAIM,
            CAS,
            &CAS.replace("compare_exchange", "compare_exchange_weak"),
            "try_acquire",
        ),
        (
            CLAIM,
            CAS,
            &CAS.replace("Ordering::Acquire", "Ordering::Relaxed"),
            "try_acquire",
        ),
        (
            CLAIM,
            "let acquired: bool;",
            "if self.native.load(Ordering::Relaxed) { return busy; } let acquired: bool;",
            "try_acquire",
        ),
        (
            CLAIM,
            "acquired = matches!(result, Ok(_));",
            "acquired = false;",
            "try_acquire",
        ),
        (
            CLAIM,
            MINT,
            &format!("{{ let tracked extra = {MINT}; {MINT} }}"),
            "one mint site",
        ),
        (
            CLAIM,
            "let tracked (checkout, access)",
            "let tracked extra = FlagRefused::mint(&authority, points, points, view@, view@, fake); let tracked (checkout, access)",
            "one mint site",
        ),
        (
            CLAIM,
            "mod receipt;",
            "mod receipt; mod extra;",
            "one mint site",
        ),
        (
            CLAIM,
            "pub(in crate::queues) mod teardown;",
            "#[cfg(any())] pub(in crate::queues) mod teardown;",
            "expected unconditional",
        ),
        (
            CLAIM,
            "pub(in crate::queues) mod teardown;",
            "#[path = \"alternate.rs\"] pub(in crate::queues) mod teardown;",
            "expected unconditional",
        ),
        (
            TEARDOWN,
            "let tracked roles;",
            "let tracked extra = FlagRefused::mint(&authority, points, points, view@, view@, fake); let tracked roles;",
            "role withdrawal",
        ),
        (
            RECEIPT,
            "impl FlagRefused {",
            "impl FlagRefused { proof fn duplicate(tracked &self) -> (tracked r: Self) { Self { ..*self } }",
            "private receipt",
        ),
        (
            ROLES,
            "self.0.try_acquire(",
            "other.try_acquire(",
            "try_take",
        ),
        (
            ROLES,
            "_reader, _writer, _refusal) }",
            "_reader, _writer, Tracked(None)) }",
            "try_take",
        ),
        (
            HANDLES,
            "self.core.role_flags().producer()",
            "self.core.role_flags().consumer()",
            "acquire_producer",
        ),
        (
            HANDLES,
            "self.core.role_flags().consumer()",
            "self.core.role_flags().producer()",
            "acquire_consumer",
        ),
        (
            HANDLES,
            "self.acquire_producer()\n",
            "None\n",
            "try_producer",
        ),
        (
            HANDLES,
            "self.acquire_consumer()\n",
            "None\n",
            "try_consumer",
        ),
        (
            HANDLES,
            "self.retain_producer_checkout_view(before, view@); }\n        received",
            "self.retain_producer_checkout_view(before, view@); }\n        None",
            "try_producer",
        ),
        (
            HANDLES,
            "proof_with! { |= Tracked(_refused) }\n        received",
            "proof_with! { |= Tracked(_refused) }\n        None",
            "try_consumer",
        ),
        (
            HANDLES,
            "use std::sync::Arc;",
            "use std::sync::Arc; trait Alternate { fn role_flags(&self) -> &RoleFlags; }",
            "unexpected projection role_flags",
        ),
        (
            HANDLES,
            "Queue<T, P, Single, S> {",
            "Other<T, P, Single, S> {",
            "try_consumer",
        ),
        (
            "queue/role_types.rs",
            "mod handle_assembly;",
            "#[cfg(verus_keep_ghost)] mod handle_assembly;",
            "expected unconditional",
        ),
    ] {
        let i = files
            .iter()
            .position(|file| file.path.strip_prefix(ROOT) == Some(name))
            .unwrap();
        let source = &files[i].text;
        assert_eq!(source.matches(before).count(), 1, "{name}: {before}");
        let changed = source.replace(before, after);
        let original_words = std::mem::replace(&mut words[i], tokens(&changed));
        let original = std::mem::replace(&mut files[i].text, changed);
        let failures = problems(&files, &words);
        assert!(
            failures.iter().any(|problem| problem.contains(expected)),
            "{name}: {before}: {failures:?}"
        );
        files[i].text = original;
        words[i] = original_words;
    }
}
