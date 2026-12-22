//! Source pins for reservation, prefix consumption, and the callback dispatch.

use super::read_workspace;
use super::rules::{close_of, unique_item_body};
use super::sha256::sha256;
use super::tokens::{Token, tokens};

pub(super) fn prefix_fill_source_problems(
    path: &str,
    source: &str,
    tokens: &[Token],
) -> Vec<(usize, String)> {
    let methods: &[(&[Token], &str, &str)] = match path {
        "euhedral-data-structures/src/queues/core.rs" => &[
            (
                tokens,
                "sp_fill",
                "64b6178ea3c53a9781b2a41f6d6a3a6156b62bb9d3217375d99372950f28f5a4",
            ),
            (
                tokens,
                "mp_fill",
                "9ecbf657734d07a60543ade8db91368a6ac160dbaaf7236c36d421668a756292",
            ),
            (
                tokens,
                "mp_reserve",
                "4f93df9bec4b546b1c4d1c719793d5c0eeaff26ee0ea3b8d0b95c2f0cbc17de4",
            ),
        ],
        "euhedral-data-structures/src/queues/vec_prefix.rs" => &[(
            tokens,
            "take_batch",
            "34b95004f0b71287a419b6f19fd4d90912647b02f61f79cd233e94ea4a42a31a",
        )],
        "euhedral-data-structures/src/queues/queue/spsc.rs" => &[(
            unique_item_body(
                tokens,
                "impl<T, S: SlotStorage<T>> Producer<T, Single, S> {",
            )
            .unwrap_or(&[]),
            "fill",
            "cb6c4096c7c938d9d788d819951c90ce5b64178204be3cdce6f8b66782de5432",
        )],
        "euhedral-data-structures/src/queues/queue/mpmc.rs" => &[(
            unique_item_body(tokens, "impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {")
                .unwrap_or(&[]),
            "fill",
            "cdcddc5bce099e4738681a1c5ef0ef10c59ef1ab58c80b6fddc5d8ceb3617390",
        )],
        _ => return Vec::new(),
    };
    let lines: Vec<_> = source.lines().collect();
    methods
        .iter()
        .filter_map(|(tokens, method, pin)| {
            if native_method_sha(&lines, tokens, method).as_deref() == Some(*pin) {
                None
            } else {
                Some((
                    1,
                    format!("vector prefix fill: {method} differs from the audited source"),
                ))
            }
        })
        .collect()
}

fn native_method_sha(lines: &[&str], tokens: &[Token], method: &str) -> Option<String> {
    let mut declarations = tokens
        .windows(2)
        .enumerate()
        .filter(|(_, pair)| pair[0].text == "fn" && pair[1].text == method);
    let (head, _) = declarations.next()?;
    if declarations.next().is_some() {
        return None;
    }
    let open = (head + 2..tokens.len()).find(|&at| tokens[at].text == "{")?;
    let end = tokens.get(close_of(tokens, open))?.line;
    let source = lines.get(tokens[head].line - 1..end)?.join("\n");
    Some(sha256(source.as_bytes()))
}

#[test]
fn queue_fill_uses_the_reserved_prefix_and_publishes_each_item() {
    let (_, _, sources) = read_workspace();
    for (name, original, replacement, method) in [
        (
            "core.rs",
            "let count = mp_fill_count(count);",
            "let count = mp_fill_count(count) + 1;",
            "mp_fill",
        ),
        (
            "core.rs",
            "count: INCREMENT,",
            "count: 2 * INCREMENT,",
            "mp_reserve",
        ),
        (
            "vec_prefix.rs",
            "publish(index, item);",
            "publish(0usize, item);",
            "take_batch",
        ),
        (
            "vec_prefix.rs",
            "publish(index, item);",
            "if index != 1 { publish(index, item); }",
            "take_batch",
        ),
        (
            "queue/spsc.rs",
            "unsafe { self.core.sp_fill(items) }",
            "unsafe { self.core.mp_fill(items) }",
            "fill",
        ),
        (
            "queue/mpmc.rs",
            "unsafe { self.core.mp_fill(items) }",
            "unsafe { self.core.sp_fill(items) }",
            "fill",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{name}");
        let source = sources.iter().find(|source| source.path == path).unwrap();
        assert!(prefix_fill_source_problems(&path, &source.text, &tokens(&source.text)).is_empty());
        assert_eq!(source.text.matches(original).count(), 1);
        let mutant = source.text.replacen(original, replacement, 1);
        let problems = prefix_fill_source_problems(&path, &mutant, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{path}: {problems:?}");
        assert!(problems[0].1.contains(method), "{path}: {problems:?}");
    }
}
