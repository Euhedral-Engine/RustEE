//! Android as an OS: the cfg forms over a hub with and without an Android triple, and a workspace whose hub lists one.

use crate::cfg::{Applies, Os, applies};
use crate::config::Config;
use crate::emit::generate;
use crate::fixture_tests::{members, metadata, rule};
use crate::json;
use crate::model::load;

fn oses(triples: &[&str]) -> Vec<Os> {
    let triples: Vec<String> = triples.iter().map(|t| (*t).to_owned()).collect();
    Os::of_triples(&triples)
}

const LINUX: &str = "x86_64-unknown-linux-gnu";
const WINDOWS: &str = "x86_64-pc-windows-msvc";
const ANDROID: &str = "aarch64-linux-android";

#[test]
fn a_cfg_is_evaluated_over_linux_and_windows_plus_android_when_a_triple_names_it() {
    let without = oses(&[LINUX, WINDOWS]);
    let with = oses(&[LINUX, WINDOWS, ANDROID]);
    let any_linux_android = r#"cfg(any(target_os = "linux", target_os = "android"))"#;
    let cases: [(&str, Applies, Applies); 4] = [
        (
            "cfg(unix)",
            Applies::On(vec![Os::Linux]),
            Applies::On(vec![Os::Linux, Os::Android]),
        ),
        (
            r#"cfg(target_os = "android")"#,
            Applies::On(vec![]),
            Applies::On(vec![Os::Android]),
        ),
        (
            any_linux_android,
            Applies::On(vec![Os::Linux]),
            Applies::On(vec![Os::Linux, Os::Android]),
        ),
        ("cfg(not(windows))", Applies::On(vec![Os::Linux]), {
            Applies::On(vec![Os::Linux, Os::Android])
        }),
    ];
    for (target, before, after) in cases {
        assert_eq!(applies(Some(target), &without), Ok(before), "{target}");
        assert_eq!(
            applies(Some(target), &with),
            Ok(after),
            "{target} with Android"
        );
    }
    // Every OS of the set is still "always".
    assert_eq!(
        applies(Some("cfg(any(unix, windows))"), &with),
        Ok(Applies::Always)
    );
    assert_eq!(applies(None, &with), Ok(Applies::Always));
}

#[test]
fn a_triple_names_its_os() {
    assert_eq!(Os::of_triple("aarch64-linux-android"), Some(Os::Android));
    assert_eq!(Os::of_triple("armv7-linux-androideabi"), Some(Os::Android));
    assert_eq!(Os::of_triple(LINUX), Some(Os::Linux));
    assert_eq!(Os::of_triple("aarch64-apple-darwin"), None);
}

/// The library rule of `plain` in a workspace where it has `libc` on `cfg(unix)` and `jni` on Android, with `crate_lock`
/// set to the hub whose MODULE.bazel is `module` (`None`: no crate lock).
fn generated_from(module: Option<&str>) -> String {
    let mut members = members();
    members[2].deps.push(("libc", false, None, &[]));
    members[2].deps.push(("jni", false, None, &[]));
    let metadata = metadata(&members, "/w", "/")
        .replacen(
            r#""name":"libc","kind":null,"rename":null,"target":null"#,
            r#""name":"libc","kind":null,"rename":null,"target":"cfg(unix)""#,
            1,
        )
        .replacen(
            r#""name":"jni","kind":null,"rename":null,"target":null"#,
            r#""name":"jni","kind":null,"rename":null,"target":"cfg(target_os = \"android\")""#,
            1,
        );
    let ws = load(
        &json::parse(&metadata).expect("json"),
        &|path| {
            Ok(match path {
                "l.json" => "{\"crates\":{}}".to_owned(),
                "MODULE.bazel" => module.unwrap_or_default().to_owned(),
                _ => "[package]\n".to_owned(),
            })
        },
        Config {
            crate_lock: module.map(|_| "l.json".to_owned()),
            ..Config::default()
        },
    )
    .expect("the fixture loads");
    let files = generate(&ws).expect("generates");
    rule(&files["plain/BUILD.bazel"], "plain")
        .expect("plain's library")
        .to_owned()
}

/// A MODULE.bazel whose hub lists `triples` as `list`.
fn hub(list: &str) -> String {
    format!(
        "crate.from_cargo(\n    name = \"crates\",\n    lockfile = \"//:l.json\",\n    supported_platform_triples = {list},\n)\n"
    )
}

fn generated(triples: &[&str]) -> String {
    let list: Vec<String> = triples.iter().map(|t| format!("\"{t}\"")).collect();
    generated_from(Some(&hub(&format!("[{}]", list.join(", ")))))
}

#[test]
fn a_hub_with_an_android_triple_gets_android_selects() {
    let lib = generated(&[LINUX, WINDOWS, ANDROID]);
    assert!(lib.contains("\"@platforms//os:android\": [\n"), "{lib}");
    assert!(lib.contains("@crates//:jni"), "{lib}");
    let (_, android) = lib.split_once("\"@platforms//os:android\"").expect("arm");
    assert!(android.contains("@crates//:libc"), "{lib}");
}

#[test]
fn a_hub_without_an_android_triple_generates_no_android_arm() {
    let lib = generated(&[LINUX, WINDOWS]);
    assert!(!lib.contains("android"), "{lib}");
    assert!(!lib.contains("jni"), "{lib}");
    assert!(lib.contains("@crates//:libc"), "{lib}");
}

#[test]
fn a_workspace_with_no_crate_lock_generates_the_linux_and_windows_files() {
    assert_eq!(generated_from(None), generated(&[LINUX, WINDOWS]));
}

#[test]
fn a_hub_whose_triples_are_not_a_literal_list_generates_the_linux_and_windows_files() {
    assert_eq!(
        generated_from(Some(&hub("TRIPLES"))),
        generated(&[LINUX, WINDOWS])
    );
}
