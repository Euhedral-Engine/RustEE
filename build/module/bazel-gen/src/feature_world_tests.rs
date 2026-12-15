//! The device-production world and the per-test feature variants, end to end on small workspaces. These sit beside
//! `fixture_tests.rs` (not in a project test folder): they reach the crate's private loader the same way it does.

use std::collections::{BTreeMap, BTreeSet};

use crate::config::Config;
use crate::emit::generate;
use crate::json;
use crate::model::load;

/// One member: (name, features, dependencies, binaries, tests, `[package.metadata.bazel]` as JSON). A dependency is
/// (name, dev, path member, optional, features).
struct Pkg {
    name: &'static str,
    features: &'static [(&'static str, &'static [&'static str])],
    deps: &'static [(&'static str, bool, bool, bool, &'static [&'static str])],
    bins: &'static [&'static str],
    tests: &'static [&'static str],
    bazel: &'static str,
    /// The library is also a cdylib.
    shared: bool,
}

const NONE: Pkg = Pkg {
    name: "",
    features: &[],
    deps: &[],
    bins: &[],
    tests: &[],
    bazel: "null",
    shared: false,
};

fn list(items: &[&str]) -> String {
    format!(
        "[{}]",
        items
            .iter()
            .map(|i| format!("\"{i}\""))
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn metadata(pkgs: &[Pkg]) -> String {
    let mut packages = Vec::new();
    for p in pkgs {
        let features: Vec<String> = p
            .features
            .iter()
            .map(|(f, e)| format!("\"{f}\":{}", list(e)))
            .collect();
        let deps: Vec<String> = p
            .deps
            .iter()
            .map(|(name, dev, member, optional, features)| {
                format!(
                    r#"{{"name":"{name}","kind":{},"rename":null,"target":null,"optional":{optional},"uses_default_features":true,"features":{}{}}}"#,
                    if *dev { "\"dev\"" } else { "null" },
                    list(features),
                    if *member {
                        format!(",\"path\":\"/w/{name}\"")
                    } else {
                        String::new()
                    }
                )
            })
            .collect();
        let target = |kind: &str, name: &str, src: &str| {
            let crate_type = match kind {
                "lib" if p.shared => "cdylib\",\"rlib",
                "lib" => "lib",
                _ => "bin",
            };
            let kinds = if kind == "lib" && p.shared {
                "cdylib\",\"rlib"
            } else {
                kind
            };
            format!(
                r#"{{"name":"{name}","kind":["{kinds}"],"crate_types":["{crate_type}"],"src_path":"/w/{}/{src}","edition":"2024","test":true,"doctest":false}}"#,
                p.name
            )
        };
        let mut targets = vec![target("lib", &p.name.replace('-', "_"), "src/lib.rs")];
        for b in p.bins {
            targets.push(target("bin", b, &format!("src/bin/{b}.rs")));
        }
        for t in p.tests {
            targets.push(target("test", t, &format!("tests/{t}.rs")));
        }
        packages.push(format!(
            r#"{{"name":"{}","version":"0.1.0","manifest_path":"/w/{}/Cargo.toml","features":{{{}}},"dependencies":[{}],"targets":[{}],"metadata":{}}}"#,
            p.name,
            p.name,
            features.join(","),
            deps.join(","),
            targets.join(","),
            p.bazel
        ));
    }
    format!(
        r#"{{"workspace_root":"/w","packages":[{}]}}"#,
        packages.join(",")
    )
}

const LOCK: &str = "[[package]]\nname = \"tp\"\nversion = \"1.0.0\"\n\n[[package]]\nname = \"other-tp\"\nversion = \"1.0.0\"\n";

/// A lock that has not the optional crate.
const LOCK_WITHOUT: &str = "[[package]]\nname = \"other-tp\"\nversion = \"1.0.0\"\n";

/// What `app`'s `srv` binary is run by: `it` names it, as the loader would find from the test's sources.
fn try_generate(
    pkgs: &[Pkg],
    config: &str,
    cargo_lock: &str,
) -> Result<BTreeMap<String, String>, String> {
    try_generate_with_hub(pkgs, config, cargo_lock, None)
}

/// `hub`: the features the hub's lock holds for each crate, as `[root] crate_lock` would read them.
fn try_generate_with_hub(
    pkgs: &[Pkg],
    config: &str,
    cargo_lock: &str,
    hub: Option<&[(&str, &[&str])]>,
) -> Result<BTreeMap<String, String>, String> {
    let metadata = json::parse(&metadata(pkgs)).expect("json");
    let read = |path: &str| {
        Ok(if path == "Cargo.lock" {
            cargo_lock
        } else if path == "MODULE.bazel" {
            "crate.from_cargo(\n    name = \"crates\",\n    lockfile = \"//:l.json\",\n)\n"
        } else {
            "[package]\n"
        }
        .to_owned())
    };
    let mut ws = load(&metadata, &read, Config::parse(config)?)?;
    if let Some(hub) = hub {
        ws.locked = Some(crate::model::Locked {
            features: hub
                .iter()
                .map(|(name, features)| {
                    (
                        (*name).to_owned(),
                        features.iter().map(|f| (*f).to_owned()).collect(),
                    )
                })
                .collect(),
            ..Default::default()
        });
    }
    for package in &mut ws.packages {
        let bins: BTreeSet<String> = package
            .targets
            .iter()
            .filter(|t| t.kind == crate::model::TargetKind::Bin)
            .map(|t| t.name.clone())
            .collect();
        let tests: Vec<String> = package
            .targets
            .iter()
            .filter(|t| t.kind == crate::model::TargetKind::Test)
            .map(|t| t.name.clone())
            .collect();
        for test in tests {
            package.test_bins.insert(test, bins.clone());
        }
    }
    generate(&ws)
}

fn rule<'a>(file: &'a str, name: &str) -> Option<&'a str> {
    let at = file.find(&format!("    name = \"{name}\",\n"))?;
    let start = file[..at - 1].rfind('\n').map_or(0, |i| i + 1);
    let end = at + file[at..].find("\n)\n")? + 3;
    Some(&file[start..end])
}

const TESTS_BAZEL: &str = r#"{"bazel":{"test":{"it":{"features":["fast","slow"]}}}}"#;

/// `helper` has `fast`; `app` forwards it and has a bin and two tests, one asking for `fast`; `other` links nothing.
fn feature_workspace() -> Vec<Pkg> {
    vec![
        Pkg {
            name: "helper",
            features: &[("fast", &[])],
            ..NONE
        },
        Pkg {
            name: "app",
            features: &[("fast", &["helper/fast"]), ("slow", &[])],
            deps: &[("helper", false, true, false, &[])],
            bins: &["srv"],
            tests: &["it", "plain_it"],
            bazel: TESTS_BAZEL,
            shared: false,
        },
        // Depends on helper, which the variant changes, but no test of app links it: no copy.
        Pkg {
            name: "leaf",
            deps: &[("helper", false, true, false, &[])],
            ..NONE
        },
        Pkg {
            name: "other",
            ..NONE
        },
    ]
}

#[test]
fn a_test_with_features_is_built_with_them_and_runs_a_binary_built_the_same_way() {
    let files = try_generate(&feature_workspace(), "", "").expect("generates");
    let app = &files["app/BUILD.bazel"];
    let it = rule(app, "it_test").expect("the test is built");
    assert_eq!(app.matches("name = \"it_test\"").count(), 1, "{app}");
    assert!(it.contains("\"fast\",\n        \"slow\",\n"), "{it}");
    assert!(it.contains("\":app_testing_fast_slow\""), "{it}");
    assert!(
        it.contains("\"CARGO_BIN_EXE_srv\": \"$(rootpath :srv_testing_fast_slow)\""),
        "{it}"
    );
    let srv = rule(app, "srv_testing_fast_slow").expect("a binary with the test's features");
    assert!(
        srv.contains("visibility = [\"//visibility:public\"]"),
        "{srv}"
    );
    assert!(srv.contains("\"fast\",\n        \"slow\",\n"), "{srv}");
    // The test without features keeps the testing world's, and the production binary.
    let plain = rule(app, "plain_it_test").expect("the other test");
    assert!(!plain.contains("fast"), "{plain}");
    assert!(plain.contains("$(rootpath :srv)"), "{plain}");
    // Only the crates whose features differ get a copy.
    let helper = &files["helper/BUILD.bazel"];
    let copy = rule(helper, "helper_testing_fast_slow").expect("helper gets `fast`");
    assert!(copy.contains("\"fast\""), "{copy}");
    assert!(copy.starts_with("rust_library("), "{copy}");
    assert!(!files["other/BUILD.bazel"].contains("_testing_fast"));
    assert!(
        !files["leaf/BUILD.bazel"].contains("_testing_fast"),
        "a crate no test of the variant links gets no copy"
    );
    // The variant builds only what the test needs: no unit tests, no copy of the testing world's.
    assert!(rule(app, "unit_testing_fast_slow_test").is_none());
    assert!(
        rule(app, "app_testing_fast_slow")
            .is_some_and(|r| r.contains("\":helper_testing_fast_slow\"")
                || r.contains("//helper:helper_testing_fast_slow"))
    );
}

const DEVICE: &str = "[device]\nmember = \"dev\"\nfeature = \"cuda\"\nproduction = true\n";

fn device_workspace() -> Vec<Pkg> {
    vec![
        Pkg {
            name: "dev",
            features: &[("cuda", &[])],
            bins: &["tool"],
            ..NONE
        },
        Pkg {
            name: "mid",
            deps: &[("dev", false, true, false, &[])],
            bins: &["mid-bin"],
            ..NONE
        },
        Pkg {
            name: "plain",
            bins: &["plain-bin"],
            ..NONE
        },
    ]
}

#[test]
fn the_device_production_world_builds_libraries_and_binaries_where_features_differ() {
    let files = try_generate(&device_workspace(), DEVICE, "").expect("generates");
    let dev = &files["dev/BUILD.bazel"];
    let lib = rule(dev, "dev_cuda").expect("the device-production library");
    assert!(lib.starts_with("rust_library("), "{lib}");
    assert!(lib.contains("\"cuda\""), "{lib}");
    let tool = rule(dev, "tool_cuda").expect("the binary with the device feature");
    assert!(tool.contains("visibility"), "{tool}");
    assert!(tool.contains("\"cuda\""), "{tool}");
    // mid links dev, so its copy links dev_cuda; plain is the same target in every world.
    let mid = &files["mid/BUILD.bazel"];
    assert!(rule(mid, "mid_cuda").is_some_and(|r| r.starts_with("rust_library(")));
    assert!(rule(mid, "mid_bin_cuda").is_none() && rule(mid, "mid-bin_cuda").is_some());
    let plain = &files["plain/BUILD.bazel"];
    assert!(rule(plain, "plain_cuda").is_some_and(|r| r.starts_with("alias(")));
    assert!(rule(plain, "plain-bin_cuda").is_none(), "{plain}");
    // No tests, and nothing is tagged for the card in it.
    for file in files.values() {
        for name in ["dev_cuda", "tool_cuda", "mid_cuda", "mid-bin_cuda"] {
            if let Some(r) = rule(file, name) {
                assert!(!r.contains("gpu") && !r.contains("_test"), "{r}");
            }
        }
    }
    // Without the key nothing of it is emitted.
    let off = try_generate(
        &device_workspace(),
        &DEVICE.replace("production = true\n", ""),
        "",
    )
    .expect("generates");
    assert!(rule(&off["dev/BUILD.bazel"], "dev_cuda").is_none());
    assert!(rule(&off["dev/BUILD.bazel"], "tool_cuda").is_none());
}

#[test]
fn the_device_production_world_links_crates_of_other_modules_by_their_fourth_suffix() {
    let pkgs = vec![Pkg {
        name: "dev",
        features: &[("cuda", &[]), ("vulkan", &[])],
        deps: &[("ext", false, false, false, &[])],
        ..NONE
    }];
    let config = |extra: &str| {
        format!("{DEVICE}also = [\"vulkan\"]\n[external.crates]\next = \"@m//ext\"\n{extra}")
    };
    let files = try_generate(&pkgs, &config(""), "").expect("generates");
    let lib = rule(&files["dev/BUILD.bazel"], "dev_cuda").expect("a copy: ext's label differs");
    assert!(lib.contains("\"@m//ext:ext_cuda\""), "{lib}");
    assert!(rule(&files["dev/BUILD.bazel"], "dev").is_some_and(|r| r.contains("\"@m//ext:ext\"")));
    let named = config("[external.worlds]\ndevice_production = \"_vulkan\"\n");
    let files = try_generate(&pkgs, &named, "").expect("generates");
    let lib = rule(&files["dev/BUILD.bazel"], "dev_cuda").expect("a copy");
    assert!(lib.contains("\"@m//ext:ext_vulkan\""), "{lib}");
    let own = "[external.crates.ext]\npackage = \"@m//ext\"\nworlds = { device_production = \"_vulkan\" }\n";
    let files =
        try_generate(&pkgs, &format!("{DEVICE}also = [\"vulkan\"]\n{own}"), "").expect("generates");
    assert!(
        rule(&files["dev/BUILD.bazel"], "dev_cuda")
            .is_some_and(|r| r.contains("\"@m//ext:ext_vulkan\""))
    );
    // A misspelt suffix (`_testng`) is refused for the fourth slot.
    let error = try_generate(
        &pkgs,
        &config("[external.worlds]\ndevice_production = \"_testng\"\n"),
        "",
    )
    .expect_err("a misspelt suffix");
    assert!(error.contains("_testng"), "{error}");
    // The key needs a device world to build.
    let error = Config::parse("[device]\nfeature = \"cuda\"\nproduction = true\n")
        .expect_err("no member, no crates");
    assert!(error.contains("device.production"), "{error}");
}

#[test]
fn the_device_production_world_leaves_out_also_features_and_the_dependency_features_they_turn_on() {
    // `dev`'s `vulkan` is an `also` feature, a test feature: it turns on `dep`'s `fake`.
    let pkgs = vec![
        Pkg {
            name: "dev",
            features: &[("cuda", &[]), ("vulkan", &["dep/fake"])],
            deps: &[("dep", false, true, false, &[])],
            ..NONE
        },
        Pkg {
            name: "dep",
            features: &[("fake", &[])],
            ..NONE
        },
    ];
    let config = format!("{DEVICE}also = [\"vulkan\"]\n");
    let files = try_generate(&pkgs, &config, "").expect("generates");
    let shipped =
        rule(&files["dev/BUILD.bazel"], "dev_cuda").expect("the device-production library");
    assert!(
        shipped.contains("\"cuda\"") && !shipped.contains("\"vulkan\""),
        "{shipped}"
    );
    let dep = rule(&files["dep/BUILD.bazel"], "dep_cuda").expect("dep's device-production copy");
    assert!(
        dep.starts_with("alias("),
        "dep_cuda builds fake, an also feature's effect: {dep}"
    );
    // The device world keeps `also` features and what they turn on.
    let tested = rule(&files["dev/BUILD.bazel"], "dev_cuda_testing").expect("the device library");
    assert!(tested.contains("\"vulkan\""), "{tested}");
    let dep_tested =
        rule(&files["dep/BUILD.bazel"], "dep_cuda_testing").expect("dep's device library");
    assert!(dep_tested.contains("\"fake\""), "{dep_tested}");
}

/// `app` with the optional third-party `tp` that `fast` turns on.
fn optional_workspace() -> Vec<Pkg> {
    vec![Pkg {
        name: "app",
        features: &[("fast", &["dep:tp"]), ("plain", &[])],
        deps: &[("tp", false, false, true, &[])],
        tests: &["it"],
        bazel: r#"{"bazel":{"test":{"it":{"features":["fast"]}}}}"#,
        ..NONE
    }]
}

#[test]
fn an_optional_third_party_crate_a_variant_turns_on_reaches_the_variants_deps() {
    let files = try_generate(&optional_workspace(), "", LOCK).expect("generates");
    let app = &files["app/BUILD.bazel"];
    let copy = rule(app, "app_testing_fast").expect("the variant's library");
    assert!(copy.contains("\"@crates//:tp\""), "{copy}");
    let testing = rule(app, "app_testing").expect("the testing world's");
    assert!(testing.starts_with("alias("), "{testing}");
    let error =
        try_generate(&optional_workspace(), "", LOCK_WITHOUT).expect_err("nothing locks tp");
    assert!(
        error.contains("`tp`") && error.contains("Cargo.lock") && error.contains("fast"),
        "{error}"
    );
}

#[test]
fn a_variant_whose_edge_asks_the_hub_for_features_it_lacks_is_refused_naming_the_member_step() {
    let pkgs = vec![Pkg {
        name: "app",
        features: &[("fast", &["dep:tp"])],
        deps: &[("tp", false, false, true, &["foo"])],
        tests: &["it"],
        bazel: r#"{"bazel":{"test":{"it":{"features":["fast"]}}}}"#,
        ..NONE
    }];
    let error = try_generate_with_hub(&pkgs, "", LOCK, Some(&[("tp", &[])]))
        .expect_err("a hub tp without foo");
    assert!(
        error.contains("`tp`")
            && error.contains("\"foo\"")
            && error.contains("test `it`")
            && error.contains("manifests"),
        "{error}"
    );
    try_generate_with_hub(&pkgs, "", LOCK, Some(&[("tp", &["foo"])])).expect("a hub tp with foo");
}

fn with_bazel(bazel: &'static str) -> Vec<Pkg> {
    let mut pkgs = feature_workspace();
    pkgs[1].bazel = bazel;
    pkgs
}

#[test]
fn feature_lists_that_cannot_be_modelled_are_refused_naming_the_test_the_key_and_the_feature() {
    // A device feature: the device world builds and tags those tests.
    let mut device = device_workspace();
    device[1].features = &[("fast", &[])];
    device[1].tests = &["it"];
    device[1].bazel = r#"{"bazel":{"test":{"it":{"features":["fast","cuda"]}}}}"#;
    device[1].features = &[("fast", &[]), ("cuda", &["dev/cuda"])];
    let error = try_generate(&device, DEVICE, "").expect_err("a device feature");
    assert!(
        error.contains("mid")
            && error.contains("test.it")
            && error.contains("features")
            && error.contains("`cuda`"),
        "{error}"
    );
    // A feature the package does not declare.
    let error = try_generate(
        &with_bazel(r#"{"bazel":{"test":{"it":{"features":["missing"]}}}}"#),
        "",
        "",
    )
    .expect_err("an undeclared feature");
    assert!(
        error.contains("app") && error.contains("test.it") && error.contains("`missing`"),
        "{error}"
    );
    // A test that is not one.
    let error = try_generate(
        &with_bazel(r#"{"bazel":{"test":{"nope":{"features":["fast"]}}}}"#),
        "",
        "",
    )
    .expect_err("no such test");
    assert!(error.contains("nope"), "{error}");
}

#[test]
fn a_variant_that_reaches_the_device_member_through_a_forwarded_feature_is_refused() {
    // `fast` forwards `dev/cuda`: the literal list holds no device feature, the resolved graph does.
    let mut pkgs = device_workspace();
    pkgs[1].features = &[("fast", &["dev/cuda"])];
    pkgs[1].tests = &["it"];
    pkgs[1].bazel = r#"{"bazel":{"test":{"it":{"features":["fast"]}}}}"#;
    let error = try_generate(&pkgs, DEVICE, "").expect_err("the card would open");
    assert!(
        error.contains("\"fast\"")
            && error.contains("`it`")
            && error.contains("mid")
            && error.contains("device feature"),
        "{error}"
    );
}

#[test]
fn a_variant_that_asks_a_crate_of_another_module_for_a_feature_the_testing_world_lacks_is_refused()
{
    let pkgs = vec![Pkg {
        name: "app",
        features: &[("fast", &["ext/turbo"])],
        deps: &[("ext", false, false, false, &[])],
        tests: &["it"],
        bazel: r#"{"bazel":{"test":{"it":{"features":["fast"]}}}}"#,
        ..NONE
    }];
    let error = try_generate(&pkgs, "[external.crates]\next = \"@m//ext\"\n", LOCK)
        .expect_err("the testing label lacks `turbo`");
    assert!(
        error.contains("`ext`") && error.contains("`turbo`") && error.contains("fast"),
        "{error}"
    );
}

#[test]
fn feature_sets_whose_names_would_collide_are_refused_and_equal_sets_of_two_packages_are_told_apart()
 {
    let one = Pkg {
        name: "one",
        features: &[("a", &[]), ("b", &[]), ("a_b", &[])],
        tests: &["t"],
        bazel: r#"{"bazel":{"test":{"t":{"features":["a_b"]}}}}"#,
        ..NONE
    };
    let two = Pkg {
        name: "two",
        features: &[("a", &[]), ("b", &[]), ("a_b", &[])],
        tests: &["t"],
        bazel: r#"{"bazel":{"test":{"t":{"features":["a","b"]}}}}"#,
        ..NONE
    };
    let error = try_generate(&[one, two], "", "").expect_err("both are `_testing_a_b`");
    assert!(error.contains("_testing_a_b"), "{error}");
    // Two packages with the same set: their worlds differ, so their names carry the package.
    let pkgs: Vec<Pkg> = ["left", "right"]
        .into_iter()
        .map(|name| Pkg {
            name,
            features: &[("x", &[])],
            tests: &["t"],
            bazel: r#"{"bazel":{"test":{"t":{"features":["x"]}}}}"#,
            ..NONE
        })
        .collect();
    let files = try_generate(&pkgs, "", "").expect("generates");
    assert!(rule(&files["left/BUILD.bazel"], "left_testing_left_x").is_some());
    assert!(rule(&files["right/BUILD.bazel"], "right_testing_right_x").is_some());
}

#[test]
fn a_variant_name_that_meets_an_existing_target_is_refused() {
    let mut pkgs = feature_workspace();
    // A binary of the package already has the library variant's name.
    pkgs[1].bins = &["app_testing_fast_slow"];
    let error = try_generate(&pkgs, "", "").expect_err("two targets share a name");
    assert!(error.contains("app_testing_fast_slow"), "{error}");
}

#[test]
fn only_the_production_world_gets_a_shared_library() {
    let pkgs = vec![Pkg {
        name: "dev",
        features: &[("cuda", &[]), ("fast", &[])],
        tests: &["it"],
        shared: true,
        bazel: r#"{"bazel":{"test":{"it":{"features":["fast"]}}}}"#,
        ..NONE
    }];
    let files = try_generate(&pkgs, DEVICE, "").expect("generates");
    let dev = &files["dev/BUILD.bazel"];
    assert!(rule(dev, "dev_cdylib").is_some(), "{dev}");
    assert!(rule(dev, "dev_cuda").is_some(), "{dev}");
    assert!(rule(dev, "dev_testing_fast").is_some(), "{dev}");
    assert_eq!(dev.matches("rust_shared_library(").count(), 1, "{dev}");
}

#[test]
fn manual_tests_make_their_variant_manual_and_other_targets_stay_untagged() {
    let files = try_generate(
        &with_bazel(r#"{"bazel":{"test":{"it":{"features":["fast"],"tags":["manual","a"]}}}}"#),
        "",
        "",
    )
    .expect("generates");
    let app = &files["app/BUILD.bazel"];
    let it = rule(app, "it_test").expect("the test");
    assert!(it.contains("\"a\",\n        \"manual\","), "{it}");
    // Every test of the variant is manual, so what only it builds is manual too: a wildcard build skips it.
    for name in ["srv_testing_fast", "app_testing_fast"] {
        let target = rule(app, name).expect("the variant's target");
        assert!(target.contains("tags = [\"manual\"]"), "{target}");
    }
    let helper = rule(&files["helper/BUILD.bazel"], "helper_testing_fast").expect("helper's copy");
    assert!(helper.contains("tags = [\"manual\"]"), "{helper}");
    let production = rule(app, "srv").expect("the production binary");
    assert!(!production.contains("manual"), "{production}");
    let plain = rule(app, "plain_it_test").expect("the other test");
    assert!(!plain.contains("manual"), "{plain}");
}

#[test]
fn a_variant_with_a_test_that_is_not_manual_has_no_manual_target() {
    let files = try_generate(
        &with_bazel(
            r#"{"bazel":{"test":{"it":{"features":["fast"],"tags":["manual"]},"plain_it":{"features":["fast"]}}}}"#,
        ),
        "",
        "",
    )
    .expect("generates");
    for (file, name) in [
        ("app", "srv_testing_fast"),
        ("app", "app_testing_fast"),
        ("helper", "helper_testing_fast"),
    ] {
        let build = &files[&format!("{file}/BUILD.bazel")];
        let target = rule(build, name).expect("the variant's target");
        assert!(!target.contains("manual"), "{target}");
    }
    let it = rule(&files["app/BUILD.bazel"], "it_test").expect("the manual test");
    assert!(it.contains("\"manual\""), "{it}");
}

#[test]
fn a_label_of_a_variant_binary_no_test_builds_is_refused_naming_it() {
    let asks = |label: &'static str| -> &'static str {
        Box::leak(
            format!(
                r#"{{"bazel":{{"test":{{"it":{{"features":["fast"],"data":["{label}"]}},"plain_it":{{"env":{{"H":"$(rootpath {label})"}}}}}}}}}}"#
            )
            .into_boxed_str(),
        )
    };
    let built = try_generate(&with_bazel(asks("//app:srv_testing_fast")), "", "");
    assert!(built.is_ok(), "{built:?}");
    let error = try_generate(&with_bazel(asks("//app:srv_testing_slow")), "", "")
        .expect_err("no test builds srv with `slow` alone");
    assert!(
        error.contains("//app:srv_testing_slow") && error.contains("CARGO_BIN_EXE_"),
        "{error}"
    );
}

#[test]
fn a_missing_variant_binary_is_refused_in_env_alone_and_beside_another_label() {
    let one = |env: &'static str| -> &'static str {
        Box::leak(
            format!(r#"{{"bazel":{{"test":{{"plain_it":{{"env":{{"H":"{env}"}}}}}}}}}}"#)
                .into_boxed_str(),
        )
    };
    let error = try_generate(
        &with_bazel(one("$(rootpath //app:srv_testing_slow)")),
        "",
        "",
    )
    .expect_err("env alone names a binary no test builds");
    assert!(error.contains("//app:srv_testing_slow"), "{error}");
    let error = try_generate(
        &with_bazel(one(
            "$(rootpath :srv_testing_slow) $(rootpath //helper:other)",
        )),
        "",
        "",
    )
    .expect_err("a later `//` label does not hide the earlier `:` one");
    assert!(error.contains("srv_testing_slow"), "{error}");
}

#[test]
fn the_lib_table_sets_the_size_and_timeout_of_each_worlds_unit_test() {
    let mut pkgs = device_workspace();
    pkgs[0].bazel = r#"{"bazel":{"lib":{"size":"large","timeout":"long"}}}"#;
    let files = try_generate(
        &pkgs,
        "[device]\nmember = \"dev\"\nfeature = \"cuda\"\n",
        "",
    )
    .expect("generates");
    let dev = &files["dev/BUILD.bazel"];
    for name in ["unit_test", "unit_cuda_test"] {
        let unit = rule(dev, name).unwrap_or_else(|| panic!("{name} is missing: {dev}"));
        assert!(unit.contains("size = \"large\""), "{unit}");
        assert!(unit.contains("timeout = \"long\""), "{unit}");
    }
}

#[test]
fn the_lib_table_names_a_variant_binary_no_build_file_defines_and_is_refused() {
    let mut pkgs = device_workspace();
    pkgs[0].bazel = r#"{"bazel":{"lib":{"env":{"BIN":"$(rootpath //dev:tool_testing_cuda)"}}}}"#;
    let error = try_generate(
        &pkgs,
        "[device]\nmember = \"dev\"\nfeature = \"cuda\"\n",
        "",
    )
    .expect_err("no build file defines the variant binary");
    assert!(
        error.contains("dev's [package.metadata.bazel.lib]"),
        "{error}"
    );
    assert!(error.contains("//dev:tool_testing_cuda"), "{error}");
}
