//! The generator end to end on a small workspace: feature-world resolution, the `gpu`/`external` tags, the refusals and
//! Windows paths.

use std::collections::BTreeMap;

use crate::config::{Config, Device};
use crate::emit::generate;
use crate::json;
use crate::model::{Workspace, load};
use crate::worlds::{World, resolve_world};

/// One dependency of the fixture: (name, dev, path member, features); the feature `!default` is `default-features = false`
/// and `?optional` is `optional = true`.
pub(crate) type FixtureDep<'a> = (&'a str, bool, Option<&'a str>, &'a [&'a str]);

pub(crate) struct Fixture<'a> {
    pub(crate) name: &'a str,
    pub(crate) features: &'a [(&'a str, &'a [&'a str])],
    pub(crate) deps: Vec<FixtureDep<'a>>,
    pub(crate) tests: &'a [&'a str],
}

/// A workspace of:
/// - `example-memory`, with `cuda`;
/// - `user`, whose `cuda` turns on `example-memory/cuda`, with the test `t`;
/// - `plain`, which has a `testing` feature its own dev-dependency on itself turns on, with the test `p`, linking neither.
pub(crate) fn members<'a>() -> Vec<Fixture<'a>> {
    vec![
        Fixture {
            name: "example-memory",
            features: &[("cuda", &[]), ("default", &[])],
            deps: vec![],
            tests: &[],
        },
        Fixture {
            name: "user",
            features: &[("cuda", &["example-memory/cuda"])],
            deps: vec![("example-memory", false, Some("example-memory"), &[])],
            tests: &["t"],
        },
        Fixture {
            name: "plain",
            features: &[("default", &["x"]), ("testing", &[]), ("x", &[])],
            deps: vec![("plain", true, Some("plain"), &["testing"])],
            tests: &["p"],
        },
    ]
}

/// `cargo metadata --no-deps` for `members` under `root`, with `sep` as the path separator.
pub(crate) fn metadata(members: &[Fixture], root: &str, sep: &str) -> String {
    let path = |parts: &[&str]| json_str(&parts.join(sep));
    let list = |items: &[&str]| {
        format!(
            "[{}]",
            items
                .iter()
                .map(|i| json_str(i))
                .collect::<Vec<_>>()
                .join(",")
        )
    };
    let mut packages = Vec::new();
    for m in members {
        let features: Vec<String> = m
            .features
            .iter()
            .map(|(f, e)| format!("{}:{}", json_str(f), list(e)))
            .collect();
        let deps: Vec<String> = m
            .deps
            .iter()
            .map(|(name, dev, member, features)| {
                let defaults = !features.contains(&"!default");
                let optional = features.contains(&"?optional");
                let features: Vec<&str> = features
                    .iter()
                    .copied()
                    .filter(|f| *f != "!default" && *f != "?optional")
                    .collect();
                format!(
                    r#"{{"name":{},"kind":{},"rename":null,"target":null,"optional":{optional},"uses_default_features":{defaults},"features":{}{}}}"#,
                    json_str(name),
                    if *dev { "\"dev\"" } else { "null" },
                    list(&features),
                    member.map(|d| format!(",\"path\":{}", path(&[root, d]))).unwrap_or_default()
                )
            })
            .collect();
        let target = |kind: &str, name: &str, src: &[&str]| {
            let crate_type = if kind == "lib" { "lib" } else { "bin" };
            let mut src_path = vec![root, m.name];
            src_path.extend(src);
            format!(
                r#"{{"name":{},"kind":["{kind}"],"crate_types":["{crate_type}"],"src_path":{},"edition":"2024","test":true,"doctest":{}}}"#,
                json_str(name),
                path(&src_path),
                kind == "lib"
            )
        };
        let mut targets = vec![target("lib", &m.name.replace('-', "_"), &["src", "lib.rs"])];
        for t in m.tests {
            targets.push(target("test", t, &["tests", &format!("{t}.rs")]));
        }
        packages.push(format!(
            r#"{{"name":{},"version":"0.1.0","manifest_path":{},"features":{{{}}},"dependencies":[{}],"targets":[{}],"metadata":null}}"#,
            json_str(m.name),
            path(&[root, m.name, "Cargo.toml"]),
            features.join(","),
            deps.join(","),
            targets.join(",")
        ));
    }
    format!(
        r#"{{"workspace_root":{},"packages":[{}]}}"#,
        json_str(root),
        packages.join(",")
    )
}

/// The producer's device: `example-memory/cuda` opens the card.
pub(crate) fn config() -> Config {
    Config {
        device: Some(Device {
            member: Some("example-memory".to_owned()),
            feature: "cuda".to_owned(),
            external: Vec::new(),
            also: Vec::new(),
            production: false,
        }),
        ..Config::default()
    }
}

fn json_str(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\"))
}

/// A MODULE.bazel whose crate hub has the lockfile `l.json`.
const MODULE: &str =
    "crate.from_cargo(\n    name = \"crates\",\n    lockfile = \"//:l.json\",\n)\n";

fn workspace(members: &[Fixture], root: &str, sep: &str) -> Result<Workspace, String> {
    let metadata = json::parse(&metadata(members, root, sep))?;
    load(&metadata, &|_| Ok("[package]\n".to_owned()), config())
}

fn files(members: &[Fixture]) -> BTreeMap<String, String> {
    generate(&workspace(members, "/w", "/").expect("the fixture loads"))
        .expect("the fixture generates")
}

/// The rule named `name` in a BUILD file.
pub(crate) fn rule<'a>(file: &'a str, name: &str) -> Option<&'a str> {
    let at = file.find(&format!("    name = \"{name}\",\n"))?;
    let start = file[..at - 1].rfind('\n').map_or(0, |i| i + 1);
    let end = at + file[at..].find("\n)\n")? + 3;
    Some(&file[start..end])
}

#[test]
fn each_world_resolves_its_features() {
    let ws = workspace(&members(), "/w", "/").expect("the fixture loads");
    let features = |world, package: &str| {
        resolve_world(&ws, world)
            .expect("resolves")
            .features_of(package)
    };
    assert_eq!(features(World::Production, "plain"), ["default", "x"]);
    assert_eq!(
        features(World::Testing, "plain"),
        ["default", "testing", "x"]
    );
    assert_eq!(features(World::Testing, "example-memory"), ["default"]);
    assert_eq!(features(World::CudaTesting, "user"), ["cuda"]);
    assert_eq!(
        features(World::CudaTesting, "example-memory"),
        ["cuda", "default"]
    );
}

#[test]
fn only_tests_that_link_the_device_feature_are_tagged() {
    let files = files(&members());
    let user = &files["user/BUILD.bazel"];
    let cuda = rule(user, "t_cuda_test").expect("the cuda world builds user's test");
    assert!(cuda.contains("\"external\",\n        \"gpu\",\n"), "{cuda}");
    let plain_test = rule(user, "t_test").expect("the testing world builds user's test");
    assert!(!plain_test.contains("gpu"), "{plain_test}");
    let unit = rule(user, "unit_cuda_test").expect("and its unit tests");
    assert!(unit.contains("\"gpu\""), "{unit}");
    // plain reaches no device feature: the cuda world has nothing new to build for it.
    let plain = &files["plain/BUILD.bazel"];
    assert!(rule(plain, "p_test").is_some());
    assert!(rule(plain, "p_cuda_test").is_none(), "{plain}");
    assert!(rule(plain, "plain_cuda_testing").is_some_and(|r| r.starts_with("alias(")));
    assert!(!plain.contains("\"gpu\""), "{plain}");
}

#[test]
fn a_testing_world_that_builds_the_device_member_with_its_feature_is_refused() {
    let mut members = members();
    // A dev-dependency asks for example-memory/cuda: `cargo test --workspace` would open the card.
    members[2]
        .deps
        .push(("example-memory", true, Some("example-memory"), &["cuda"]));
    let ws = workspace(&members, "/w", "/").expect("the fixture loads");
    let error = generate(&ws).expect_err("the generator refuses");
    assert!(
        error.contains("testing world resolves example-memory"),
        "{error}"
    );
}

#[test]
fn a_production_feature_one_member_turns_on_for_another_is_refused() {
    // user's normal dependency turns on plain's `testing`: plain's one production target cannot serve both.
    let mut on = members();
    on[1]
        .deps
        .push(("plain", false, Some("plain"), &["testing"]));
    // user takes plain without its defaults, which turn on `x`: user alone would link a plain without `x`.
    let mut off = members();
    off[1]
        .deps
        .push(("plain", false, Some("plain"), &["!default"]));
    for members in [on, off] {
        let ws = workspace(&members, "/w", "/").expect("the fixture loads");
        let error = generate(&ws).expect_err("the generator refuses");
        assert!(
            error.contains("plain's production features differ"),
            "{error}"
        );
    }
    // An empty `default` turns on nothing: example-memory without it is the same library.
    let mut empty = members();
    empty[2].deps.push((
        "example-memory",
        false,
        Some("example-memory"),
        &["!default"],
    ));
    generate(&workspace(&empty, "/w", "/").expect("the fixture loads"))
        .expect("an empty default may differ");
}

#[test]
fn unmodelled_manifests_are_refused() {
    let mut weak = members();
    weak[1].features = &[("cuda", &["example-memory?/cuda"])];
    let ws = workspace(&weak, "/w", "/").expect("the fixture loads");
    assert!(generate(&ws).expect_err("weak features").contains("weak"));

    let mut stray = members();
    stray[1]
        .deps
        .push(("elsewhere", false, Some("../elsewhere"), &[]));
    assert!(
        workspace(&stray, "/w", "/")
            .expect_err("outside path")
            .contains("outside")
    );
}

#[test]
fn windows_paths_generate_the_same_files() {
    let windows = workspace(&members(), r"C:\w", r"\").expect("the Windows fixture loads");
    assert_eq!(generate(&windows).expect("generates"), files(&members()));
}

#[test]
fn a_dependency_feature_turns_on_the_feature_named_after_an_optional_dependency() {
    // user's `extra` asks for plain/testing through an optional plain, and user declares a feature `plain` for it: Cargo
    // turns that feature on too, so the code under cfg(feature = "plain") is built.
    let mut members = members();
    members[1].features = &[
        ("cuda", &["example-memory/cuda"]),
        ("default", &["extra"]),
        ("extra", &["plain/testing"]),
        ("plain", &["dep:plain"]),
    ];
    members[1]
        .deps
        .push(("plain", false, Some("plain"), &["?optional"]));
    let ws = workspace(&members, "/w", "/").expect("the fixture loads");
    let resolved = resolve_world(&ws, World::Testing).expect("resolves");
    assert_eq!(resolved.features_of("user"), ["default", "extra", "plain"]);
    assert!(resolved.has("plain", "testing"));
}

#[test]
fn a_workspace_without_the_device_feature_is_refused() {
    // Renamed away, the device feature would leave every cuda test untagged and the testing world unchecked.
    let mut members = members();
    members[0].features = &[("gpu", &[]), ("default", &[])];
    members[1].features = &[("cuda", &["example-memory/gpu"])];
    let ws = workspace(&members, "/w", "/").expect("the fixture loads");
    let error = generate(&ws).expect_err("the generator refuses");
    assert!(
        error.contains("example-memory with the feature `cuda`"),
        "{error}"
    );
}

#[test]
fn a_library_named_other_than_its_package_is_refused() {
    let metadata = metadata(&members(), "/w", "/").replace(
        r#"{"name":"user","kind":["lib"]"#,
        r#"{"name":"other","kind":["lib"]"#,
    );
    let error = load(
        &json::parse(&metadata).expect("json"),
        &|_| Ok("[package]\n".to_owned()),
        config(),
    )
    .expect_err("a renamed library");
    assert!(error.contains("names its library `other`"), "{error}");
}

#[test]
fn a_dev_dependency_wider_than_a_target_specific_normal_one_reaches_the_unit_tests() {
    // plain needs libc on Unix only, and its tests on every OS: the unit tests take it on Windows.
    let mut members = members();
    members[2].deps.push(("libc", false, None, &[]));
    members[2].deps.push(("libc", true, None, &[]));
    let metadata = metadata(&members, "/w", "/").replacen(
        r#""name":"libc","kind":null,"rename":null,"target":null"#,
        r#""name":"libc","kind":null,"rename":null,"target":"cfg(unix)""#,
        1,
    );
    let ws = load(
        &json::parse(&metadata).expect("json"),
        &|path| {
            Ok(if path == "l.json" {
                "{\"crates\":{}}"
            } else if path == "MODULE.bazel" {
                MODULE
            } else {
                "[package]\n"
            }
            .to_owned())
        },
        Config {
            crate_lock: Some("l.json".to_owned()),
            ..config()
        },
    )
    .expect("the fixture loads");
    let files = generate(&ws).expect("generates");
    let unit = rule(&files["plain/BUILD.bazel"], "unit_test").expect("plain's unit tests");
    assert!(unit.contains("windows"), "{unit}");
    assert!(unit.contains("@crates//:libc"), "{unit}");
}

/// `app`, whose `cuda` turns on the git dependency `ext`'s `cuda`, with the test `t`.
fn git_dependency_user<'a>() -> Vec<Fixture<'a>> {
    vec![Fixture {
        name: "app",
        features: &[("cuda", &["ext/cuda"])],
        deps: vec![("ext", false, None, &["!default"])],
        tests: &["t"],
    }]
}

const GIT_DEPENDENCY_CONFIG: &str = "[device]\nfeature = \"cuda\"\nexternal = [\"ext\"]\n\n\
    [external.crates]\next = \"@m//ext\"\n\n[packages.app]\ncompile_data = [\"kernels/**\"]\n\
    test_data = [\"//:testdata\"]\n\n[root]\nfilegroups = { testdata = [\"testdata/**\"] }\n";

fn generate_with(
    members: &[Fixture],
    config: &str,
    manifest: &dyn Fn(&str) -> Result<String, String>,
) -> BTreeMap<String, String> {
    let metadata = json::parse(&metadata(members, "/w", "/")).expect("json");
    let config = Config::parse(config).expect("the configuration parses");
    generate(&load(&metadata, manifest, config).expect("the fixture loads")).expect("generates")
}

#[test]
fn a_git_dependency_takes_the_label_of_each_world_and_its_device_feature_opens_the_card() {
    let files = generate_with(&git_dependency_user(), GIT_DEPENDENCY_CONFIG, &|_| {
        Ok("[package]\n".to_owned())
    });
    let app = &files["app/BUILD.bazel"];
    for (lib, label) in [
        ("app", "\"@m//ext:ext\""),
        ("app_testing", "\"@m//ext:ext_testing\""),
        ("app_cuda_testing", "\"@m//ext:ext_cuda_testing\""),
    ] {
        let rule = rule(app, lib).expect("a library per world");
        assert!(rule.contains(&format!("deps = [{label}]")), "{rule}");
    }
    assert!(!app.contains("@crates//:ext"), "{app}");
    let test = rule(app, "t_test").expect("the testing world's test");
    assert!(!test.contains("gpu"), "{test}");
    let cuda = rule(app, "t_cuda_test").expect("the device world's test");
    assert!(cuda.contains("\"@m//ext:ext_cuda_testing\""), "{cuda}");
    assert!(cuda.contains("\"external\",\n        \"gpu\",\n"), "{cuda}");
}

#[test]
fn package_data_and_root_filegroups_come_from_the_configuration() {
    let files = generate_with(&git_dependency_user(), GIT_DEPENDENCY_CONFIG, &|_| {
        Ok("[package]\n".to_owned())
    });
    let root = &files["BUILD.bazel"];
    let testdata = rule(root, "testdata").expect("the configured filegroup");
    assert!(testdata.contains("glob([\"testdata/**\"])"), "{testdata}");
    let app = &files["app/BUILD.bazel"];
    assert!(
        rule(app, "app").is_some_and(|r| r.contains("\"kernels/**\"")),
        "{app}"
    );
    let test = rule(app, "t_test").expect("the test");
    // A test that reads the data gets it at run time and at compile time (include_bytes!), from CARGO_MANIFEST_DIR.
    assert!(
        test.contains("compile_data = [\"//:testdata\"] + glob("),
        "{test}"
    );
    assert!(test.contains("data = [\"//:testdata\"]"), "{test}");
    assert!(test.contains("\"CARGO_MANIFEST_DIR\": \"app\""), "{test}");
}

#[test]
fn a_member_inherits_the_workspace_lints() {
    let manifest = |path: &str| -> Result<String, String> {
        Ok(match path {
            "Cargo.toml" => {
                "[workspace]\n\n[workspace.lints.rust]\nunsafe_code = \"forbid\"\n".to_owned()
            }
            _ => "[package]\nname = \"app\"\n\n[lints]\nworkspace = true\n".to_owned(),
        })
    };
    let files = generate_with(&git_dependency_user(), GIT_DEPENDENCY_CONFIG, &manifest);
    let lints = rule(&files["app/BUILD.bazel"], "lints").expect("the lint config");
    assert!(lints.contains("\"unsafe_code\": \"forbid\""), "{lints}");
    let mixed = |path: &str| -> Result<String, String> {
        Ok(match path {
            "Cargo.toml" => "[workspace]\n".to_owned(),
            _ => {
                "[package]\n\n[lints]\nworkspace = true\n\n[lints.rust]\nunsafe_code = \"forbid\"\n"
                    .to_owned()
            }
        })
    };
    let metadata = json::parse(&metadata(&git_dependency_user(), "/w", "/")).expect("json");
    let config = Config::parse(GIT_DEPENDENCY_CONFIG).expect("parses");
    let error = load(&metadata, &mixed, config).expect_err("inherited and own lints at once");
    assert!(error.contains("one or the other"), "{error}");
}

#[test]
fn each_package_metadata_key_reaches_its_target() {
    let bin = r#"{"name":"tool","kind":["bin"],"crate_types":["bin"],"src_path":"/w/app/src/main.rs","edition":"2024","test":true,"doctest":false}"#;
    let bazel = r#"{"bazel":{"test":{"t":{"cpus":4,"tags":["manual","a","manual"],"workspace_sources":true,"cargo":true,"size":"large","timeout":"long","data":["//:scripts/x.py"],"env":{"SCRIPT":"$(rootpath //:scripts/x.py)"}}},"bin":{"tool":{"root_alias":"tool","tags":["manual"],"cpus":2,"size":"small","timeout":"short","env":{"HOST":"x"},"data":["//:fixtures"]}}}}"#;
    let metadata = metadata(&git_dependency_user(), "/w", "/")
        .replacen("\"targets\":[", &format!("\"targets\":[{bin},"), 1)
        .replacen("\"metadata\":null", &format!("\"metadata\":{bazel}"), 1);
    let config = Config::parse(GIT_DEPENDENCY_CONFIG).expect("the configuration parses");
    let ws = load(
        &json::parse(&metadata).expect("json"),
        &|_| Ok("[package]\n".to_owned()),
        config,
    )
    .expect("the fixture loads");
    let files = generate(&ws).expect("generates");
    let app = &files["app/BUILD.bazel"];
    let test = rule(app, "t_test").expect("the test");
    assert!(
        test.contains("\"a\",\n        \"cpu:4\",\n        \"manual\","),
        "{test}"
    );
    assert!(test.contains("size = \"large\""), "{test}");
    assert!(test.contains("timeout = \"long\""), "{test}");
    assert!(test.contains("\"//:scripts/x.py\""), "{test}");
    assert!(
        test.contains("\"SCRIPT\": \"$(rootpath //:scripts/x.py)\""),
        "{test}"
    );
    assert!(test.contains("\"//:workspace_sources\""), "{test}");
    assert!(test.contains("\"CARGO_MANIFEST_DIR\": \"app\""), "{test}");
    assert!(
        test.contains("\"@rules_rust//cargo:current_cargo_toolchain\""),
        "{test}"
    );
    assert!(
        test.contains("\"CARGO\": \"$(rootpath @rules_rust//cargo:current_cargo_toolchain)\""),
        "{test}"
    );
    // The keys belong to the test they name: the device world's copy of it gets them, other targets do not.
    assert!(
        rule(app, "t_cuda_test").is_some_and(|r| r.contains("\"cpu:4\"")
            && r.contains("\"manual\"")
            && r.contains("\"gpu\"")),
        "{app}"
    );
    assert!(
        rule(app, "unit_test").is_some_and(|r| !r.contains("cpu:")
            && !r.contains("CARGO\"")
            && !r.contains("size =")),
        "{app}"
    );
    // The bin's own test takes the bin table's size, timeout and env; `cpus` and `data` stay with the binary.
    let bin_test = rule(app, "tool_bin_test").expect("the bin's test");
    assert!(bin_test.contains("size = \"small\""), "{bin_test}");
    assert!(bin_test.contains("timeout = \"short\""), "{bin_test}");
    assert!(bin_test.contains("\"HOST\": \"x\""), "{bin_test}");
    assert!(!bin_test.contains("cpu:2"), "{bin_test}");
    assert!(bin_test.contains("\"manual\""), "{bin_test}");
    let tool = rule(app, "tool").expect("the binary");
    assert!(!tool.contains("manual"), "{tool}");
    assert!(!bin_test.contains("//:fixtures"), "{bin_test}");
    // The package's config `test_data` gives the bin test its `//:testdata` as before; the bin table does not.
    assert!(
        bin_test.contains("data = [\"//:testdata\"]") || bin_test.contains("\"//:testdata\"]"),
        "{bin_test}"
    );
    let alias = rule(&files["BUILD.bazel"], "tool").expect("the root alias");
    assert!(alias.contains("actual = \"//app:tool\""), "{alias}");
}

/// The generated files of the git-dependency fixture whose `app` package has `[package.metadata.bazel]` `bazel`.
fn app_build(bazel: &str) -> Result<BTreeMap<String, String>, String> {
    let metadata = metadata(&git_dependency_user(), "/w", "/").replacen(
        "\"metadata\":null",
        &format!("\"metadata\":{{\"bazel\":{bazel}}}"),
        1,
    );
    let config = Config::parse(GIT_DEPENDENCY_CONFIG).expect("the configuration parses");
    let ws = load(
        &json::parse(&metadata).expect("json"),
        &|_| Ok("[package]\n".to_owned()),
        config,
    )?;
    generate(&ws)
}

#[test]
fn a_tag_that_cannot_be_kept_is_refused_naming_the_test_the_key_and_the_value() {
    for (value, shown) in [
        (r#"[""]"#, "``"),
        (r#"["a b"]"#, "`a b`"),
        (r#"["a\tb"]"#, "`a\tb`"),
        (r#"["cpu:2"]"#, "`cpu:2`"),
        (r#"["gpu"]"#, "`gpu`"),
        (r#"["external"]"#, "`external`"),
        (r#"[3]"#, "`3` is not a string"),
        (r#""manual""#, "`manual` is not a list"),
    ] {
        let bazel = format!(r#"{{"test":{{"t":{{"tags":{value}}}}}}}"#);
        let error = app_build(&bazel).expect_err(value);
        assert!(
            error.contains("app's [package.metadata.bazel].test.t.tags"),
            "{value}: {error}"
        );
        assert!(error.contains(shown), "{value}: {error}");
    }
}

#[test]
fn a_data_label_reaches_the_test_with_a_runfiles_path() {
    let files = app_build(r#"{"test":{"t":{"data":["//:scripts/x.py"]}}}"#).expect("generates");
    let test = rule(&files["app/BUILD.bazel"], "t_test").expect("the test");
    assert!(test.contains("\"//:scripts/x.py\""), "{test}");
    assert!(test.contains("\"CARGO_MANIFEST_DIR\": \"app\""), "{test}");
}

#[test]
fn env_names_a_data_label() {
    // `$(location)` and `$(rootpaths)` are Bazel's to resolve against data, deps and srcs: the generator writes them through.
    let files = app_build(
        r#"{"test":{"t":{"data":["//:scripts/x.py","//app:helper","@cef//:cef"],"env":{"SCRIPT":"$(rootpath //:scripts/x.py)","HELPER":"$(location :helper)","CEF":"$(rootpaths @cef)"}}}}"#,
    )
    .expect("generates");
    let test = rule(&files["app/BUILD.bazel"], "t_test").expect("the test");
    assert!(
        test.contains("\"SCRIPT\": \"$(rootpath //:scripts/x.py)\""),
        "{test}"
    );
    assert!(
        test.contains("\"HELPER\": \"$(location :helper)\""),
        "{test}"
    );
    assert!(test.contains("\"CEF\": \"$(rootpaths @cef)\""), "{test}");
}

#[test]
fn env_refuses_a_variable_the_generator_sets() {
    let error = app_build(r#"{"test":{"t":{"cargo":true,"env":{"CARGO":"/x"}}}}"#)
        .expect_err("the generator sets CARGO");
    assert!(error.contains("env.CARGO"), "{error}");
}

#[test]
fn an_env_value_that_is_not_a_string_names_its_variable() {
    let error =
        app_build(r#"{"test":{"t":{"env":{"HOST":3}}}}"#).expect_err("a number is not a string");
    assert!(error.contains("env.HOST"), "{error}");
}

#[test]
fn a_bad_size_or_timeout_is_refused_naming_the_key_and_the_value() {
    let error = app_build(r#"{"test":{"t":{"size":"huge"}}}"#).expect_err("a size Bazel lacks");
    assert!(error.contains("size") && error.contains("huge"), "{error}");
    let error =
        app_build(r#"{"test":{"t":{"timeout":"forever"}}}"#).expect_err("a timeout Bazel lacks");
    assert!(
        error.contains("timeout") && error.contains("forever"),
        "{error}"
    );
}

#[test]
fn in_the_device_world_any_mapped_external_crate_opens_the_card() {
    // `ext` is mapped but not in `device.external`: its device build may still open the card.
    let config = GIT_DEPENDENCY_CONFIG.replace("external = [\"ext\"]\n", "");
    let files = generate_with(&git_dependency_user(), &config, &|_| {
        Ok("[package]\n".to_owned())
    });
    let app = &files["app/BUILD.bazel"];
    let test = rule(app, "t_test").expect("the testing world's test");
    assert!(!test.contains("gpu"), "{test}");
    let cuda = rule(app, "t_cuda_test").expect("the device world's test");
    assert!(cuda.contains("\"external\",\n        \"gpu\",\n"), "{cuda}");
}

/// A consumer whose workspace dependencies turn `cuda` on for the third-party crate `gpu` (no member declares it):
/// - `lib` depends on `gpu` with `cuda`, with the test `l`;
/// - `app` depends only on `lib`, with the test `a`;
/// - `quiet` depends on `lib` and never opens the card, with the test `q`;
/// - `plain` reaches no `gpu`, with the test `p`.
fn third_party_workspace<'a>() -> Vec<Fixture<'a>> {
    vec![
        Fixture {
            name: "lib",
            features: &[],
            deps: vec![("gpu", false, None, &["cuda"])],
            tests: &["l"],
        },
        Fixture {
            name: "app",
            features: &[],
            deps: vec![("lib", false, Some("lib"), &[])],
            tests: &["a"],
        },
        Fixture {
            name: "quiet",
            features: &[],
            deps: vec![("lib", false, Some("lib"), &[])],
            tests: &["q"],
        },
        Fixture {
            name: "plain",
            features: &[],
            deps: vec![],
            tests: &["p"],
        },
    ]
}

const DEVICE_ONLY: &str = "[device]\nfeature = \"cuda\"\n[root]\ncrate_lock = \"l.json\"\n";

fn try_generate(members: &[Fixture], config: &str) -> Result<BTreeMap<String, String>, String> {
    let metadata = json::parse(&metadata(members, "/w", "/")).expect("json");
    let config = Config::parse(config).expect("the configuration parses");
    let read = |path: &str| {
        Ok(if path == "l.json" {
            "{\"crates\":{}}"
        } else if path == "MODULE.bazel" {
            MODULE
        } else {
            "[package]\n"
        }
        .to_owned())
    };
    generate(&load(&metadata, &read, config)?)
}

fn tagged(files: &BTreeMap<String, String>, package: &str, test: &str) -> bool {
    let text = &files[&format!("{package}/BUILD.bazel")];
    rule(text, test)
        .expect("a test")
        .contains("\"external\",\n        \"gpu\",\n")
}

#[test]
fn tests_linking_a_third_party_crate_with_the_device_feature_are_tagged_without_naming_it() {
    let files = try_generate(&third_party_workspace(), DEVICE_ONLY).expect("generates");
    for (package, test) in [
        ("lib", "l_test"),
        ("lib", "unit_test"),
        ("lib", "doc_test"),
        ("app", "a_test"),
        ("app", "unit_test"),
        ("quiet", "q_test"),
    ] {
        assert!(tagged(&files, package, test), "{package}/{test}");
    }
    for test in ["p_test", "unit_test", "doc_test"] {
        assert!(!tagged(&files, "plain", test), "plain/{test}");
    }
    // The feature is on in every world already: there is no device world.
    assert!(!files["lib/BUILD.bazel"].contains("cuda"));
}

#[test]
fn card_tests_overrides_the_derived_tag_in_both_directions() {
    let config = format!(
        "{DEVICE_ONLY}[packages.quiet]\ncard_tests = false\n[packages.plain]\ncard_tests = true\n"
    );
    let files = try_generate(&third_party_workspace(), &config).expect("generates");
    assert!(!tagged(&files, "quiet", "q_test"));
    assert!(!tagged(&files, "quiet", "unit_test"));
    assert!(tagged(&files, "plain", "p_test"));
    assert!(tagged(&files, "app", "a_test"));
}

#[test]
fn a_package_marked_card_tests_without_any_device_feature_tags_its_dependents_too() {
    let files = try_generate(
        &third_party_workspace(),
        "[packages.lib]\ncard_tests = true\n",
    )
    .expect("generates");
    assert!(tagged(&files, "lib", "l_test"));
    assert!(tagged(&files, "app", "a_test"));
    assert!(!tagged(&files, "plain", "p_test"));
}

#[test]
fn a_second_device_feature_opens_the_card_too_and_each_declared_feature_must_be_resolved() {
    let mut members = third_party_workspace();
    members[0].deps = vec![("gpu", false, None, &["vulkan"])];
    members[3].deps = vec![("other", false, None, &["cuda"])];
    let config =
        "[device]\nfeature = \"cuda\"\nalso = [\"vulkan\"]\n[root]\ncrate_lock = \"l.json\"\n";
    let files = try_generate(&members, config).expect("generates");
    assert!(tagged(&files, "app", "a_test"));
    let error = try_generate(
        &members,
        &config.replace("[\"vulkan\"]", "[\"vulkan\", \"dead\"]"),
    )
    .expect_err("a dead `also` entry");
    assert!(error.contains("`dead`"), "{error}");
}

#[test]
fn a_device_feature_no_crate_resolves_is_refused() {
    let mut members = third_party_workspace();
    members[0].deps = vec![("gpu", false, None, &[])];
    let error = try_generate(&members, DEVICE_ONLY).expect_err("a stale declaration");
    assert!(error.contains("[device] declares"), "{error}");
}

#[test]
fn a_member_other_than_the_device_member_that_resolves_a_device_feature_opens_the_card() {
    // `engine` has `cuda`; `app` asks for it in a dev-dependency, and `eng2` turns it on by default.
    let members = vec![
        Fixture {
            name: "engine",
            features: &[("cuda", &[])],
            deps: vec![],
            tests: &["e"],
        },
        Fixture {
            name: "app",
            features: &[],
            deps: vec![("engine", true, Some("engine"), &["cuda"])],
            tests: &["a"],
        },
        Fixture {
            name: "eng2",
            features: &[("default", &["cuda"]), ("cuda", &[])],
            deps: vec![],
            tests: &["d"],
        },
        Fixture {
            name: "plain",
            features: &[],
            deps: vec![],
            tests: &["p"],
        },
    ];
    let files = try_generate(&members, DEVICE_ONLY).expect("generates");
    assert!(tagged(&files, "engine", "e_test"));
    assert!(tagged(&files, "app", "a_test"));
    assert!(tagged(&files, "eng2", "d_test"));
    assert!(!tagged(&files, "plain", "p_test"));
}

fn locked_workspace<'a>() -> Vec<Fixture<'a>> {
    // via_chain -> a -> b (cuda); via_default -> c (cuda: the lock's resolved features hold what a default or another
    // feature turned on); clean -> d.
    let on = |name: &'static str, krate: &'static str| Fixture {
        name,
        features: &[],
        deps: vec![(krate, false, None, &[])],
        tests: &["t"],
    };
    vec![
        on("via_chain", "a"),
        on("via_default", "c"),
        on("clean", "d"),
    ]
}

const LOCK: &str = r#"{"crates":{
  "a 1.0.0":{"name":"a","common_attrs":{"crate_features":{"common":["std"],"selects":{}},
     "deps":{"common":[],"selects":{"x86_64-unknown-linux-gnu":[{"id":"b 1.0.0","target":"b"}]}}}},
  "b 1.0.0":{"name":"b","common_attrs":{"crate_features":{"common":[],"selects":{"x86_64-unknown-linux-gnu":["cuda"]}}}},
  "c 2.0.0":{"name":"c","common_attrs":{"crate_features":{"common":["default","gpu-accel","cuda"],"selects":{}}}},
  "d 1.0.0":{"name":"d","common_attrs":{"crate_features":{"common":["default"],"selects":{}},"deps":{"common":[{"id":"a 1.0.0"}]}}}
}}"#;

#[test]
fn the_crate_lock_gives_the_features_and_links_third_party_crates_resolve_to() {
    let config = DEVICE_ONLY.to_owned();
    let metadata = json::parse(&metadata(&locked_workspace(), "/w", "/")).expect("json");
    let load_with = |config: &str, lock: &str| {
        let lock = lock.to_owned();
        let read = move |path: &str| {
            if path == "l.json" {
                Ok(lock.clone())
            } else if path == "MODULE.bazel" {
                Ok(MODULE.to_owned())
            } else {
                Ok("[package]\n".to_owned())
            }
        };
        load(&metadata, &read, Config::parse(config).expect("config"))
    };
    let files = generate(&load_with(&config, LOCK).expect("loads")).expect("generates");
    assert!(tagged(&files, "via_chain", "t_test"), "a transitive chain");
    assert!(
        tagged(&files, "via_default", "t_test"),
        "a resolved feature"
    );
    // `d` links `a`, which links `b`: the chain reaches it too.
    assert!(tagged(&files, "clean", "t_test"));
    let no_chain = LOCK.replace("\"id\":\"b 1.0.0\"", "\"id\":\"z 1.0.0\"");
    let files = generate(&load_with(&config, &no_chain).expect("loads")).expect("generates");
    assert!(!tagged(&files, "via_chain", "t_test"));
    assert!(tagged(&files, "via_default", "t_test"));
    assert!(!tagged(&files, "clean", "t_test"));
    // The lock is part of the input: missing, it is an error naming it, not a silent loss of tags.
    let missing = |path: &str| -> Result<String, String> {
        if path == "l.json" {
            Err("reading l.json: gone".to_owned())
        } else if path == "MODULE.bazel" {
            Ok(MODULE.to_owned())
        } else {
            Ok("[package]\n".to_owned())
        }
    };
    let error = load(&metadata, &missing, Config::parse(&config).expect("config"))
        .expect_err("a missing crate lock");
    assert!(error.contains("l.json"), "{error}");
}

#[test]
fn card_tests_on_a_non_member_or_that_changes_nothing_is_refused() {
    let error = try_generate(
        &third_party_workspace(),
        &format!("{DEVICE_ONLY}[packages.ghost]\ncard_tests = true\n"),
    )
    .expect_err("not a member");
    assert!(
        error.contains("ghost") && error.contains("not a workspace member"),
        "{error}"
    );
    let error = try_generate(
        &third_party_workspace(),
        &format!("{DEVICE_ONLY}[packages.plain]\ncard_tests = false\n"),
    )
    .expect_err("hides nothing");
    assert!(
        error.contains("plain") && error.contains("changes nothing"),
        "{error}"
    );
}

#[test]
fn card_tests_false_does_not_untag_what_the_device_member_tags() {
    // The producer's shape: `user`'s device-world tests link the device member and stay tagged; a `false` on it is refused as
    // changing nothing in the world where nothing else tags it.
    let config = "[device]\nmember = \"example-memory\"\nfeature = \"cuda\"\n[packages.user]\ncard_tests = false\n";
    let ws = workspace(&members(), "/w", "/").expect("loads");
    let mut ws = ws;
    ws.config = Config::parse(config).expect("config");
    let error = generate(&ws).expect_err("hides nothing");
    assert!(error.contains("changes nothing"), "{error}");
}

#[test]
fn a_device_workspace_with_third_party_dependencies_needs_the_crate_lock() {
    let metadata = json::parse(&metadata(&third_party_workspace(), "/w", "/")).expect("json");
    let read = |_: &str| Ok("[package]\n".to_owned());
    let config = Config::parse("[device]\nfeature = \"cuda\"\n").expect("config");
    let error = load(&metadata, &read, config).expect_err("no crate lock");
    assert!(
        error.contains("lib")
            && error.contains("gpu")
            && error.contains("lockfile")
            && error.contains("crate_lock"),
        "{error}"
    );
    // Without third-party dependencies there is nothing to resolve: no lock needed.
    let own = vec![Fixture {
        name: "solo",
        features: &[("cuda", &[])],
        deps: vec![],
        tests: &["t"],
    }];
    let metadata = json::parse(&self::metadata(&own, "/w", "/")).expect("json");
    let config = Config::parse("[device]\nfeature = \"cuda\"\n").expect("config");
    load(&metadata, &read, config).expect("loads without a crate lock");
}

#[test]
fn a_crate_lock_that_is_not_the_hubs_lockfile_is_refused_when_the_generator_loads() {
    let metadata = json::parse(&metadata(&third_party_workspace(), "/w", "/")).expect("json");
    let read = |path: &str| {
        Ok(match path {
            "l.json" => "{\"crates\":{}}",
            "MODULE.bazel" => "lockfile = \"//:elsewhere.json\",\n",
            _ => "[package]\n",
        }
        .to_owned())
    };
    let error = load(
        &metadata,
        &read,
        Config::parse(DEVICE_ONLY).expect("config"),
    )
    .expect_err("a crate lock the hub does not use");
    assert!(
        error.contains("l.json") && error.contains("elsewhere.json"),
        "{error}"
    );
}

#[test]
fn the_stale_test_gets_the_crate_lock_in_its_data_without_a_lock_check() {
    let stale_test = |config: &str| {
        let files = try_generate(&third_party_workspace(), config).expect("generates");
        rule(&files["BUILD.bazel"], "bazel_gen_stale_test")
            .expect("the stale test")
            .to_owned()
    };
    // The generator reads the crate lock on every run, so it must reach the test's runfiles when the lock is not checked too.
    let unchecked = stale_test("[root]\ncrate_lock = \"l.json\"\nlock_check = false\n");
    assert!(unchecked.contains("\"l.json\""), "{unchecked}");
    assert!(!unchecked.contains("lock = "), "{unchecked}");
    let checked = stale_test("[root]\ncrate_lock = \"l.json\"\n");
    assert!(checked.contains("lock = \"l.json\""), "{checked}");
    // Every crate-lock test reads MODULE.bazel to check the hub's lockfile.
    assert!(checked.contains("\"MODULE.bazel\""), "{checked}");
}

/// The fixture's workspace with `keep` and `filegroups` configured, checked against a scratch root holding `files`.
fn keep_workspace(
    tag: &str,
    files: &[&str],
    ignore: &str,
    keep: &[&str],
    filegroups: &[(&str, &str)],
) -> Result<(Workspace, BTreeMap<String, String>), String> {
    keep_workspace_of(&members(), tag, files, ignore, keep, filegroups)
}

fn keep_workspace_of(
    members: &[Fixture],
    tag: &str,
    files: &[&str],
    ignore: &str,
    keep: &[&str],
    filegroups: &[(&str, &str)],
) -> Result<(Workspace, BTreeMap<String, String>), String> {
    let root = std::env::temp_dir().join(format!("bazel-gen-keep-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    for file in files {
        let at = root.join(file);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, "").unwrap();
    }
    std::fs::write(root.join(".bazelignore"), ignore).unwrap();
    let metadata = json::parse(&metadata(members, "/w", "/"))?;
    let mut config = config();
    config.keep = keep.iter().map(|d| (*d).to_owned()).collect();
    for (name, glob) in filegroups {
        config
            .filegroups
            .insert((*name).to_owned(), vec![(*glob).to_owned()]);
    }
    let ws = load(&metadata, &|_| Ok("[package]\n".to_owned()), config)?;
    let checked =
        crate::check_keep_members(&ws).and_then(|()| crate::check_keep_on_disk(&ws, &root));
    let _ = std::fs::remove_dir_all(&root);
    checked?;
    let files = generate(&ws)?;
    Ok((ws, files))
}

#[test]
fn a_kept_package_is_left_alone_and_sees_the_tests() {
    let (ws, files) = keep_workspace(
        "ok",
        &["ci/gpu/BUILD.bazel", "ci/other/BUILD"],
        "",
        &["ci/gpu", "ci/other"],
        &[],
    )
    .expect("a kept package outside every member is accepted");
    let visible =
        "visibility = [\n        \"//ci/gpu:__pkg__\",\n        \"//ci/other:__pkg__\",\n    ]";
    let user = &files["user/BUILD.bazel"];
    for name in ["t_test", "t_cuda_test"] {
        let test = rule(user, name).expect("the test");
        assert!(test.contains(visible), "{test}");
    }
    let unit = rule(&files["plain/BUILD.bazel"], "unit_test").expect("the unit test");
    assert!(unit.contains(visible), "{unit}");
    // The kept package's BUILD file is neither generated nor reported.
    assert!(!files.keys().any(|path| path.starts_with("ci/")));
    let on_disk = [
        "BUILD.bazel",
        "ci/gpu/BUILD.bazel",
        "ci/gpu/sub/BUILD",
        "x/BUILD",
    ]
    .map(str::to_owned);
    assert_eq!(
        crate::extra_build_files(&files, &ws.config.keep, &on_disk),
        ["ci/gpu/sub/BUILD", "x/BUILD"]
    );
}

#[test]
fn a_kept_dir_in_a_member_or_missing_is_refused() {
    let refused = |tag: &str, files: &[&str], ignore: &str, keep: &str, groups: &[(&str, &str)]| {
        let error = keep_workspace(tag, files, ignore, &[keep], groups)
            .err()
            .unwrap_or_else(|| panic!("{tag}: keep `{keep}` was accepted"));
        assert!(
            error.contains("keep") && error.contains(keep),
            "{tag}: {error}"
        );
    };
    refused("member", &["user/BUILD.bazel"], "", "user", &[]);
    refused("inside", &["user/ci/BUILD.bazel"], "", "user/ci", &[]);
    refused(
        "ignored",
        &["ci/gpu/BUILD.bazel"],
        "ci/gpu\n",
        "ci/gpu",
        &[],
    );
    refused(
        "ignored-parent",
        &["ci/gpu/BUILD.bazel"],
        "ci\n",
        "ci/gpu",
        &[],
    );
    refused("missing", &["ci/gpu/t.sh"], "", "ci/gpu", &[]);
    refused(
        "glob",
        &["ci/gpu/BUILD.bazel", "ci/gpu/data/a.bin"],
        "",
        "ci/gpu",
        &[("data", "ci/**/*.bin")],
    );
}

#[test]
fn a_workspace_without_keep_generates_no_visibility_on_tests() {
    let (_, files) = keep_workspace("none", &[], "", &[], &[]).expect("generates");
    for (file, name) in [
        ("user", "t_test"),
        ("user", "t_cuda_test"),
        ("plain", "unit_test"),
    ] {
        let test = rule(&files[&format!("{file}/BUILD.bazel")], name).expect("the test");
        assert!(!test.contains("visibility"), "{test}");
    }
}

#[test]
fn a_kept_dir_a_glob_does_not_reach_is_accepted_and_the_runfiles_copy_is_not_checked() {
    keep_workspace(
        "glob-miss",
        &["ci/gpu/BUILD.bazel", "ci/gpu/data/a.txt"],
        "",
        &["ci/gpu"],
        &[("data", "ci/**/*.bin")],
    )
    .expect("no file is matched");
    // The runfiles copy has no kept package: only the member checks run.
    let metadata = json::parse(&metadata(&members(), "/w", "/")).unwrap();
    let mut config = config();
    config.keep = vec!["ci/gpu".to_owned()];
    let ws = load(&metadata, &|_| Ok("[package]\n".to_owned()), config).unwrap();
    crate::check_keep_members(&ws).expect("a kept dir missing from the runfiles is fine");
}

#[test]
fn symlinks_and_ignored_subdirs_of_a_kept_dir_are_not_walked() {
    #[cfg(unix)]
    {
        let root =
            std::env::temp_dir().join(format!("bazel-gen-keep-{}-links", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("ci/gpu/ign")).unwrap();
        std::fs::write(root.join("ci/gpu/BUILD.bazel"), "").unwrap();
        std::fs::write(root.join("ci/gpu/ign/a.bin"), "").unwrap();
        std::os::unix::fs::symlink("gone", root.join("ci/gpu/dangling.bin")).unwrap();
        std::os::unix::fs::symlink(".", root.join("ci/gpu/loop")).unwrap();
        std::fs::write(root.join(".bazelignore"), "ci/gpu/ign\n").unwrap();
        let metadata = json::parse(&metadata(&members(), "/w", "/")).unwrap();
        let mut config = config();
        config.keep = vec!["ci/gpu".to_owned()];
        config
            .filegroups
            .insert("data".to_owned(), vec!["ci/**/ign/*.bin".to_owned()]);
        let ws = load(&metadata, &|_| Ok("[package]\n".to_owned()), config).unwrap();
        let checked = crate::check_keep_on_disk(&ws, &root);
        let _ = std::fs::remove_dir_all(&root);
        checked.expect("links and the ignored subdirectory do not fail the walk");
    }
}

#[test]
fn a_kept_dirs_nested_packages_members_and_cargo_output_are_not_walked() {
    let mut fixtures = members();
    fixtures.push(Fixture {
        name: "ci/tool",
        features: &[],
        deps: vec![],
        tests: &[],
    });
    keep_workspace_of(
        &fixtures,
        "nested",
        &[
            "ci/BUILD.bazel",
            "ci/Cargo.toml",
            "ci/tool/a.bin",
            "ci/sub/BUILD",
            "ci/sub/b.bin",
            "ci/target/c.bin",
        ],
        "",
        &["ci"],
        &[("data", "ci/**/*.bin")],
    )
    .expect("those files were already cut from the root glob");
}

#[cfg(unix)]
#[test]
fn a_symlink_to_a_directory_in_the_root_is_followed_and_one_outside_is_not() {
    let make = |tag: &str, target: &str| {
        let root =
            std::env::temp_dir().join(format!("bazel-gen-keep-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("ci/gpu")).unwrap();
        std::fs::create_dir_all(root.join("other")).unwrap();
        std::fs::write(root.join("ci/gpu/BUILD.bazel"), "").unwrap();
        std::fs::write(root.join("other/b.bin"), "").unwrap();
        let outside = root
            .join("..")
            .join(format!("bazel-gen-keep-{}-{tag}-out", std::process::id()));
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(outside.join("c.bin"), "").unwrap();
        let link = if target == "other" {
            root.join("other")
        } else {
            outside.clone()
        };
        std::os::unix::fs::symlink(link, root.join("ci/gpu/link")).unwrap();
        std::os::unix::fs::symlink("..", root.join("ci/gpu/up")).unwrap();
        let metadata = json::parse(&metadata(&members(), "/w", "/")).unwrap();
        let mut config = config();
        config.keep = vec!["ci/gpu".to_owned()];
        config
            .filegroups
            .insert("data".to_owned(), vec!["**/*.bin".to_owned()]);
        let ws = load(&metadata, &|_| Ok("[package]\n".to_owned()), config).unwrap();
        let checked = crate::check_keep_on_disk(&ws, &root);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&outside);
        checked
    };
    let error = make("link-in", "other").expect_err("the link reaches a globbed file");
    assert!(error.contains("ci/gpu/link/b.bin"), "{error}");
    make("link-out", "outside").expect("a link out of the root is not followed");
}

#[test]
fn a_package_inside_a_kept_dir_is_named_as_such() {
    let keep = ["ci".to_owned(), "ci/gpu".to_owned()];
    assert_eq!(
        crate::kept_ancestor("ci/gpu/sub/BUILD", &keep),
        Some("ci/gpu")
    );
    assert_eq!(crate::kept_ancestor("ci/x/BUILD", &keep), Some("ci"));
    assert_eq!(crate::kept_ancestor("cix/BUILD", &keep), None);
    assert_eq!(crate::kept_ancestor("ci/BUILD", &keep), Some("ci"));
}

/// The fixture's metadata with `user`'s library of kind `kind` and crate types `crate_types` (JSON lists).
fn user_library(kind: &str, crate_types: &str) -> String {
    metadata(&members(), "/w", "/").replace(
        r#"{"name":"user","kind":["lib"],"crate_types":["lib"]"#,
        &format!(r#"{{"name":"user","kind":{kind},"crate_types":{crate_types}"#),
    )
}

/// The generated files of the fixture's metadata `text`.
fn generate_text(text: &str) -> Result<BTreeMap<String, String>, String> {
    let ws = load(
        &json::parse(text)?,
        &|_| Ok("[package]\n".to_owned()),
        config(),
    )?;
    generate(&ws)
}

#[test]
fn a_library_that_is_also_a_cdylib_gets_a_shared_library_with_the_library_attributes() {
    let files = generate_text(&user_library(
        r#"["cdylib","rlib"]"#,
        r#"["cdylib","rlib"]"#,
    ))
    .expect("a cdylib and rlib library generates");
    let user = &files["user/BUILD.bazel"];
    let library = rule(user, "user").expect("the rlib");
    let shared = rule(user, "user_cdylib").expect("the shared library");
    let expected = library
        .replacen("rust_library", "rust_shared_library", 1)
        .replacen("    name = \"user\",", "    name = \"user_cdylib\",", 1);
    assert_eq!(shared, expected);
    assert_eq!(user.matches("rust_shared_library(").count(), 1);
    assert!(user.contains("\"rust_shared_library\""), "{user}");
}

#[test]
fn a_cdylib_library_is_accepted_in_either_order_and_with_lib_or_rlib() {
    for (kind, crate_types) in [
        (r#"["rlib","cdylib"]"#, r#"["rlib","cdylib"]"#),
        (r#"["lib","cdylib"]"#, r#"["cdylib","lib"]"#),
    ] {
        let files = generate_text(&user_library(kind, crate_types))
            .unwrap_or_else(|e| panic!("{kind} {crate_types}: {e}"));
        let user = &files["user/BUILD.bazel"];
        assert!(rule(user, "user_cdylib").is_some(), "{kind}: {user}");
    }
}

#[test]
fn a_cdylib_alone_or_a_staticlib_library_is_refused_naming_its_crate_type() {
    for (kind, crate_types, named) in [
        (r#"["cdylib"]"#, r#"["cdylib"]"#, "cdylib"),
        (
            r#"["staticlib","rlib"]"#,
            r#"["staticlib","rlib"]"#,
            "staticlib",
        ),
    ] {
        let error = generate_text(&user_library(kind, crate_types)).expect_err("refused");
        assert!(error.contains(named), "{error}");
    }
}

#[test]
fn the_lib_table_sets_the_unit_tests_size_and_timeout() {
    let files = app_build(r#"{"lib":{"size":"large","timeout":"long"}}"#).expect("generates");
    let unit = rule(&files["app/BUILD.bazel"], "unit_test").expect("the unit test");
    assert!(unit.contains("size = \"large\""), "{unit}");
    assert!(unit.contains("timeout = \"long\""), "{unit}");
}

#[test]
fn the_lib_table_tags_merge_into_the_unit_tests_tags_and_an_owned_tag_is_refused() {
    let files = app_build(r#"{"lib":{"tags":["manual","a"]}}"#).expect("generates");
    let unit = rule(&files["app/BUILD.bazel"], "unit_test").expect("the unit test");
    assert!(unit.contains("\"manual\""), "{unit}");
    assert!(unit.contains("\"a\""), "{unit}");
    let error = app_build(r#"{"lib":{"tags":["gpu"]}}"#).expect_err("gpu is the generator's");
    assert!(
        error.contains("app's [package.metadata.bazel].lib.tags"),
        "{error}"
    );
    assert!(error.contains("`gpu`"), "{error}");
}

#[test]
fn the_lib_table_env_and_data_reach_the_unit_test() {
    let files = app_build(
        r#"{"lib":{"data":["//:scripts/x.py"],"env":{"SCRIPT":"$(rootpath //:scripts/x.py)"}}}"#,
    )
    .expect("generates");
    let unit = rule(&files["app/BUILD.bazel"], "unit_test").expect("the unit test");
    assert!(unit.contains("\"//:scripts/x.py\""), "{unit}");
    assert!(
        unit.contains("\"SCRIPT\": \"$(rootpath //:scripts/x.py)\""),
        "{unit}"
    );
    assert!(unit.contains("\"CARGO_MANIFEST_DIR\": \"app\""), "{unit}");
}

#[test]
fn the_lib_table_refuses_features_and_root_alias_naming_the_package_and_the_key() {
    for key in ["features", "root_alias"] {
        let value = if key == "features" {
            r#"["fast"]"#
        } else {
            r#""x""#
        };
        let error = app_build(&format!(r#"{{"lib":{{"{key}":{value}}}}}"#)).expect_err(key);
        assert!(
            error.contains("app's [package.metadata.bazel].lib"),
            "{error}"
        );
        assert!(error.contains(&format!("lib.{key}")), "{error}");
    }
}

#[test]
fn the_lib_table_refuses_an_unknown_key_naming_the_package_and_the_key() {
    let error = app_build(r#"{"lib":{"nope":1}}"#).expect_err("unknown");
    assert!(
        error.contains("app's [package.metadata.bazel].lib"),
        "{error}"
    );
    assert!(error.contains("`nope`"), "{error}");
}

#[test]
fn the_lib_table_is_refused_where_the_library_has_no_unit_test() {
    let metadata = metadata(&git_dependency_user(), "/w", "/").replacen(
        r#""kind":["lib"],"crate_types":["lib"],"src_path":"/w/app/src/lib.rs","edition":"2024","test":true"#,
        r#""kind":["lib"],"crate_types":["lib"],"src_path":"/w/app/src/lib.rs","edition":"2024","test":false"#,
        1,
    );
    let metadata = metadata.replacen(
        "\"metadata\":null",
        r#""metadata":{"bazel":{"lib":{"size":"large"}}}"#,
        1,
    );
    let config = Config::parse(GIT_DEPENDENCY_CONFIG).expect("the configuration parses");
    let error = load(
        &json::parse(&metadata).expect("json"),
        &|_| Ok("[package]\n".to_owned()),
        config,
    )
    .expect_err("the library has no unit test");
    assert!(
        error.contains("app's [package.metadata.bazel].lib"),
        "{error}"
    );
    assert!(error.contains("app has no library unit test"), "{error}");
}

#[test]
fn the_lib_table_stays_off_the_doc_test() {
    let files = app_build(r#"{"lib":{"size":"large","tags":["manual"]}}"#).expect("generates");
    let doc = rule(&files["app/BUILD.bazel"], "doc_test").expect("the doc test");
    assert!(!doc.contains("size ="), "{doc}");
    assert!(!doc.contains("\"manual\""), "{doc}");
}

#[test]
fn the_lib_table_cpus_tags_the_unit_test() {
    let files = app_build(r#"{"lib":{"cpus":4}}"#).expect("generates");
    let unit = rule(&files["app/BUILD.bazel"], "unit_test").expect("the unit test");
    assert!(unit.contains("\"cpu:4\""), "{unit}");
}

#[test]
fn the_lib_table_is_refused_where_the_package_has_no_library() {
    let metadata = metadata(&git_dependency_user(), "/w", "/")
        .replacen(
            r#"{"name":"app","kind":["lib"],"crate_types":["lib"],"src_path":"/w/app/src/lib.rs","edition":"2024","test":true,"doctest":true},"#,
            "",
            1,
        )
        .replacen(
            "\"metadata\":null",
            r#""metadata":{"bazel":{"lib":{"size":"large"}}}"#,
            1,
        );
    let config = Config::parse(GIT_DEPENDENCY_CONFIG).expect("the configuration parses");
    let error = load(
        &json::parse(&metadata).expect("json"),
        &|_| Ok("[package]\n".to_owned()),
        config,
    )
    .expect_err("the package has no library");
    assert!(
        error.contains("app's [package.metadata.bazel].lib"),
        "{error}"
    );
    assert!(error.contains("app has no library unit test"), "{error}");
}

/// Generates `members` under `config`, with each `(member, text)` of `roots` as that member's crate root and every
/// other file read as an empty manifest, the lock as an empty crate lock and `MODULE.bazel` with the crate hub.
fn generate_with_roots(
    members: &[Fixture],
    config: &str,
    roots: &[(&str, &str)],
) -> Result<BTreeMap<String, String>, String> {
    let metadata = json::parse(&metadata(members, "/w", "/")).expect("json");
    let config = Config::parse(config).expect("the configuration parses");
    let read = |path: &str| {
        let root = roots
            .iter()
            .find(|(member, _)| path == format!("{member}/src/lib.rs"));
        Ok(if path == "l.json" {
            "{\"crates\":{}}"
        } else if path == "MODULE.bazel" {
            MODULE
        } else {
            root.map_or("[package]\n", |(_, text)| *text)
        }
        .to_owned())
    };
    generate(&load(&metadata, &read, config)?)
}

/// Whether the rule `target` of `package`'s BUILD file is tagged `manual`.
fn manual(files: &BTreeMap<String, String>, package: &str, target: &str) -> bool {
    let text = &files[&format!("{package}/BUILD.bazel")];
    rule(text, target)
        .unwrap_or_else(|| panic!("{package} has no {target}"))
        .contains("\"manual\"")
}

/// A member that has no tests and depends on the third-party crate `gpu`, as the crate hub's member does.
fn hub_member<'a>(name: &'a str) -> Fixture<'a> {
    Fixture {
        name,
        features: &[],
        deps: vec![("gpu", false, None, &[])],
        tests: &[],
    }
}

#[test]
fn a_member_with_no_code_and_dependencies_is_manual_on_its_library_and_its_tests() {
    let root = "//! The crate hub's dependencies.\n#![no_std]\n";
    let files = generate_with_roots(&[hub_member("hub")], "", &[("hub", root)]).expect("generates");
    for target in ["hub", "unit_test", "doc_test"] {
        assert!(manual(&files, "hub", target), "hub/{target} is not manual");
    }
}

#[test]
fn a_member_with_no_code_is_manual_on_each_worlds_copy() {
    let roots = [
        ("hub", "//! The crate hub's dependencies.\n"),
        ("app", "pub fn app() {}\n"),
    ];
    let mut app = hub_member("app");
    app.deps = vec![("hub", false, Some("hub"), &[])];
    app.tests = &["a"];
    let members = [
        Fixture {
            name: "hub",
            features: &[],
            deps: vec![("gpu", false, None, &["cuda"])],
            tests: &[],
        },
        app,
    ];
    let files = generate_with_roots(&members, DEVICE_ONLY, &roots).expect("generates");
    let text = &files["hub/BUILD.bazel"];
    // Every rule that names a dependency, a crate or an alias target: the libraries, the tests and the world aliases.
    // The lints table and the load lines name none of them.
    let reaches = |block: &&str| {
        block.lines().any(|l| {
            l.starts_with("    deps = ")
                || l.starts_with("    crate = ")
                || l.starts_with("    actual = ")
        })
    };
    let mut rules = 0;
    for block in text.split("\n)\n").filter(reaches) {
        rules += 1;
        assert!(
            block.contains("\"manual\""),
            "a hub rule that reaches the hub crates is not manual:\n{block}"
        );
    }
    assert!(
        text.contains("name = \"hub_testing\""),
        "the hub's world alias is missing:\n{text}"
    );
    assert!(rules > 3, "the hub's worlds gave {rules} rules:\n{text}");
}

#[test]
fn a_member_whose_root_holds_an_item_or_a_module_is_not_manual() {
    let members = [
        Fixture {
            name: "item",
            features: &[],
            deps: vec![],
            tests: &[],
        },
        Fixture {
            name: "module",
            features: &[],
            deps: vec![],
            tests: &[],
        },
    ];
    let files = generate_with_roots(
        &members,
        "",
        &[
            ("item", "fn one() {}\n"),
            ("module", "//! Docs.\nmod inner;\n"),
        ],
    )
    .expect("generates");
    for package in ["item", "module"] {
        for target in [package, "unit_test", "doc_test"] {
            assert!(
                !manual(&files, package, target),
                "{package}/{target} is manual"
            );
        }
    }
}

#[test]
fn a_member_with_no_code_that_has_a_build_script_or_an_integration_test_is_not_manual() {
    let root = "//! Docs.\n";
    let with_test = Fixture {
        name: "tested",
        features: &[],
        deps: vec![("gpu", false, None, &[])],
        tests: &["t"],
    };
    let files = generate_with_roots(&[with_test], "", &[("tested", root)]).expect("generates");
    for target in ["tested", "unit_test"] {
        assert!(
            !manual(&files, "tested", target),
            "tested/{target} is manual"
        );
    }
    // A build script is a `custom-build` target in the metadata, which the fixture's metadata does not write.
    let text = metadata(&[hub_member("scripted")], "/w", "/").replace(
        "\"targets\":[{\"name\":\"scripted\",",
        "\"targets\":[{\"name\":\"build-script-build\",\"kind\":[\"custom-build\"],\"crate_types\":[\"bin\"],\"src_path\":\"/w/scripted/build.rs\",\"edition\":\"2024\",\"test\":false,\"doctest\":false},{\"name\":\"scripted\",",
    );
    assert!(
        text.contains("custom-build"),
        "the build script target was not inserted"
    );
    let metadata = json::parse(&text).expect("json");
    let read = |path: &str| {
        Ok(if path == "scripted/src/lib.rs" {
            root
        } else {
            "[package]\n"
        }
        .to_owned())
    };
    let files =
        generate(&load(&metadata, &read, Config::default()).expect("loads")).expect("generates");
    for target in ["scripted", "unit_test"] {
        assert!(
            !manual(&files, "scripted", target),
            "scripted/{target} is manual"
        );
    }
}

#[test]
fn a_member_whose_root_holds_a_doc_test_or_a_doc_attribute_is_not_manual() {
    let members = [
        hub_member("doctested"),
        Fixture {
            name: "readme",
            features: &[],
            deps: vec![],
            tests: &[],
        },
    ];
    let files = generate_with_roots(
        &members,
        "",
        &[
            ("doctested", "//! ```\n//! assert_eq!(1, 2);\n//! ```\n"),
            ("readme", "#![doc = include_str!(\"../README.md\")]\n"),
        ],
    )
    .expect("generates");
    for package in ["doctested", "readme"] {
        for target in [package, "unit_test", "doc_test"] {
            assert!(
                !manual(&files, package, target),
                "{package}/{target} is manual"
            );
        }
    }
}
