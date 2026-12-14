//! Renamed dependencies and build scripts, on workspaces written as `cargo metadata` JSON.

use std::collections::BTreeMap;

use crate::config::Config;
use crate::emit::generate;
use crate::json;
use crate::model::load;

/// One dependency as `cargo metadata` prints it. `kind` is `null`, `"dev"` or `"build"`.
fn dep(name: &str, rename: Option<&str>, kind: &str, path: Option<&str>, optional: bool) -> String {
    let rename = rename.map_or("null".to_owned(), |r| format!("\"{r}\""));
    let kind = if kind == "null" {
        kind.to_owned()
    } else {
        format!("\"{kind}\"")
    };
    let path = path
        .map(|p| format!(",\"path\":\"/w/{p}\""))
        .unwrap_or_default();
    format!(
        r#"{{"name":"{name}","rename":{rename},"kind":{kind},"target":null,"optional":{optional},"uses_default_features":true,"features":[]{path}}}"#
    )
}

/// One member in `dir` (its name), with a library and a test `t`, and a build script when `build`.
fn package(
    name: &str,
    features: &str,
    deps: &[String],
    build: bool,
    links: Option<&str>,
) -> String {
    let target = |kind: &str, tname: &str, src: &str| {
        let crate_type = if kind == "lib" { "lib" } else { "bin" };
        format!(
            r#"{{"name":"{tname}","kind":["{kind}"],"crate_types":["{crate_type}"],"src_path":"/w/{name}/{src}","edition":"2024","test":true,"doctest":{}}}"#,
            kind == "lib"
        )
    };
    let mut targets = vec![
        target("lib", &name.replace('-', "_"), "src/lib.rs"),
        target("test", "t", "tests/t.rs"),
    ];
    if build {
        targets.push(target("custom-build", "build-script-build", "build.rs"));
    }
    let links = links
        .map(|l| format!(",\"links\":\"{l}\""))
        .unwrap_or_default();
    format!(
        r#"{{"name":"{name}","version":"0.1.0","manifest_path":"/w/{name}/Cargo.toml","features":{{{features}}},"dependencies":[{}],"targets":[{}],"metadata":null{links}}}"#,
        deps.join(","),
        targets.join(",")
    )
}

fn dep_named(name: &str) -> String {
    dep(name, None, "null", None, false)
}

fn generated(packages: &[String], config: &str) -> Result<BTreeMap<String, String>, String> {
    let metadata = json::parse(&format!(
        r#"{{"workspace_root":"/w","packages":[{}]}}"#,
        packages.join(",")
    ))?;
    let config = Config::parse(config)?;
    generate(&load(&metadata, &|_| Ok("[package]\n".to_owned()), config)?)
}

fn rule<'a>(file: &'a str, name: &str) -> &'a str {
    let at = file
        .find(&format!("    name = \"{name}\",\n"))
        .unwrap_or_else(|| panic!("no rule {name} in\n{file}"));
    let start = file[..at - 1].rfind('\n').map_or(0, |i| i + 1);
    &file[start..at + file[at..].find("\n)\n").expect("a rule ends") + 3]
}

#[test]
fn a_renamed_member_dependency_is_aliased_in_the_library_and_the_tests() {
    let packages = [
        package("base", "", &[], false, None),
        package(
            "user",
            "",
            &[
                dep("base", Some("other-base"), "null", Some("base"), false),
                dep("base", Some("dev-base"), "dev", Some("base"), false),
            ],
            false,
            None,
        ),
    ];
    let error = generated(&packages, "").expect_err("two keys of one label");
    assert!(
        error.contains("`dev-base`") && error.contains("`other-base`"),
        "{error}"
    );

    let packages = [
        package("base", "", &[], false, None),
        package(
            "user",
            "",
            &[dep("base", Some("other-base"), "null", Some("base"), false)],
            false,
            None,
        ),
    ];
    let files = generated(&packages, "").expect("generates");
    let user = &files["user/BUILD.bazel"];
    let lib = rule(user, "user");
    assert!(lib.contains("deps = [\"//base:base\"]"), "{lib}");
    assert!(
        lib.contains("aliases = {\n        \"//base:base\": \"other_base\",\n    }"),
        "{lib}"
    );
    let test = rule(user, "t_test");
    assert!(test.contains("\"//base:base\": \"other_base\""), "{test}");
}

#[test]
fn a_renamed_crates_universe_dependency_is_aliased() {
    let packages = [package(
        "user",
        "",
        &[dep("serde", Some("ser"), "null", None, false)],
        false,
        None,
    )];
    let files = generated(&packages, "").expect("generates");
    let lib = rule(&files["user/BUILD.bazel"], "user");
    assert!(lib.contains("deps = [\"@crates//:serde\"]"), "{lib}");
    assert!(lib.contains("\"@crates//:serde\": \"ser\""), "{lib}");
    // The key's own spelling, `-` as `_`, is the name; a key equal to the package's crate name needs none.
    let packages = [package(
        "user",
        "",
        &[dep("serde-json", Some("serde_json"), "null", None, false)],
        false,
        None,
    )];
    let files = generated(&packages, "").expect("generates");
    assert!(!rule(&files["user/BUILD.bazel"], "user").contains("aliases"));
}

#[test]
fn a_renamed_optional_dependency_is_turned_on_by_its_key() {
    let packages = [package(
        "user",
        r#""default":["fast"],"fast":["dep:ser"]"#,
        &[dep("serde", Some("ser"), "null", None, true)],
        false,
        None,
    )];
    let files = generated(&packages, "").expect("generates");
    let lib = rule(&files["user/BUILD.bazel"], "user");
    assert!(lib.contains("\"@crates//:serde\": \"ser\""), "{lib}");
    assert!(lib.contains("\"fast\""), "{lib}");
}

const GIT: &str = "[external.crates]\next = \"@m//ext\"\n";

#[test]
fn a_renamed_git_dependency_picks_its_world_by_its_key_and_two_keys_of_one_label_are_refused() {
    let both = [
        dep("ext", None, "null", None, false),
        dep("ext", Some("ext-api"), "null", None, false),
    ];
    let packages = [package("user", "", &both, false, None)];
    // One entry: both keys reach one label in every world.
    let error = generated(&packages, GIT).expect_err("one label, two names");
    assert!(
        error.contains("`ext`") && error.contains("`ext-api`"),
        "{error}"
    );
    assert!(error.contains("@m//ext:ext"), "{error}");

    // The renamed key has its own entry: `ext-api` links the testing world of the package in each of ours, and `ext` the
    // plain one in the testing world too.
    let config = "[external.crates]\next = \"@m//ext\"\n\
        ext-api = { package = \"@m//ext\", worlds = { production = \"_testing\", testing = \"\" } }\n";
    let files = generated(&packages, config).expect("each key has its own label");
    let user = &files["user/BUILD.bazel"];
    let lib = rule(user, "user");
    assert!(lib.contains("\"@m//ext:ext\""), "{lib}");
    assert!(
        lib.contains("\"@m//ext:ext_testing\": \"ext_api\""),
        "{lib}"
    );
    assert!(!lib.contains("\"@m//ext:ext\": \"ext_api\""), "{lib}");
    // A dependency with no features of its own links one target in every world: the testing world is the production one.
    assert!(rule(user, "user_testing").contains("actual = \":user\""));

    // A renamed key without its own entry shares the package's.
    let packages = [package(
        "user",
        "",
        &[dep("ext", Some("ext-api"), "null", None, false)],
        false,
        None,
    )];
    let files = generated(&packages, GIT).expect("generates");
    let lib = rule(&files["user/BUILD.bazel"], "user");
    assert!(lib.contains("\"@m//ext:ext\": \"ext_api\""), "{lib}");
}

const SCRIPT_CONFIG: &str = "[packages.gpu]\nbuild_script_env = { CUDA_HOME = \"/opt/cuda\" }\n\
    build_script_data = [\"kernels/**\"]\nbuild_script_tags = [\"external\", \"gpu\"]\n";

#[test]
fn a_package_with_a_build_script_gets_a_cargo_build_script_its_targets_depend_on() {
    let packages = [
        package("base", "", &[], false, None),
        package(
            "gpu",
            r#""cuda":[],"default":["cuda"]"#,
            &[
                dep("base", None, "null", Some("base"), false),
                dep("base", Some("build-base"), "build", Some("base"), false),
                dep("cc", None, "build", None, false),
            ],
            true,
            Some("cudart"),
        ),
    ];
    let files = generated(&packages, SCRIPT_CONFIG).expect("generates");
    let gpu = &files["gpu/BUILD.bazel"];
    assert!(
        gpu.contains("load(\"@rules_rust//cargo:defs.bzl\", \"cargo_build_script\")"),
        "{gpu}"
    );
    let script = rule(gpu, "build_script");
    assert!(script.starts_with("cargo_build_script("), "{script}");
    for want in [
        "srcs = [\"build.rs\"]",
        "crate_features = [\n        \"cuda\",\n        \"default\",\n    ]",
        "\"//base:base\",\n        \"@crates//:cc\"",
        "\"//base:base\": \"build_base\"",
        "build_script_env = {\n        \"CUDA_HOME\": \"/opt/cuda\",\n    }",
        "\"kernels/**\"",
        "\"external\",\n        \"gpu\",",
        "links = \"cudart\"",
    ] {
        assert!(script.contains(want), "{want} not in\n{script}");
    }
    // The build script has only the build-dependencies; the library only the normal ones and the script.
    let lib = rule(gpu, "gpu");
    assert!(lib.contains("\":build_script\""), "{lib}");
    assert!(
        !lib.contains("@crates//:cc") && !lib.contains("build_base"),
        "{lib}"
    );
    assert!(rule(gpu, "t_test").contains("\":build_script\""));
    // The testing world has the same features and dependencies: the library and the script alias the first.
    assert!(rule(gpu, "build_script_testing").starts_with("alias("));
    assert!(rule(gpu, "gpu_testing").starts_with("alias("));
    // The root package has no build script load.
    assert!(!files["base/BUILD.bazel"].contains("cargo_build_script"));
}

#[test]
fn a_build_script_label_input_reaches_data_and_env() {
    let packages = [package("gpu", "", &[], true, None)];
    let config = "[packages.gpu]\nbuild_script_env = { LIB_PATH = \"$(execpath @tool//:file)\" }\n\
        build_script_data = [\"@tool//:file\", \"kernels/**\"]\n";
    let files = generated(&packages, config).expect("generates");
    let script = rule(&files["gpu/BUILD.bazel"], "build_script");
    assert!(
        script.contains("\"LIB_PATH\": \"$(execpath @tool//:file)\""),
        "{script}"
    );
    assert!(
        script.contains("data = [\"@tool//:file\"] + glob("),
        "{script}"
    );
    let labels_only = "[packages.gpu]\nbuild_script_data = [\"@tool//:file\"]\n";
    let files = generated(&packages, labels_only).expect("generates");
    let script = rule(&files["gpu/BUILD.bazel"], "build_script");
    assert!(script.contains("data = [\"@tool//:file\"],"), "{script}");
    assert!(!script.contains("glob("), "{script}");
}

#[test]
fn a_build_script_with_only_globs_keeps_its_data_glob() {
    let packages = [package("gpu", "", &[], true, None)];
    let config = "[packages.gpu]\nbuild_script_data = [\"kernels/**\"]\n";
    let files = generated(&packages, config).expect("generates");
    let script = rule(&files["gpu/BUILD.bazel"], "build_script");
    assert!(script.contains("data = glob("), "{script}");
    assert!(!script.contains("] + glob("), "{script}");
}

#[test]
fn a_build_script_glob_that_starts_with_an_at_sign_stays_a_glob() {
    let packages = [package("gpu", "", &[], true, None)];
    let config = "[packages.gpu]\nbuild_script_data = [\"@generated/**\"]\n";
    let files = generated(&packages, config).expect("generates");
    let script = rule(&files["gpu/BUILD.bazel"], "build_script");
    assert!(script.contains("data = glob(\n"), "{script}");
    assert!(script.contains("[\"@generated/**\"],\n"), "{script}");
    assert!(!script.contains("+ glob("), "{script}");
}

#[test]
fn build_script_settings_of_a_package_without_one_are_refused() {
    let packages = [package("gpu", "", &[], false, None)];
    let error = generated(&packages, SCRIPT_CONFIG).expect_err("no build script");
    assert!(error.contains("gpu has no build script"), "{error}");
}

#[test]
fn a_build_script_that_is_not_build_rs_is_refused() {
    let metadata = r#"{"workspace_root":"/w","packages":[{"name":"p","version":"0.1.0","manifest_path":"/w/p/Cargo.toml","features":{},"dependencies":[],"targets":[{"name":"build-script-build","kind":["custom-build"],"crate_types":["bin"],"src_path":"/w/p/build/main.rs","edition":"2024"}],"metadata":null}]}"#;
    let error = load(
        &json::parse(metadata).expect("json"),
        &|_| Ok(String::new()),
        Config::default(),
    )
    .expect_err("another file");
    assert!(error.contains("build/main.rs"), "{error}");
}

/// Members `a` and `b` in a scratch workspace holding `files` (root-relative path, content).
fn path_workspace(
    tag: &str,
    files: &[(&str, &str)],
) -> Result<(BTreeMap<String, String>, std::path::PathBuf), String> {
    let packages = [
        package("a", "", &[], false, None),
        package("b", "", &[], false, None),
    ];
    scratch_workspace(tag, files, &packages, "")
}

/// `packages` in a scratch workspace holding `files`, read the way `load_workspace` reads them.
fn scratch_workspace(
    tag: &str,
    files: &[(&str, &str)],
    packages: &[String],
    config: &str,
) -> Result<(BTreeMap<String, String>, std::path::PathBuf), String> {
    let root = std::env::temp_dir().join(format!("bazel-gen-path-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for (path, content) in files {
        let at = root.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, content).unwrap();
    }
    let metadata = json::parse(&format!(
        r#"{{"workspace_root":"/w","packages":[{}]}}"#,
        packages.join(",")
    ))?;
    let mut ws = load(
        &metadata,
        &|_| Ok("[package]\n".to_owned()),
        Config::parse(config)?,
    )?;
    let found = crate::find_path_modules(&mut ws, &root);
    let _ = std::fs::remove_dir_all(&root);
    found?;
    Ok((generate(&ws)?, root))
}

#[test]
fn a_path_into_another_member_is_exported_and_listed_in_srcs() {
    let (files, _) = path_workspace(
        "member",
        &[
            (
                "a/src/lib.rs",
                "#[path = \"../../b/src/shared.rs\"]\nmod shared;\n",
            ),
            (
                "a/tests/t.rs",
                "#[path = \"../../b/src/shared.rs\"]\nmod shared;\n",
            ),
            ("b/src/lib.rs", ""),
            ("b/src/shared.rs", ""),
        ],
    )
    .expect("generates");
    let a = &files["a/BUILD.bazel"];
    assert!(rule(a, "a").contains("\"//b:src/shared.rs\""), "{a}");
    assert!(rule(a, "t_test").contains("\"//b:src/shared.rs\""), "{a}");
    let b = &files["b/BUILD.bazel"];
    assert!(
        b.contains("exports_files([\"src/shared.rs\"], visibility = [")
            && b.contains("\"//a:__pkg__\""),
        "{b}"
    );
    assert!(!files["BUILD.bazel"].contains("shared.rs"));
}

#[test]
fn a_path_into_a_non_member_directory_belongs_to_the_root_package() {
    let (files, _) = path_workspace(
        "root",
        &[
            ("a/src/lib.rs", "#[path = \"../../extra/x.rs\"]\nmod x;\n"),
            ("b/src/lib.rs", ""),
            ("extra/x.rs", ""),
        ],
    )
    .expect("generates");
    assert!(rule(&files["a/BUILD.bazel"], "a").contains("\"//:extra/x.rs\""));
    assert!(
        files["BUILD.bazel"]
            .contains("exports_files([\"extra/x.rs\"], visibility = [\"//a:__pkg__\"])"),
        "{}",
        files["BUILD.bazel"]
    );
    assert!(!files.contains_key("extra/BUILD.bazel"));
    // The stale test reads the file too.
    assert!(rule(&files["BUILD.bazel"], "workspace_sources").contains("\"extra/x.rs\""));
}

#[test]
fn a_path_that_bazel_cannot_see_is_refused_naming_the_file() {
    let source = ("a/src/lib.rs", "#[path = \"../../extra/x.rs\"]\nmod x;\n");
    let error = path_workspace(
        "ignored",
        &[source, ("extra/x.rs", ""), (".bazelignore", "extra\n")],
    )
    .expect_err("ignored");
    assert!(
        error.contains("extra/x.rs") && error.contains("`extra`") && error.contains("narrow"),
        "{error}"
    );
    let error = path_workspace(
        "outside",
        &[("a/src/lib.rs", "#[path = \"../../../x.rs\"]\nmod x;\n")],
    )
    .expect_err("outside");
    assert!(
        error.contains("a/src/lib.rs") && error.contains("leaves the workspace"),
        "{error}"
    );
    let error = path_workspace(
        "other-package",
        &[source, ("extra/x.rs", ""), ("extra/BUILD.bazel", "")],
    )
    .expect_err("a package the generator does not write");
    assert!(
        error.contains("extra/x.rs") && error.contains("not a workspace member"),
        "{error}"
    );
}

#[test]
fn what_a_foreign_file_includes_and_what_tests_name_in_src_is_carried_along() {
    let (files, _) = path_workspace(
        "include",
        &[
            (
                "a/src/lib.rs",
                "#[path = \"../../b/src/shared.rs\"]\nmod shared;\n",
            ),
            ("a/src/helper.rs", ""),
            (
                "a/tests/t.rs",
                "#[path = \"../src/helper.rs\"]\nmod helper;\nfn main() {}\n",
            ),
            ("b/src/lib.rs", ""),
            (
                "b/src/shared.rs",
                "const D: &[u8] = include_bytes!(\"../data/d.bin\");\n",
            ),
            ("b/data/d.bin", ""),
        ],
    )
    .expect("generates");
    let a = &files["a/BUILD.bazel"];
    assert!(rule(a, "a").contains("\"//b:data/d.bin\""), "{a}");
    assert!(rule(a, "t_test").contains("\"//a:src/helper.rs\""), "{a}");
    assert!(!rule(a, "a").contains("//a:src/helper.rs"), "{a}");
    assert!(files["b/BUILD.bazel"].contains("\"data/d.bin\""));
}

#[test]
fn literal_includes_of_every_source_file_become_compile_data() {
    let (files, _) = path_workspace(
        "includes",
        &[
            (
                "a/src/lib.rs",
                "const D: &[u8] = include_bytes!(\"../data/d.bin\");\nconst J: &str = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/data/j.json\"));\nconst F: &str = include_str!(\"../../b/fixtures/f.json\");\nconst R: &str = include_str!(\"../../extra/r.txt\");\nconst V: &str = include_str!(concat!(env!(\"OUT_DIR\"), \"/v\"));\n",
            ),
            ("a/tests/t.rs", "const T: &str = include_str!(\"../data/j.json\");\nconst U: &str = include_str!(\"fixtures/t.txt\");\n"),
            ("a/data/d.bin", ""),
            ("a/data/j.json", ""),
            ("a/tests/fixtures/t.txt", ""),
            ("b/src/lib.rs", ""),
            ("b/fixtures/f.json", ""),
            ("extra/r.txt", ""),
        ],
    )
    .expect("generates");
    let a = rule(&files["a/BUILD.bazel"], "a");
    for want in [
        "data/d.bin",
        "data/j.json",
        "//b:fixtures/f.json",
        "//:extra/r.txt",
    ] {
        assert!(a.contains(&format!("\"{want}\"")), "{want} in\n{a}");
    }
    assert!(!a.contains("OUT_DIR") && !a.contains("/v\""), "{a}");
    let t = rule(&files["a/BUILD.bazel"], "t_test");
    assert!(
        t.contains("\"//b:fixtures/f.json\"")
            && t.contains("\"data/j.json\"")
            && !t.contains("t.txt"),
        "{t}"
    );
    assert!(
        files["b/BUILD.bazel"].contains("exports_files([\"fixtures/f.json\"]"),
        "{}",
        files["b/BUILD.bazel"]
    );
    assert!(files["BUILD.bazel"].contains("exports_files([\"extra/r.txt\"]"));
}

#[test]
fn a_file_a_unit_test_loads_by_path_brings_what_it_names_to_the_unit_test() {
    let (files, _) = path_workspace(
        "unit-chain",
        &[
            (
                "a/src/lib.rs",
                "#[cfg(test)]\n#[path = \"../tests/unit/lib.rs\"]\nmod tests;\n",
            ),
            (
                "a/tests/unit/lib.rs",
                "#[path = \"stage.rs\"]\nmod stage;\n",
            ),
            ("a/tests/unit/stage.rs", ""),
            ("b/src/lib.rs", ""),
        ],
    )
    .expect("generates");
    let a = &files["a/BUILD.bazel"];
    assert!(rule(a, "a").contains("\"tests/unit/stage.rs\""), "{a}");
}

#[test]
fn a_file_loaded_through_two_levels_of_path_attributes_is_followed_too() {
    let (files, _) = path_workspace(
        "unit-deep",
        &[
            (
                "a/src/lib.rs",
                "#[cfg(test)]\n#[path = \"../tests/unit/lib.rs\"]\nmod tests;\n",
            ),
            (
                "a/tests/unit/lib.rs",
                "#[path = \"stage.rs\"]\nmod stage;\n",
            ),
            (
                "a/tests/unit/stage.rs",
                "#[path = \"deeper.rs\"]\nmod deeper;\n",
            ),
            ("a/tests/unit/deeper.rs", ""),
            ("b/src/lib.rs", ""),
        ],
    )
    .expect("generates");
    let a = &files["a/BUILD.bazel"];
    assert!(rule(a, "a").contains("\"tests/unit/deeper.rs\""), "{a}");
}

#[test]
fn a_data_file_a_unit_test_file_loads_reaches_the_unit_test_as_from_src() {
    let (files, _) = path_workspace(
        "unit-data",
        &[
            (
                "a/src/lib.rs",
                "#[cfg(test)]\n#[path = \"../tests/unit/lib.rs\"]\nmod tests;\n",
            ),
            (
                "a/tests/unit/lib.rs",
                "#[path = \"stage.rs\"]\nmod stage;\n",
            ),
            (
                "a/tests/unit/stage.rs",
                "const D: &str = include_str!(\"../../data/d.txt\");\n",
            ),
            ("a/data/d.txt", ""),
            ("b/src/lib.rs", ""),
        ],
    )
    .expect("generates");
    let a = &files["a/BUILD.bazel"];
    assert!(rule(a, "a").contains("\"data/d.txt\""), "{a}");
}

#[test]
fn a_path_attribute_cfgd_out_to_a_missing_file_still_generates() {
    let (files, _) = path_workspace(
        "cfg-missing",
        &[
            (
                "a/src/lib.rs",
                "#[cfg(any())]\n#[path = \"gen.rs\"]\nmod gen;\n#[cfg(test)]\n#[path = \"../tests/unit/lib.rs\"]\nmod tests;\n",
            ),
            (
                "a/tests/unit/lib.rs",
                "#[cfg(any())]\n#[path = \"missing.rs\"]\nmod missing;\n",
            ),
            ("b/src/lib.rs", ""),
        ],
    )
    .expect("generates");
    assert!(files.contains_key("a/BUILD.bazel"));
}

#[test]
fn an_include_that_cannot_be_resolved_is_refused_naming_the_file() {
    let lib = |target: &'static str| -> Vec<(&'static str, String)> {
        vec![
            (
                "a/src/lib.rs",
                format!("const X: &str = include_str!(\"{target}\");\n"),
            ),
            ("extra/r.txt", String::new()),
        ]
    };
    let run = |tag: &str, target: &'static str, ignore: Option<&'static str>| {
        let mut files = lib(target);
        if let Some(entry) = ignore {
            files.push((".bazelignore", entry.to_owned()));
        }
        let files: Vec<(&str, &str)> = files.iter().map(|(p, c)| (*p, c.as_str())).collect();
        path_workspace(tag, &files).expect_err("refused")
    };
    let error = run("inc-missing", "missing.txt", None);
    assert!(
        error.contains("a/src/missing.txt") && error.contains("does not exist"),
        "{error}"
    );
    let error = run("inc-outside", "../../../x.txt", None);
    assert!(
        error.contains("a/src/lib.rs") && error.contains("leaves the workspace"),
        "{error}"
    );
    let error = run("inc-ignored", "../../extra/r.txt", Some("extra\n"));
    assert!(
        error.contains("extra/r.txt") && error.contains("`extra`"),
        "{error}"
    );
}

/// `a` with the binaries `tool` and `other` and the tests `t` and `u`, features `features`.
fn two_binary_package(features: &str) -> String {
    let target = |kind: &str, name: &str, src: &str| {
        format!(
            r#"{{"name":"{name}","kind":["{kind}"],"crate_types":["bin"],"src_path":"/w/a/{src}","edition":"2024","test":true,"doctest":false}}"#
        )
    };
    let extra = [
        target("bin", "tool", "src/main.rs"),
        target("bin", "other", "src/bin/other.rs"),
        target("test", "u", "tests/u.rs"),
    ]
    .join(",");
    package("a", features, &[], false, None).replacen(
        "\"targets\":[",
        &format!("\"targets\":[{extra},"),
        1,
    )
}

const TEST_SOURCES: [(&str, &str); 4] = [
    ("a/src/lib.rs", ""),
    (
        "a/tests/t.rs",
        "const TOOL: &str = env!(\"CARGO_BIN_EXE_tool\");\n",
    ),
    (
        "a/tests/u.rs",
        "// names no binary: CARGO_BIN_EXE_tools is another name\n",
    ),
    ("a/src/main.rs", ""),
];

#[test]
fn an_integration_test_gets_the_path_of_only_the_binaries_it_names() {
    let (files, _) =
        scratch_workspace("bins", &TEST_SOURCES, &[two_binary_package("")], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    let test = rule(build, "t_test");
    assert!(
        test.contains("\"CARGO_BIN_EXE_tool\": \"$(rootpath :tool)\"")
            && test.contains("data = [\":tool\"]")
            && !test.contains("other"),
        "{test}"
    );
    let unnamed = rule(build, "u_test");
    assert!(
        !unnamed.contains("CARGO_BIN_EXE_") && !unnamed.contains("data = [\":"),
        "{unnamed}"
    );
    // Only integration tests: the unit tests and the binary itself do not get it.
    assert!(!rule(build, "tool").contains("CARGO_BIN_EXE"), "{build}");
    assert!(
        !rule(build, "unit_test").contains("CARGO_BIN_EXE"),
        "{build}"
    );
}

#[test]
fn a_binary_named_in_a_module_a_test_pulls_in_reaches_that_test() {
    let (files, _) = scratch_workspace(
        "bins-module",
        &[
            ("a/src/lib.rs", ""),
            ("a/src/main.rs", ""),
            ("a/tests/t.rs", "mod common;\n"),
            ("a/tests/u.rs", ""),
            (
                "a/tests/common/mod.rs",
                "pub const P: &str = env!(\"CARGO_BIN_EXE_other\");\n",
            ),
        ],
        &[two_binary_package("")],
        "",
    )
    .expect("generates");
    let build = &files["a/BUILD.bazel"];
    // `tests/*/**/*.rs` is in every integration test's srcs, so each one names the module's binary.
    assert!(
        rule(build, "t_test").contains("CARGO_BIN_EXE_other"),
        "{build}"
    );
    assert!(
        !rule(build, "t_test").contains("CARGO_BIN_EXE_tool"),
        "{build}"
    );
}

#[test]
fn an_integration_test_runs_the_binary_built_in_its_own_world() {
    let config = "[device]\nmember = \"a\"\nfeature = \"cuda\"\n";
    let (files, _) = scratch_workspace(
        "bins-world",
        &TEST_SOURCES,
        &[two_binary_package(r#""cuda":[]"#)],
        config,
    )
    .expect("generates");
    let build = &files["a/BUILD.bazel"];
    let plain = rule(build, "t_test");
    assert!(
        plain.contains("data = [\":tool\"]") && !plain.contains("gpu"),
        "{plain}"
    );
    let cuda = rule(build, "t_cuda_test");
    assert!(
        cuda.contains("data = [\":tool_cuda_testing\"]")
            && cuda.contains("\"CARGO_BIN_EXE_tool\": \"$(rootpath :tool_cuda_testing)\"")
            && cuda.contains("\"gpu\""),
        "{cuda}"
    );
    let bin = rule(build, "tool_cuda_testing");
    assert!(bin.contains("crate_features = [\"cuda\"]"), "{bin}");
}

#[test]
fn a_binary_copy_of_a_world_carries_the_binarys_run_extras() {
    let config = "[device]\nmember = \"a\"\nfeature = \"cuda\"\n";
    let extras = r#""metadata":{"bazel":{"bin":{"tool":{"data":["//:fixtures"]}}}}"#;
    let package = two_binary_package(r#""cuda":[]"#).replacen("\"metadata\":null", extras, 1);
    let (files, _) =
        scratch_workspace("bins-extras", &TEST_SOURCES, &[package], config).expect("generates");
    let build = &files["a/BUILD.bazel"];
    for name in ["tool", "tool_cuda_testing"] {
        let bin = rule(build, name);
        assert!(bin.contains("\"//:fixtures\""), "{name}: {bin}");
    }
}

#[test]
fn a_crate_from_a_git_repository_a_mapped_crate_comes_from_must_be_mapped_too() {
    let git = |name: &str, source: &str| {
        format!("[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\nsource = \"{source}\"\n\n")
    };
    let lock = [
        git(
            "prodlib-core",
            "git+https://example.test/acme/prodlib.git?rev=abc#1111",
        ),
        git("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
        git(
            "other",
            "git+ssh://git@example.test/acme/unrelated.git#2222",
        ),
    ]
    .concat();
    let build = |dep: &str, config: &str| {
        let packages = [package("user", "", &[dep_named(dep)], false, None)];
        let metadata = json::parse(&format!(
            r#"{{"workspace_root":"/w","packages":[{}]}}"#,
            packages.join(",")
        ))
        .expect("json");
        let read = |path: &str| {
            Ok(if path == "Cargo.lock" {
                lock.clone()
            } else {
                "[package]\n".to_owned()
            })
        };
        generate(&load(
            &metadata,
            &read,
            Config::parse(config).expect("config"),
        )?)
    };
    let mapped = "[external.crates]\nprodlib-core = \"@prodlib//prodlib-core\"\n";
    let error = build("prodlib-foo", mapped).expect_err("a second copy of the module");
    assert!(
        error.contains("prodlib-foo")
            && error.contains("prodlib-core")
            && error.contains("Map prodlib-foo in [external.crates]"),
        "{error}"
    );
    let files = build("other", mapped).expect("another repository goes to the hub");
    assert!(files["user/BUILD.bazel"].contains("@crates//:other"));
    let both = format!("{mapped}prodlib-foo = \"@prodlib//prodlib-foo\"\n");
    let files = build("prodlib-foo", &both).expect("mapped");
    assert!(files["user/BUILD.bazel"].contains("@prodlib//prodlib-foo:prodlib_foo"));
}

/// A `user` member depending on `hub` (`hub_dep` is its manifest entry), with `lock` as its `Cargo.lock`, built under
/// `[external.crates]`.
fn transitive_build(hub_dep: &str, lock: &str) -> Result<BTreeMap<String, String>, String> {
    let packages = [package("user", "", &[hub_dep.to_owned()], false, None)];
    let metadata = json::parse(&format!(
        r#"{{"workspace_root":"/w","packages":[{}]}}"#,
        packages.join(",")
    ))
    .expect("json");
    let read = |path: &str| {
        Ok(if path == "Cargo.lock" {
            lock.to_owned()
        } else {
            "[package]\n".to_owned()
        })
    };
    let config = "[external.crates]\nprodlib-core = \"@prodlib//prodlib-core\"\n";
    generate(&load(
        &metadata,
        &read,
        Config::parse(config).expect("config"),
    )?)
}

/// A `Cargo.lock` entry; `deps` are written as the lock writes them (`name`, or `name version`).
fn lock_package(name: &str, version: &str, source: Option<&str>, deps: &[&str]) -> String {
    let source = source.map_or(String::new(), |s| format!("source = \"{s}\"\n"));
    let deps = deps
        .iter()
        .map(|d| format!(" \"{d}\",\n"))
        .collect::<String>();
    format!(
        "[[package]]\nname = \"{name}\"\nversion = \"{version}\"\n{source}dependencies = [\n{deps}]\n\n"
    )
}

const PRODLIB: &str = "git+https://example.test/acme/prodlib.git#1111";

#[test]
fn a_hub_crate_that_reaches_a_crate_of_a_mapped_crates_repository_through_the_lock_is_refused() {
    let lock = [
        lock_package("user", "0.1.0", None, &["hub"]),
        lock_package("hub", "0.1.0", None, &["mid"]),
        lock_package("mid", "0.1.0", None, &["prodlib-foo"]),
        lock_package("prodlib-foo", "0.1.0", Some(PRODLIB), &[]),
        lock_package("prodlib-core", "0.1.0", Some(PRODLIB), &[]),
    ]
    .concat();
    let error =
        transitive_build(&dep_named("hub"), &lock).expect_err("a second copy of the module");
    assert!(
        error.contains("hub -> mid -> prodlib-foo")
            && error.contains("example.test/acme/prodlib")
            && error.contains("`prodlib-core`")
            && error.contains("Drop `hub`"),
        "{error}"
    );
}

#[test]
fn a_hub_crate_that_reaches_the_mapped_crate_itself_is_refused() {
    // Nothing links a hub crate's dependency to the mapped label: the hub would build its own prodlib-core.
    let lock = [
        lock_package("user", "0.1.0", None, &["hub"]),
        lock_package("hub", "0.1.0", None, &["prodlib-core"]),
        lock_package("prodlib-core", "0.1.0", Some(PRODLIB), &[]),
    ]
    .concat();
    let error = transitive_build(&dep_named("hub"), &lock).expect_err("a second copy");
    assert!(
        error.contains("hub -> prodlib-core") && error.contains("Drop `hub`"),
        "{error}"
    );
}

#[test]
fn a_hub_crate_that_reaches_only_an_unrelated_repository_goes_to_the_hub() {
    let unrelated = "git+https://example.test/acme/unrelated.git#2222";
    let lock = [
        lock_package("user", "0.1.0", None, &["hub"]),
        lock_package("hub", "0.1.0", None, &["other"]),
        lock_package("other", "0.1.0", Some(unrelated), &[]),
        lock_package("prodlib-core", "0.1.0", Some(PRODLIB), &[]),
    ]
    .concat();
    let files = transitive_build(&dep_named("hub"), &lock).expect("another repository");
    assert!(files["user/BUILD.bazel"].contains("@crates//:hub"));
}

#[test]
fn a_patched_hub_crate_is_walked_from_what_the_lock_resolved_it_to() {
    // The manifest names one repository; a [patch] made the lock resolve `hub` to another, which reaches the module.
    let manifest = dep_named("hub").replace(
        "\"optional\"",
        "\"source\":\"git+https://example.test/acme/original.git\",\"optional\"",
    );
    let patched = "git+https://example.test/acme/patched.git#3333";
    let lock = [
        lock_package("user", "0.1.0", None, &["hub"]),
        lock_package("hub", "0.1.0", Some(patched), &["prodlib-foo"]),
        lock_package("prodlib-foo", "0.1.0", Some(PRODLIB), &[]),
        lock_package("prodlib-core", "0.1.0", Some(PRODLIB), &[]),
    ]
    .concat();
    let error = transitive_build(&manifest, &lock).expect_err("the patched crate reaches it");
    assert!(error.contains("hub -> prodlib-foo"), "{error}");
}

#[test]
fn a_lock_behind_the_manifest_walks_every_crate_of_the_dependencys_name() {
    // The member's lock entry lacks the new dependency's edge.
    let lock = [
        lock_package("user", "0.1.0", None, &[]),
        lock_package("hub", "0.1.0", None, &["prodlib-foo"]),
        lock_package("prodlib-foo", "0.1.0", Some(PRODLIB), &[]),
        lock_package("prodlib-core", "0.1.0", Some(PRODLIB), &[]),
    ]
    .concat();
    let error = transitive_build(&dep_named("hub"), &lock).expect_err("walked from the name");
    assert!(error.contains("hub -> prodlib-foo"), "{error}");
}

#[test]
fn a_hub_crate_version_the_member_does_not_use_is_not_walked() {
    let lock = [
        lock_package("user", "0.1.0", None, &["hub 0.2.0"]),
        lock_package("hub", "0.1.0", None, &["prodlib-foo"]),
        lock_package("hub", "0.2.0", None, &[]),
        lock_package("prodlib-foo", "0.1.0", Some(PRODLIB), &[]),
        lock_package("prodlib-core", "0.1.0", Some(PRODLIB), &[]),
    ]
    .concat();
    transitive_build(&dep_named("hub"), &lock).expect("version 0.2.0 reaches nothing");
}

#[test]
fn a_renamed_external_dependency_that_turns_on_the_device_feature_is_refused_in_the_testing_world()
{
    let cuda = dep("ext", Some("gpu-cuda"), "null", None, false)
        .replace("\"features\":[]", "\"features\":[\"cuda\"]");
    let packages = [
        package("m", r#""cuda":[]"#, &[], false, None),
        package("user", "", &[cuda], false, None),
    ];
    let config = "[device]\nmember = \"m\"\nfeature = \"cuda\"\nexternal = [\"ext\"]\n\n\
        [external.crates]\next = \"@m//ext\"\ngpu-cuda = \"@m//ext\"\n";
    let error = generated(&packages, config)
        .expect_err("the renamed key opens the card in the testing world");
    assert!(error.contains("testing world resolves"), "{error}");
}

#[test]
fn a_renamed_dev_dependency_is_not_given_to_the_doctests_as_aliases() {
    let packages = [
        package("base", "", &[], false, None),
        package(
            "user",
            "",
            &[dep("base", Some("dev-base"), "dev", Some("base"), false)],
            false,
            None,
        ),
    ];
    let error = generated(&packages, "").expect_err("a doctest cannot name the dependency");
    assert!(
        error.contains("doctests") && error.contains("`dev_base`") && error.contains("aliases"),
        "{error}"
    );
}

#[test]
fn a_build_script_tag_set_is_derived_from_gpu_and_from_absolute_paths_in_its_environment() {
    let build = |config: &str| {
        let files = generated(&[package("gpu", "", &[], true, None)], config).expect("generates");
        rule(&files["gpu/BUILD.bazel"], "build_script").to_owned()
    };
    let script = build(
        "[packages.gpu]\nbuild_script_env = { CUDA_HOME = \"/opt/cuda\" }\nbuild_script_tags = [\"gpu\"]\n",
    );
    assert!(
        script.contains(
            "tags = [\n        \"external\",\n        \"gpu\",\n        \"no-cache\",\n        \"no-remote-cache\",\n    ]"
        ),
        "{script}"
    );
    // A relative value and no gpu tag derive nothing.
    let script = build(
        "[packages.gpu]\nbuild_script_env = { MODE = \"fast\" }\nbuild_script_tags = [\"x\"]\n",
    );
    assert!(
        script.contains("tags = [\"x\"]") && !script.contains("no-cache"),
        "{script}"
    );
}

#[test]
fn an_explicit_opt_in_marks_a_build_script_uncached() {
    let files = generated(
        &[package("probe", "", &[], true, None)],
        "[packages.probe]\nbuild_script_uncached = true\n",
    )
    .expect("generates");
    let script = rule(&files["probe/BUILD.bazel"], "build_script");
    assert!(
        script.contains("\"no-cache\"") && script.contains("\"no-remote-cache\""),
        "{script}"
    );
    // A package with no build script has nothing to leave uncached; a non-boolean value is refused.
    let error = generated(
        &[package("probe", "", &[], false, None)],
        "[packages.probe]\nbuild_script_uncached = true\n",
    )
    .expect_err("refused");
    assert!(
        error.contains("probe") && error.contains("build script"),
        "{error}"
    );
    let error = generated(
        &[package("probe", "", &[], true, None)],
        "[packages.probe]\nbuild_script_uncached = \"yes\"\n",
    )
    .expect_err("refused");
    assert!(error.contains("build_script_uncached"), "{error}");
}

#[test]
fn a_build_script_gets_the_libraries_of_its_dependencies_that_have_links_as_link_deps() {
    let packages = [
        package("sys", "", &[], true, Some("zlib")),
        package("plain", "", &[], true, None),
        package(
            "user",
            "",
            &[
                dep("sys", None, "null", Some("sys"), false),
                dep("plain", None, "null", Some("plain"), false),
                dep("sys", Some("build-sys"), "build", Some("sys"), false),
            ],
            true,
            None,
        ),
    ];
    let files = generated(&packages, "").expect("generates");
    let script = rule(&files["user/BUILD.bazel"], "build_script");
    assert!(script.contains("link_deps = [\"//sys:sys\"]"), "{script}");
    // Only a dependency with a `links` build script has `DEP_<links>_*` to give.
    assert!(
        !rule(&files["sys/BUILD.bazel"], "build_script").contains("link_deps"),
        "{}",
        files["sys/BUILD.bazel"]
    );
}

/// `generated` with the crate lock `lock` set as `[root] crate_lock`.
fn generated_locked(
    packages: &[String],
    config: &str,
    lock: &str,
) -> Result<BTreeMap<String, String>, String> {
    let metadata = json::parse(&format!(
        r#"{{"workspace_root":"/w","packages":[{}]}}"#,
        packages.join(",")
    ))?;
    let config = Config::parse(&format!("{config}[root]\ncrate_lock = \"l.json\"\n"))?;
    let read = |path: &str| {
        Ok(match path {
            "l.json" => lock,
            "MODULE.bazel" => {
                "crate.from_cargo(\n    name = \"crates\",\n    lockfile = \"//:l.json\",\n)\n"
            }
            _ => "[package]\n",
        }
        .to_owned())
    };
    generate(&load(&metadata, &read, config)?)
}

#[test]
fn a_build_script_gets_the_hub_label_of_a_third_party_dependency_with_links_as_a_link_dep() {
    let lock = r#"{"crates":{
      "zsys 1.0.0":{"name":"zsys","build_script_attrs":{"links":"z"}},
      "plainc 1.0.0":{"name":"plainc"}
    }}"#;
    let packages = [package(
        "user",
        "",
        &[
            dep_named("zsys"),
            dep_named("plainc"),
            dep("zsys", Some("build-zsys"), "build", None, false),
        ],
        true,
        None,
    )];
    let files = generated_locked(&packages, "", lock).expect("generates");
    let script = rule(&files["user/BUILD.bazel"], "build_script");
    assert!(
        script.contains("link_deps = [\"@crates//:zsys\"]"),
        "{script}"
    );
    // Without the lock the crate's `links` is unknown: nothing is passed.
    let files = generated(&packages, "").expect("generates");
    assert!(!rule(&files["user/BUILD.bazel"], "build_script").contains("link_deps"));
}

/// `a` of `scratch`'s kind with a build script that depends on `tool` as a build-dependency asking for `features`.
fn build_dependency_packages(features: &str) -> [String; 2] {
    let build_dep = dep("tool", None, "build", Some("tool"), false)
        .replace("\"features\":[]", &format!("\"features\":[{features}]"));
    [
        package("tool", r#""default":[],"fast":[]"#, &[], false, None),
        package("app", "", &[build_dep], true, None),
    ]
}

#[test]
fn a_build_dependency_does_not_turn_features_on_in_the_normal_build() {
    let error = generated(&build_dependency_packages("\"fast\""), "").expect_err("refused");
    assert!(
        error.contains("tool") && error.contains("fast") && error.contains("build-dependency"),
        "{error}"
    );
    // Asking for nothing the normal build lacks generates, and the library has no feature the build script asked for.
    let files = generated(&build_dependency_packages(""), "").expect("generates");
    assert!(
        !rule(&files["tool/BUILD.bazel"], "tool").contains("fast"),
        "{}",
        files["tool/BUILD.bazel"]
    );
}

/// `app` whose build script has `tool` as an optional build-dependency asking for `fast`, turned on only by the feature
/// `with-tool`, which `app`'s own dev-dependency turns on (the testing world alone has the edge).
fn optional_build_dependency_packages() -> [String; 2] {
    let with_features = |dep: String, features: &str| {
        dep.replace("\"features\":[]", &format!("\"features\":[{features}]"))
    };
    let build_dep = with_features(dep("tool", None, "build", Some("tool"), true), "\"fast\"");
    let app_dev = with_features(dep("app", None, "dev", Some("app"), false), "\"with-tool\"");
    [
        package("tool", r#""default":[],"fast":[]"#, &[], false, None),
        package(
            "app",
            r#""with-tool":["dep:tool"]"#,
            &[build_dep, app_dev],
            true,
            None,
        ),
    ]
}

#[test]
fn a_build_dependency_on_in_one_world_without_its_feature_there_is_refused_naming_the_world() {
    let error = generated(&optional_build_dependency_packages(), "").expect_err("refused");
    assert!(
        error.contains("tool") && error.contains("fast") && error.contains("Testing"),
        "{error}"
    );
}

#[test]
fn an_own_file_outside_the_source_directories_is_gathered_for_the_stale_test() {
    let (files, _) = path_workspace(
        "own-files",
        &[
            (
                "a/src/lib.rs",
                "const S: &str = include_str!(\"../schema.sql\");\n",
            ),
            (
                "a/build.rs",
                "const K: &str = include_str!(\"kernels/x\");\n",
            ),
            (
                "a/tests/t.rs",
                "const T: &str = include_str!(\"../data/t.txt\");\n",
            ),
            ("a/schema.sql", ""),
            ("a/kernels/x", ""),
            ("a/data/t.txt", ""),
            ("b/src/lib.rs", ""),
        ],
    )
    .expect("generates");
    let a = &files["a/BUILD.bazel"];
    let sources = rule(a, "sources");
    for want in ["schema.sql", "kernels/x", "data/t.txt"] {
        assert!(
            sources.contains(&format!("\"{want}\"")),
            "{want} in\n{sources}"
        );
    }
    assert!(!rule(&files["b/BUILD.bazel"], "sources").contains("schema"));
}

/// `Cargo.lock` entries `(name, source)`.
fn lock_of(entries: &[(&str, &str)]) -> String {
    entries
        .iter()
        .map(|(name, source)| {
            format!(
                "[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\nsource = \"{source}\"\n\n"
            )
        })
        .collect()
}

/// A dependency of `user` with the manifest source `source` (and the key `rename`).
fn sourced_dep(name: &str, rename: Option<&str>, source: &str) -> String {
    dep(name, rename, "null", None, false).replacen(
        "\"features\":[]",
        &format!("\"features\":[],\"source\":\"{source}\""),
        1,
    )
}

/// `user` with `deps`, generated with `lock` as Cargo.lock (none: the file is missing).
fn generate_user(
    deps: &[String],
    config: &str,
    lock: Option<&str>,
) -> Result<BTreeMap<String, String>, String> {
    let packages = [package("user", "", deps, false, None)];
    let metadata = json::parse(&format!(
        r#"{{"workspace_root":"/w","packages":[{}]}}"#,
        packages.join(",")
    ))?;
    let read = |path: &str| match (path, lock) {
        ("Cargo.lock", None) => Err("reading Cargo.lock: not found".to_owned()),
        ("Cargo.lock", Some(lock)) => Ok(lock.to_owned()),
        _ => Ok("[package]\n".to_owned()),
    };
    generate(&load(&metadata, &read, Config::parse(config)?)?)
}

const MAPPED_CORE: &str = "[external.crates]\nprodlib-core = \"@prodlib//prodlib-core\"\n";
const GIT_FOO: &str = "git+https://example.test/acme/prodlib?branch=main";

#[test]
fn a_mapped_module_with_no_readable_cargo_lock_is_refused() {
    let foo = sourced_dep("prodlib-foo", None, GIT_FOO);
    let error = generate_user(&[foo], MAPPED_CORE, None).expect_err("the lock is needed");
    assert!(error.contains("Cargo.lock"), "{error}");
    generate_user(&[], "", None).expect("no mapping, no lock needed");
}

#[test]
fn a_mapping_under_a_rename_key_still_names_its_repository() {
    let lock = lock_of(&[
        ("prodlib-core", "git+https://example.test/acme/prodlib#1111"),
        ("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
    ]);
    let deps = [
        sourced_dep("prodlib-core", Some("core-alias"), GIT_FOO),
        sourced_dep("prodlib-foo", None, GIT_FOO),
    ];
    let config = "[external.crates]\ncore-alias = \"@prodlib//prodlib-core\"\n";
    let error = generate_user(&deps, config, Some(&lock)).expect_err("a second copy");
    assert!(
        error.contains("prodlib-foo") && error.contains("core-alias"),
        "{error}"
    );
}

#[test]
fn a_registry_crate_named_like_a_git_crate_of_a_mapped_module_goes_to_the_hub() {
    let lock = lock_of(&[
        ("prodlib-core", "git+https://example.test/acme/prodlib#1111"),
        ("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
        ("prodlib-foo", "registry+https://index.example.test"),
    ]);
    let registry = sourced_dep("prodlib-foo", None, "registry+https://index.example.test");
    let files = generate_user(&[registry], MAPPED_CORE, Some(&lock)).expect("the hub's crate");
    assert!(files["user/BUILD.bazel"].contains("@crates//:prodlib-foo"));
}

#[test]
fn spellings_of_one_repository_compare_equal() {
    let same = [
        "git+https://h/o/r.git?rev=x#1",
        "git+ssh://git@h:22/o/r",
        "git+https://H:443/o/r/",
    ];
    for source in same {
        assert_eq!(
            crate::model::git_repository(source).as_deref(),
            Some("h/o/r"),
            "{source}"
        );
    }
    assert_eq!(crate::model::git_repository("registry+https://h/o/r"), None);
}

/// Member `a` with the binaries `tool` and `other` and the tests `t` and `u`, whose sources are `files`.
fn bins_named_by(tag: &str, files: &[(&str, &str)]) -> (String, String) {
    let mut all = vec![("a/src/lib.rs", ""), ("a/src/main.rs", "")];
    all.extend_from_slice(files);
    let (built, _) =
        scratch_workspace(tag, &all, &[two_binary_package("")], "").expect("generates");
    let build = &built["a/BUILD.bazel"];
    (
        rule(build, "t_test").to_owned(),
        rule(build, "u_test").to_owned(),
    )
}

#[test]
fn a_binary_named_in_a_file_a_test_names_by_path_reaches_that_test() {
    let (t, u) = bins_named_by(
        "bins-path",
        &[
            (
                "a/tests/t.rs",
                "#[path = \"../benches/support.rs\"]\nmod support;\n#[path = \"../fixtures/more.rs\"]\nmod more;\n",
            ),
            ("a/tests/u.rs", ""),
            (
                "a/benches/support.rs",
                "const T: &str = env!(\"CARGO_BIN_EXE_tool\");\n",
            ),
            (
                "a/fixtures/more.rs",
                "const O: &str = env!(\"CARGO_BIN_EXE_other\");\n",
            ),
        ],
    );
    assert!(
        t.contains("CARGO_BIN_EXE_tool") && t.contains("CARGO_BIN_EXE_other"),
        "{t}"
    );
    // `u` lists the same `#[path]` files in its `srcs`, so it names the same binaries.
    assert!(u.contains("CARGO_BIN_EXE_tool"), "{u}");
}

#[test]
fn a_binary_a_cargo_bin_macro_names_reaches_its_test() {
    let (t, u) = bins_named_by(
        "bins-macro",
        &[
            ("a/tests/t.rs", "let p = snapbox::cargo_bin!(\"tool\");\n"),
            (
                "a/tests/u.rs",
                "let c = assert_cmd::Command::cargo_bin(\"other\");\n",
            ),
        ],
    );
    assert!(
        t.contains("CARGO_BIN_EXE_tool") && !t.contains("other"),
        "{t}"
    );
    assert!(
        u.contains("CARGO_BIN_EXE_other") && !u.contains("tool"),
        "{u}"
    );
}

/// The lock entry of `user` with `dependencies`.
fn user_entry(dependencies: &[&str]) -> String {
    let list: String = dependencies
        .iter()
        .map(|d| format!("    \"{d}\",\n"))
        .collect();
    format!("[[package]]\nname = \"user\"\nversion = \"0.1.0\"\ndependencies = [\n{list}]\n\n")
}

#[test]
fn a_patched_crate_is_judged_by_the_source_the_lock_resolved_it_to() {
    let upstream = "git+https://example.test/acme/prodlib";
    // `[patch."<upstream>"]` to a mirror: the lock records the mirror, the manifest the upstream.
    let mirrored = [
        lock_of(&[
            ("prodlib-core", "git+https://mirror.test/acme/prodlib#1111"),
            ("prodlib-foo", "git+https://mirror.test/acme/prodlib#1111"),
        ]),
        user_entry(&["prodlib-foo"]),
    ]
    .concat();
    let error = generate_user(
        &[sourced_dep("prodlib-foo", None, upstream)],
        MAPPED_CORE,
        Some(&mirrored),
    )
    .expect_err("a second copy through a patched mirror");
    assert!(error.contains("prodlib-foo"), "{error}");
    // `[patch.crates-io]` to the module's repository: the manifest says registry.
    let patched = [
        lock_of(&[
            ("prodlib-core", "git+https://example.test/acme/prodlib#1111"),
            ("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
        ]),
        user_entry(&["prodlib-foo"]),
    ]
    .concat();
    let registry = sourced_dep("prodlib-foo", None, "registry+https://index.example.test");
    let error = generate_user(&[registry], MAPPED_CORE, Some(&patched))
        .expect_err("a second copy through a patched registry crate");
    assert!(error.contains("prodlib-foo"), "{error}");
}

#[test]
fn a_dependency_the_lock_resolves_to_the_registry_goes_to_the_hub_beside_a_git_crate_of_that_name()
{
    let lock = [
        lock_of(&[
            ("prodlib-core", "git+https://example.test/acme/prodlib#1111"),
            ("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
            ("prodlib-foo", "registry+https://index.example.test"),
        ]),
        user_entry(&["prodlib-foo 0.1.0 (registry+https://index.example.test)"]),
    ]
    .concat();
    let registry = sourced_dep("prodlib-foo", None, "registry+https://index.example.test");
    let files = generate_user(&[registry], MAPPED_CORE, Some(&lock)).expect("the hub's crate");
    assert!(files["user/BUILD.bazel"].contains("@crates//:prodlib-foo"));
}

/// `Cargo.lock` with `packages` and the lock entry of `user` with `dependencies`.
fn lock_with_user(packages: &[(&str, &str)], dependencies: &[&str]) -> String {
    [lock_of(packages), user_entry(dependencies)].concat()
}

#[test]
fn a_git_entry_beside_a_registry_crate_of_its_name_and_version_is_a_second_copy() {
    // Cargo writes the entry's source without the package's `#<sha>`.
    let lock = lock_with_user(
        &[
            ("prodlib-core", "git+https://example.test/acme/prodlib#1111"),
            ("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
            ("prodlib-foo", "registry+https://index.example.test"),
        ],
        &["prodlib-foo 0.1.0 (git+https://example.test/acme/prodlib)"],
    );
    let git = sourced_dep("prodlib-foo", None, "git+https://example.test/acme/prodlib");
    let error = generate_user(&[git], MAPPED_CORE, Some(&lock)).expect_err("a second copy");
    assert!(
        error.contains("Map prodlib-foo in [external.crates]"),
        "{error}"
    );
}

#[test]
fn a_git_entry_is_judged_by_the_repository_it_names_among_two_of_its_name() {
    let packages = [
        ("prodlib-core", "git+https://example.test/acme/prodlib#1111"),
        ("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
        (
            "prodlib-foo",
            "git+https://example.test/other/fork?branch=dev#2222",
        ),
    ];
    let module = lock_with_user(
        &packages,
        &["prodlib-foo 0.1.0 (git+https://example.test/acme/prodlib)"],
    );
    let git = sourced_dep("prodlib-foo", None, "git+https://example.test/acme/prodlib");
    let error = generate_user(&[git], MAPPED_CORE, Some(&module)).expect_err("a second copy");
    assert!(
        error.contains("Map prodlib-foo in [external.crates]"),
        "{error}"
    );
    let fork = lock_with_user(
        &packages,
        &["prodlib-foo 0.1.0 (git+https://example.test/other/fork?branch=dev)"],
    );
    let git = sourced_dep(
        "prodlib-foo",
        None,
        "git+https://example.test/other/fork?branch=dev",
    );
    let files = generate_user(&[git], MAPPED_CORE, Some(&fork)).expect("another repository");
    assert!(files["user/BUILD.bazel"].contains("@crates//:prodlib-foo"));
}

#[test]
fn a_lock_entry_that_names_no_package_of_the_lock_is_refused() {
    let lock = lock_with_user(
        &[
            ("prodlib-core", "git+https://example.test/acme/prodlib#1111"),
            ("prodlib-foo", "git+https://example.test/acme/prodlib#1111"),
        ],
        &["prodlib-foo 0.2.0 (git+https://example.test/acme/prodlib)"],
    );
    let git = sourced_dep("prodlib-foo", None, "git+https://example.test/acme/prodlib");
    let error = generate_user(&[git], MAPPED_CORE, Some(&lock)).expect_err("a stale lock");
    assert!(
        error.contains("`prodlib-foo 0.2.0 (git+https://example.test/acme/prodlib)` of `user`"),
        "{error}"
    );
}

#[test]
fn an_integration_test_gets_each_binary_in_its_run_time_environment_too() {
    let (files, _) = scratch_workspace(
        "bins-env",
        &[
            ("a/src/lib.rs", ""),
            ("a/src/main.rs", ""),
            ("a/tests/t.rs", "env!(\"CARGO_BIN_EXE_tool\");\n"),
            ("a/tests/u.rs", ""),
        ],
        &[two_binary_package("")],
        "",
    )
    .expect("generates");
    let test = rule(&files["a/BUILD.bazel"], "t_test");
    let env = test
        .split("    env = {")
        .nth(1)
        .expect("an env")
        .split('}')
        .next()
        .unwrap();
    assert!(
        env.contains("\"CARGO_BIN_EXE_tool\": \"$(rootpath :tool)\""),
        "{test}"
    );
}

#[test]
fn a_cargo_bin_call_with_no_name_names_the_binary_called_after_the_package() {
    // A package with only a binary, called after it.
    let package = package("a", "", &[], false, None)
        .replacen(
            "\"kind\":[\"lib\"],\"crate_types\":[\"lib\"]",
            "\"kind\":[\"bin\"],\"crate_types\":[\"bin\"]",
            1,
        )
        .replacen("src/lib.rs", "src/main.rs", 1)
        .replacen("\"doctest\":true", "\"doctest\":false", 1);
    let (files, _) = scratch_workspace(
        "bins-pkg",
        &[
            ("a/src/main.rs", ""),
            ("a/tests/t.rs", "let p = snapbox::cargo_bin!();\n"),
        ],
        &[package],
        "",
    )
    .expect("generates");
    assert!(rule(&files["a/BUILD.bazel"], "t_test").contains("CARGO_BIN_EXE_a\""));
}

/// `a` with its library, the test `t`, and one more target of `kind` named `extra` that requires `feature`.
fn package_with_required(kind: &str, extra: &str, feature: &str) -> String {
    let src = match kind {
        "bin" => format!("src/bin/{extra}.rs"),
        "example" => format!("examples/{extra}.rs"),
        _ => format!("tests/{extra}.rs"),
    };
    let target = format!(
        r#"{{"name":"{extra}","kind":["{kind}"],"crate_types":["bin"],"src_path":"/w/a/{src}","edition":"2024","test":true,"doctest":false,"required-features":["{feature}"]}}"#
    );
    package("a", r#""fake":[],"cuda":[]"#, &[], false, None).replacen(
        "\"targets\":[",
        &format!("\"targets\":[{target},"),
        1,
    )
}

fn skip_comment_of(build: &str, extra: &str, feature: &str) -> bool {
    build
        .lines()
        .any(|l| l.starts_with('#') && l.contains(&format!("`{extra}`")) && l.contains(feature))
}

#[test]
fn a_test_requiring_a_feature_no_world_has_is_left_out_with_a_comment() {
    let files = generated(&[package_with_required("test", "slow", "fake")], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(skip_comment_of(build, "slow", "fake"), "{build}");
    assert!(!build.contains("name = \"slow_test\""), "{build}");
    assert!(build.contains("name = \"t_test\""), "{build}");
    assert!(build.contains("name = \"a\""), "{build}");
}

#[test]
fn a_binary_requiring_a_feature_no_world_has_is_left_out_with_a_comment() {
    let files = generated(&[package_with_required("bin", "tool", "fake")], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(skip_comment_of(build, "tool", "fake"), "{build}");
    assert!(!build.contains("name = \"tool\""), "{build}");
    assert!(!build.contains("name = \"tool_bin_test\""), "{build}");
    assert!(build.contains("name = \"t_test\""), "{build}");
}

#[test]
fn an_example_requiring_a_feature_no_world_has_is_left_out_with_a_comment() {
    let files =
        generated(&[package_with_required("example", "demo", "fake")], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(skip_comment_of(build, "demo", "fake"), "{build}");
    assert!(!build.contains("name = \"demo\""), "{build}");
    assert!(build.contains("name = \"t_test\""), "{build}");
}

/// A feature only the device world turns on is a feature a world has: the test is built there, not skipped.
#[test]
fn a_test_requiring_a_device_only_feature_is_still_built_in_the_device_world() {
    let config = "[device]\nmember = \"a\"\nfeature = \"cuda\"\nalso = [\"fake\"]\n";
    let files =
        generated(&[package_with_required("test", "slow", "fake")], config).expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(!skip_comment_of(build, "slow", "fake"), "{build}");
    assert!(!build.contains("name = \"slow_test\""), "{build}");
    assert!(build.contains("name = \"slow_cuda_test\""), "{build}");
}

#[test]
fn a_package_whose_only_target_is_skipped_still_generates_without_a_rule_for_it() {
    let package = package("a", r#""fake":[]"#, &[], false, None)
        .replacen(
            "\"kind\":[\"lib\"],\"crate_types\":[\"lib\"]",
            "\"kind\":[\"bin\"],\"crate_types\":[\"bin\"],\"required-features\":[\"fake\"]",
            1,
        )
        .replacen("src/lib.rs", "src/main.rs", 1)
        .replacen("\"doctest\":true", "\"doctest\":false", 1);
    let files = generated(&[package], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(skip_comment_of(build, "a", "fake"), "{build}");
    assert!(!build.contains("name = \"a\""), "{build}");
}

#[test]
fn a_binary_requiring_a_dependencys_feature_the_dependency_has_by_default_is_generated() {
    let a = package_with_required("bin", "tool", "dep/f")
        .replacen(
            "\"dependencies\":[]",
            &format!(
                "\"dependencies\":[{}]",
                dep("b", Some("renamed-b"), "null", Some("b"), false)
            ),
            1,
        )
        .replace("dep/f", "renamed-b/f");
    let b = package("b", r#""default":["f"],"f":[]"#, &[], false, None);
    let files = generated(&[a, b], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(!build.contains("Skipped"), "{build}");
    assert!(build.contains("name = \"tool\""), "{build}");
}

#[test]
fn a_skipped_binarys_root_alias_is_named_in_its_comment() {
    let extras = r#""metadata":{"bazel":{"bin":{"tool":{"root_alias":"toolalias"}}}}"#;
    let package =
        package_with_required("bin", "tool", "fake").replacen("\"metadata\":null", extras, 1);
    let files = generated(&[package], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(build.contains("`//:toolalias`"), "{build}");
}

/// `a` with a binary `tool` requiring `required`, and a third-party dependency `serde` asking for `features`.
fn package_requiring_serde(required: &str, features: &str) -> String {
    let serde = dep("serde", None, "null", None, false).replacen(
        "\"features\":[]",
        &format!("\"features\":[{features}]"),
        1,
    );
    package_with_required("bin", "tool", required).replacen(
        "\"dependencies\":[]",
        &format!("\"dependencies\":[{serde}]"),
        1,
    )
}

#[test]
fn a_binary_requiring_a_third_party_feature_a_dependency_names_is_generated() {
    let files =
        generated(&[package_requiring_serde("serde/std", "\"std\"")], "").expect("generates");
    let build = &files["a/BUILD.bazel"];
    assert!(!build.contains("Skipped"), "{build}");
    assert!(build.contains("name = \"tool\""), "{build}");
}

#[test]
fn a_binary_requiring_a_third_party_feature_no_dependency_names_is_refused() {
    let error =
        generated(&[package_requiring_serde("serde/std", "")], "").expect_err("cannot be checked");
    assert!(
        error.contains("`serde/std`")
            && error.contains("cannot be checked")
            && error.contains("`features`"),
        "{error}"
    );
}

#[test]
fn a_required_feature_of_an_optional_dependency_with_a_question_mark_is_refused() {
    let error = generated(&[package_requiring_serde("serde?/std", "\"std\"")], "")
        .expect_err("weak required feature");
    assert!(
        error.contains("`?` is not allowed in required-features"),
        "{error}"
    );
}
