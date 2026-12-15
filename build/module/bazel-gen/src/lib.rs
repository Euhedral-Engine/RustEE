#![doc = include_str!("../README.md")]

pub mod cfg;
pub mod config;
pub mod emit;
pub mod json;
pub mod model;
pub mod sha256;
pub mod starlark;
pub mod worlds;

#[cfg(test)]
mod android_tests;
#[cfg(test)]
mod feature_world_tests;
#[cfg(test)]
mod fixture_tests;

#[cfg(test)]
mod rename_build_tests;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use crate::model::Workspace;

/// Reads the configuration: the file `path` names, else the root's `bazel_gen.toml` when there is one, else the defaults.
/// Also gives the file's root-relative path when it is inside the root.
pub fn load_config(
    root: &Path,
    path: Option<&Path>,
) -> Result<(config::Config, Option<String>), String> {
    let path = match path {
        Some(path) => path.to_owned(),
        None if root.join(config::FILE).is_file() => root.join(config::FILE),
        None => return Ok((config::Config::default(), None)),
    };
    let text =
        std::fs::read_to_string(&path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    let config = config::Config::parse(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let inside = path
        .strip_prefix(root)
        .ok()
        .map(|p| p.to_string_lossy().replace('\\', "/"));
    Ok((config, inside))
}

/// Reads the workspace at `root` with `cargo metadata --no-deps` (run with `cargo`, and `CARGO_HOME` when given), the
/// members' manifests and the configuration ([`load_config`]).
pub fn load_workspace(
    root: &Path,
    cargo: &str,
    cargo_home: Option<&Path>,
    config_path: Option<&Path>,
) -> Result<Workspace, String> {
    let (config, config_file) = load_config(root, config_path)?;
    let mut command = Command::new(cargo);
    if let Some(home) = cargo_home {
        command.env("CARGO_HOME", home);
    }
    let output = command
        .args([
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--offline",
            "--manifest-path",
        ])
        .arg(root.join("Cargo.toml"))
        .output()
        .map_err(|e| format!("running `{cargo} metadata`: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "`cargo metadata` failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let text =
        String::from_utf8(output.stdout).map_err(|_| "cargo metadata printed invalid UTF-8")?;
    let metadata = json::parse(&text)?;
    let mut ws = model::load(
        &metadata,
        &|path| {
            std::fs::read_to_string(root.join(path)).map_err(|e| format!("reading {path}: {e}"))
        },
        config,
    )?;
    ws.config_file = config_file;
    find_path_modules(&mut ws, root)?;
    Ok(ws)
}

/// Refuses a `[root] keep` directory that is a member directory or inside a member (the generator writes that BUILD
/// file). Needs no files, so it runs wherever the generator does.
pub fn check_keep_members(ws: &Workspace) -> Result<(), String> {
    for dir in &ws.config.keep {
        if let Some(member) = ws
            .packages
            .iter()
            .map(|p| p.dir.as_str())
            .find(|m| m == dir || dir.starts_with(&format!("{m}/")))
        {
            return Err(format!(
                "bazel_gen.toml: keep `{dir}` is, or is inside, the member `{member}`, whose BUILD file the generator writes: keep a directory outside every member"
            ));
        }
    }
    Ok(())
}

/// The nearest `keep` directory above the root-relative `path`, if any.
pub fn kept_ancestor<'a>(path: &str, keep: &'a [String]) -> Option<&'a str> {
    keep.iter()
        .filter(|dir| path.starts_with(&format!("{dir}/")))
        .max_by_key(|dir| dir.len())
        .map(String::as_str)
}

/// Refuses a `[root] keep` directory (checked on the real tree `root`; a test's runfiles copy has no kept package) that
/// is in `.bazelignore` (Bazel does not see it), has no BUILD file, or holds a file a root filegroup's glob matches
/// (its BUILD file would cut the root package's glob, which then misses that file). Files of a nested package or member
/// inside it were already cut from the root glob, so they are not looked at.
pub fn check_keep_on_disk(ws: &Workspace, root: &Path) -> Result<(), String> {
    if ws.config.keep.is_empty() {
        return Ok(());
    }
    let ignored = bazelignore(root)?;
    let members: Vec<&str> = ws.packages.iter().map(|p| p.dir.as_str()).collect();
    let real_root = std::fs::canonicalize(root).map_err(|e| format!("resolving the root: {e}"))?;
    for dir in &ws.config.keep {
        let inside = |outer: &str, path: &str| path.starts_with(&format!("{outer}/"));
        if let Some(entry) = ignored.iter().find(|e| *e == dir || inside(e, dir)) {
            return Err(format!(
                "bazel_gen.toml: keep `{dir}` is under the `.bazelignore` entry `{entry}`, so Bazel cannot see its package or give it the tests' visibility: remove the entry"
            ));
        }
        let package = root.join(dir);
        if !package.join("BUILD.bazel").is_file() && !package.join("BUILD").is_file() {
            return Err(format!(
                "bazel_gen.toml: keep `{dir}` has no BUILD file: write the package, or remove the entry"
            ));
        }
        let mut walk = Walk {
            root,
            real_root: &real_root,
            ignored: &ignored,
            members: &members,
            seen: BTreeSet::new(),
            files: Vec::new(),
        };
        walk.dir(dir)?;
        for file in &walk.files {
            if let Some((name, _)) = ws
                .config
                .filegroups
                .iter()
                .find(|(_, globs)| globs.iter().any(|g| glob_matches(g, file)))
            {
                return Err(format!(
                    "bazel_gen.toml: keep `{dir}` holds {file}, which the root filegroup `{name}` globs: the kept package's BUILD file would cut that glob, so the root package would not see the file; move the file or narrow the glob"
                ));
            }
        }
    }
    Ok(())
}

/// The files of one kept package, as the root package's globs would have reached them: not those of a nested package, a
/// member, an ignored directory or Cargo's `target`, and through a symlink to a directory inside the root (Bazel's glob
/// follows it) once per resolved directory, so a loop ends. A dangling link is skipped.
struct Walk<'a> {
    root: &'a Path,
    real_root: &'a Path,
    ignored: &'a [String],
    members: &'a [&'a str],
    seen: BTreeSet<std::path::PathBuf>,
    files: Vec<String>,
}

impl Walk<'_> {
    fn dir(&mut self, dir: &str) -> Result<(), String> {
        let at = self.root.join(dir);
        let real = std::fs::canonicalize(&at).map_err(|e| format!("listing {dir}: {e}"))?;
        if !self.seen.insert(real) {
            return Ok(());
        }
        let entries = std::fs::read_dir(&at).map_err(|e| format!("listing {dir}: {e}"))?;
        let cargo_output_here = at.join("Cargo.toml").is_file();
        for entry in entries {
            let entry = entry.map_err(|e| e.to_string())?;
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = format!("{dir}/{name}");
            let Ok(meta) = std::fs::metadata(entry.path()) else {
                continue;
            };
            if !meta.is_dir() {
                self.files.push(path);
                continue;
            }
            let own_package =
                entry.path().join("BUILD.bazel").is_file() || entry.path().join("BUILD").is_file();
            let outside = std::fs::canonicalize(entry.path())
                .is_ok_and(|real| !real.starts_with(self.real_root));
            let skip = self.ignored.contains(&path)
                || self.members.contains(&path.as_str())
                || own_package
                || outside
                || (name == "target" && cargo_output_here);
            if !skip {
                self.dir(&path)?;
            }
        }
        Ok(())
    }
}

/// Whether the Bazel `glob` pattern matches the root-relative `path`: `*` and `?` stay inside one path segment, a `**`
/// segment matches any number of segments (none included).
fn glob_matches(pattern: &str, path: &str) -> bool {
    fn segments(pattern: &[&str], path: &[&str]) -> bool {
        match pattern.split_first() {
            None => path.is_empty(),
            Some((&"**", rest)) => (0..=path.len()).any(|skip| segments(rest, &path[skip..])),
            Some((first, rest)) => path.split_first().is_some_and(|(head, tail)| {
                segment(first.as_bytes(), head.as_bytes()) && segments(rest, tail)
            }),
        }
    }
    fn segment(pattern: &[u8], text: &[u8]) -> bool {
        match pattern.split_first() {
            None => text.is_empty(),
            Some((b'*', rest)) => (0..=text.len()).any(|skip| segment(rest, &text[skip..])),
            Some((b'?', rest)) => text
                .split_first()
                .is_some_and(|(_, tail)| segment(rest, tail)),
            Some((c, rest)) => text
                .split_first()
                .is_some_and(|(t, tail)| t == c && segment(rest, tail)),
        }
    }
    let pattern: Vec<&str> = pattern.split('/').collect();
    let path: Vec<&str> = path.split('/').collect();
    segments(&pattern, &path)
}

/// Fills each member's [`model::Package::path_modules`], [`model::Package::local_srcs`], [`model::Package::local_data`]
/// and [`model::Package::foreign_srcs`], and the workspace's [`model::Workspace::exports`], from the `#[path = "..."]`
/// attributes and literal includes (`include_str!`, `include_bytes!`, `include!`) of the member's `src/`, `tests/`,
/// `examples/`, `benches/` and `build.rs` files under `root`, of the package files those name, and of the foreign
/// source files they name. What a file names is credited to every directory whose targets compile it: its own
/// directory, and `src/` for a file that `src/` loads, directly or through a chain of `#[path]` or `include!`, wherever
/// the file lives. A named file that does not exist is not followed; rustc refuses it if its attribute is live.
/// A file outside the workspace, under a `.bazelignore` entry, or in a Bazel package the generator does not write is
/// an error naming it.
pub fn find_path_modules(ws: &mut Workspace, root: &Path) -> Result<(), String> {
    let ignored = bazelignore(root)?;
    let member_dirs: Vec<String> = ws.packages.iter().map(|p| p.dir.clone()).collect();
    let mut exports: std::collections::BTreeMap<
        String,
        std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
    > = Default::default();
    for package in &mut ws.packages {
        let mut found = Vec::new();
        let mut labels = Vec::new();
        let mut data = Vec::new();
        let mut local: std::collections::BTreeMap<String, Vec<String>> = Default::default();
        let mut local_data: std::collections::BTreeMap<String, Vec<String>> = Default::default();
        let mut build_data = Vec::new();
        let mut files = Vec::new();
        for dir in ["src", "tests", "examples", "benches"] {
            rust_files(&root.join(&package.dir), dir, &mut files)?;
        }
        if root.join(&package.dir).join("build.rs").is_file() {
            files.push("build.rs".to_owned());
        }
        // Foreign files are read too, for the attributes they hold.
        let mut queue: Vec<String> = files
            .iter()
            .map(|f| format!("{}/{f}", package.dir))
            .collect();
        let own = format!("{}/", package.dir);
        let build_rs = format!("{own}build.rs");
        // The directories (`src`, `tests`, ...) whose targets compile each file: a package file's own directory, and
        // those of every file that loads it by `#[path]` or `include!`, transitively. A foreign file has only the
        // latter.
        let mut origins: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> =
            Default::default();
        for file in &queue {
            let dir = file
                .strip_prefix(&own)
                .and_then(|rest| rest.split_once('/'))
                .map_or("src", |(d, _)| d);
            origins
                .entry(file.clone())
                .or_default()
                .insert(dir.to_owned());
        }
        let mut texts: std::collections::BTreeMap<String, String> = Default::default();
        // A file is queued again when its origins grow, so what it names is credited to them too.
        while let Some(file) = queue.pop() {
            if !texts.contains_key(&file) {
                let text = std::fs::read_to_string(root.join(&file))
                    .map_err(|e| format!("reading {file}: {e}"))?;
                texts.insert(file.clone(), text);
            }
            let text = texts[&file].clone();
            let in_build = file == build_rs;
            let dirs: Vec<String> = origins[&file].iter().cloned().collect();
            let mut named: Vec<(String, bool, &str)> = model::path_attributes(&file, &text)?
                .into_iter()
                .map(|t| (t, true, "`#[path]`"))
                .collect();
            for (target, source) in model::include_files(&file, &package.dir, &text)? {
                named.push((target, source, "an include"));
            }
            for (target, source, how) in named {
                if let Some(inside) = target.strip_prefix(&own) {
                    if source {
                        if !in_build {
                            for dir in &dirs {
                                if inside.starts_with(&format!("{dir}/")) {
                                    continue;
                                }
                                if dir == "src" {
                                    found.push(inside.to_owned());
                                } else {
                                    local
                                        .entry(dir.clone())
                                        .or_default()
                                        .push(inside.to_owned());
                                }
                            }
                            // A missing file is not followed: a `#[path]` cfg'd out may name one.
                            if root.join(&target).is_file() {
                                reach(&mut origins, &mut queue, &target, &dirs);
                            }
                        }
                    } else {
                        if !root.join(&target).is_file() {
                            return Err(format!(
                                "{file}: {how} names {target}, which does not exist"
                            ));
                        }
                        if in_build {
                            build_data.push(inside.to_owned());
                        } else {
                            for dir in &dirs {
                                if !inside.starts_with(&format!("{dir}/")) {
                                    local_data
                                        .entry(dir.clone())
                                        .or_default()
                                        .push(inside.to_owned());
                                }
                            }
                        }
                    }
                    continue;
                }
                let (owner, rel) = owning_package(root, &member_dirs, &ignored, &target)
                    .map_err(|e| format!("{file}: {e}"))?;
                if !root.join(&target).is_file() {
                    return Err(format!(
                        "{file}: {how} names {target}, which does not exist"
                    ));
                }
                let label = format!("//{owner}:{rel}");
                if source {
                    labels.push(label);
                    reach(&mut origins, &mut queue, &target, &dirs);
                } else if in_build {
                    build_data.push(label);
                } else {
                    data.push(label);
                }
                exports
                    .entry(owner)
                    .or_default()
                    .entry(rel)
                    .or_default()
                    .insert(package.dir.clone());
            }
        }
        for list in [&mut found, &mut labels, &mut data, &mut build_data] {
            list.sort();
            list.dedup();
        }
        for list in local_data.values_mut().chain(local.values_mut()) {
            list.sort();
            list.dedup();
        }
        package.path_modules = found;
        package.foreign_data = data;
        package.local_srcs = local;
        // Files of the package outside the directories read above, which a test names with `#[path]`.
        for file in package.local_srcs.values().flatten() {
            let path = format!("{own}{file}");
            if let Ok(text) = std::fs::read_to_string(root.join(&path)) {
                texts.entry(path).or_insert(text);
            }
        }
        package.test_bins = test_bins(package, &texts);
        package.foreign_srcs = labels;
        package.local_data = local_data;
        package.build_data = build_data;
    }
    ws.exports = exports;
    Ok(())
}

/// Adds `dirs` to the origins of the file `target` loads, and queues it again when that grows them, so what it names
/// is credited to the new origins as well.
fn reach(
    origins: &mut std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
    queue: &mut Vec<String>,
    target: &str,
    dirs: &[String],
) {
    let set = origins.entry(target.to_owned()).or_default();
    let before = set.len();
    set.extend(dirs.iter().cloned());
    if set.len() > before {
        queue.push(target.to_owned());
    }
}

/// The binaries each integration test of `package` names: those whose `CARGO_BIN_EXE_<bin>` appears in a file of the
/// test's `srcs` (its root, `tests/*/**/*.rs`, the `tests/` files it names from elsewhere and the foreign files).
/// `texts` holds the sources read, by root-relative path.
fn test_bins(
    package: &model::Package,
    texts: &std::collections::BTreeMap<String, String>,
) -> std::collections::BTreeMap<String, std::collections::BTreeSet<String>> {
    let own = format!("{}/", package.dir);
    let tests_dir = format!("{own}tests/");
    let local: Vec<String> = package
        .local_srcs
        .get("tests")
        .into_iter()
        .flatten()
        .map(|file| format!("{own}{file}"))
        .collect();
    let mut found = std::collections::BTreeMap::new();
    for test in package
        .targets
        .iter()
        .filter(|t| t.kind == model::TargetKind::Test)
    {
        let root = format!("{own}{}", test.src);
        let named: std::collections::BTreeSet<String> = package
            .targets
            .iter()
            .filter(|bin| bin.kind == model::TargetKind::Bin)
            .filter(|bin| {
                texts.iter().any(|(path, text)| {
                    let in_srcs = *path == root
                        || path
                            .strip_prefix(&tests_dir)
                            .is_some_and(|rest| rest.contains('/'))
                        || !path.starts_with(&own)
                        || local.contains(path);
                    in_srcs && names_bin_exe(text, &bin.name, &package.name)
                })
            })
            .map(|bin| bin.name.clone())
            .collect();
        found.insert(test.name.clone(), named);
    }
    found
}

/// Whether `text` names the binary `bin`: `CARGO_BIN_EXE_<bin>` as a whole name, or a `cargo_bin!("<bin>")`,
/// `cargo_bin_cmd!("<bin>")` or `cargo_bin("<bin>")` call (assert_cmd and snapbox build the variable name from the
/// literal inside `env!`, or read the variable at run time), and `cargo_bin!()` of the package's own binary.
fn names_bin_exe(text: &str, bin: &str, package: &str) -> bool {
    let needle = format!("CARGO_BIN_EXE_{bin}");
    let literal = format!("\"{bin}\"");
    text.match_indices(&needle).any(|(at, _)| {
        !text[at + needle.len()..]
            .starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    }) || text.match_indices("cargo_bin").any(|(at, word)| {
        let rest = text[at + word.len()..]
            .trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
        let rest = rest.strip_prefix('!').unwrap_or(rest).trim_start();
        rest.strip_prefix('(').is_some_and(|args| {
            let args = args.trim_start();
            // No argument, or the package's name, names the binary called after the package.
            args.starts_with(&literal)
                || bin == package
                    && (args.starts_with(')') || args.starts_with("env!(\"CARGO_PKG_NAME\")"))
        })
    })
}

/// The `.bazelignore` entries, without trailing slashes.
fn bazelignore(root: &Path) -> Result<Vec<String>, String> {
    match std::fs::read_to_string(root.join(".bazelignore")) {
        Ok(text) => Ok(text
            .lines()
            .map(|line| line.trim().trim_end_matches('/').to_owned())
            .filter(|line| !line.is_empty() && !line.starts_with('#'))
            .collect()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Vec::new()),
        Err(e) => Err(format!("reading .bazelignore: {e}")),
    }
}

/// The Bazel package directory (`""` for the root) that owns the root-relative `file`, and the file's path inside it:
/// the nearest member or, when no member encloses it, the nearest directory above with a BUILD file; the root package
/// when none has one. A file under an ignored directory, or in a package the generator does not write, is an error.
fn owning_package(
    root: &Path,
    members: &[String],
    ignored: &[String],
    file: &str,
) -> Result<(String, String), String> {
    if let Some(entry) = ignored
        .iter()
        .find(|e| file == e.as_str() || file.starts_with(&format!("{e}/")))
    {
        return Err(format!(
            "`#[path]` names {file}, under the `.bazelignore` entry `{entry}`, so Bazel cannot see it: narrow `.bazelignore` (list the other subdirectories of `{entry}` instead of `{entry}`)"
        ));
    }
    let mut dir = file.rsplit_once('/').map_or("", |(d, _)| d).to_owned();
    loop {
        if members.contains(&dir) {
            break;
        }
        if !dir.is_empty()
            && (root.join(&dir).join("BUILD.bazel").is_file()
                || root.join(&dir).join("BUILD").is_file())
        {
            return Err(format!(
                "`#[path]` names {file}, in the Bazel package `{dir}`, which is not a workspace member: the generator writes no BUILD file there"
            ));
        }
        match dir.rsplit_once('/') {
            Some((parent, _)) => dir = parent.to_owned(),
            None if dir.is_empty() => break,
            None => dir = String::new(),
        }
    }
    let rel = if dir.is_empty() {
        file.to_owned()
    } else {
        file[dir.len() + 1..].to_owned()
    };
    Ok((dir, rel))
}

/// Every `.rs` file under `dir` (package-relative, `/`-separated), in `out`.
fn rust_files(package: &Path, dir: &str, out: &mut Vec<String>) -> Result<(), String> {
    let entries = match std::fs::read_dir(package.join(dir)) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(format!("listing {dir}: {e}")),
    };
    for entry in entries {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = format!("{dir}/{name}");
        // Runfiles trees hold symlinks: follow them.
        let meta = std::fs::metadata(entry.path()).map_err(|e| format!("{path}: {e}"))?;
        if meta.is_dir() {
            rust_files(package, &path, out)?;
        } else if name.ends_with(".rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// The generated files that differ from what `read` returns for their path (a missing file differs), sorted.
pub fn stale(
    expected: &BTreeMap<String, String>,
    read: &dyn Fn(&str) -> Option<String>,
) -> Vec<String> {
    expected
        .iter()
        .filter(|(path, content)| read(path).as_deref() != Some(content.as_str()))
        .map(|(path, _)| path.clone())
        .collect()
}

/// The BUILD files on disk that the generator does not write: one left by a removed member, or a hand-added one, which
/// would cut its parent package's globs. The BUILD file of a `keep` directory is not one. Sorted.
pub fn extra_build_files(
    expected: &BTreeMap<String, String>,
    keep: &[String],
    on_disk: &[String],
) -> Vec<String> {
    let kept = |path: &String| {
        path.rsplit_once('/')
            .is_some_and(|(dir, _)| keep.iter().any(|k| k == dir))
    };
    let mut extra: Vec<String> = on_disk
        .iter()
        .filter(|path| !expected.contains_key(*path) && !kept(path))
        .cloned()
        .collect();
    extra.sort();
    extra
}

/// Every `BUILD.bazel` or `BUILD` file under `root` (root-relative, `/`-separated) that Bazel would read as a package:
/// the paths `.bazelignore` names, `.git`, every `target` directory next to a `Cargo.toml` (Cargo's output; a
/// `target` source directory is a package) and symlinked directories (the `bazel-*` output links) are skipped. A
/// directory that cannot be listed is an error naming it: skipping it could hide a BUILD file the generator should own.
pub fn build_files_on_disk(root: &Path) -> Result<Vec<String>, String> {
    let ignored: Vec<String> = match std::fs::read_to_string(root.join(".bazelignore")) {
        Ok(text) => text
            .lines()
            .map(|line| line.trim().trim_end_matches('/').to_owned())
            .filter(|line| !line.is_empty() && !line.starts_with('#'))
            .collect(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Vec::new(),
        Err(e) => return Err(format!("reading .bazelignore: {e}")),
    };
    let mut out = Vec::new();
    let mut dirs = vec![String::new()];
    while let Some(dir) = dirs.pop() {
        let entries =
            std::fs::read_dir(root.join(&dir)).map_err(|e| {
                let shown = if dir.is_empty() { "." } else { dir.as_str() };
                format!(
                    "cannot read directory `{shown}` ({e}): fix its permissions or list it in .bazelignore, since a BUILD file inside it could not be checked"
                )
            })?;
        for entry in entries {
            let entry = entry.map_err(|e| e.to_string())?;
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = if dir.is_empty() {
                name.clone()
            } else {
                format!("{dir}/{name}")
            };
            let kind = entry.file_type().map_err(|e| format!("{path}: {e}"))?;
            if kind.is_dir() {
                let cargo_output = name == "target" && root.join(&dir).join("Cargo.toml").is_file();
                if name != ".git" && !cargo_output && !ignored.contains(&path) {
                    dirs.push(path);
                }
            } else if (name == "BUILD.bazel" || name == "BUILD")
                && (kind.is_file() || std::fs::metadata(entry.path()).is_ok_and(|m| m.is_file()))
            {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The manifest files `MODULE.bazel.lock` records a digest of: the root's `Cargo.toml` and `Cargo.lock` and every
/// member's `Cargo.toml`.
pub fn locked_inputs(ws: &Workspace) -> Vec<String> {
    let mut paths = vec!["Cargo.lock".to_owned(), "Cargo.toml".to_owned()];
    paths.extend(ws.packages.iter().map(|p| format!("{}/Cargo.toml", p.dir)));
    paths
}

/// What is wrong with `MODULE.bazel.lock`'s record of the workspace manifests: a recorded digest that differs from the file
/// `read` returns, or a path in `required` with no record. Empty when the lock is current.
pub fn lock_problems(
    lock: &str,
    read: &dyn Fn(&str) -> Option<Vec<u8>>,
    required: &[String],
) -> Vec<String> {
    let mut recorded = BTreeMap::new();
    for line in lock.lines() {
        let Some(rest) = line
            .trim()
            .trim_start_matches('"')
            .strip_prefix("FILE:@@//")
        else {
            continue;
        };
        let rest = rest.trim_end_matches(',').trim_end_matches('"');
        if let Some((path, digest)) = rest.split_once(' ') {
            recorded.insert(path.to_owned(), digest.to_owned());
        }
    }
    let mut problems = Vec::new();
    for (path, digest) in &recorded {
        match read(path) {
            None => problems.push(format!("{path} is recorded but missing")),
            Some(bytes) if sha256::hex_digest(&bytes) != *digest => {
                problems.push(format!("{path} changed since the lock was written"))
            }
            Some(_) => {}
        }
    }
    for path in required {
        if !recorded.contains_key(path) {
            problems.push(format!("{path} is not recorded"));
        }
    }
    problems
}

/// One `[[package]]` of `Cargo.lock`.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
struct CargoPackage {
    name: String,
    version: String,
    /// `registry+...` or `git+...#<sha>`; none for a workspace member or path crate.
    source: Option<String>,
    /// The registry's sha256 of the crate.
    checksum: Option<String>,
    /// The `dependencies` entries: `name`, or `name version` (with ` (source)` after it for a git or alternative source)
    /// where the name alone is ambiguous.
    dependencies: Vec<String>,
}

impl CargoPackage {
    fn key(&self) -> String {
        format!("{} {}", self.name, self.version)
    }
}

/// The `[[package]]` tables of `Cargo.lock`. Any other table (`[metadata]`, `[[patch.unused]]`) closes the open package and
/// is not read: its own `name` and `version` lines belong to no package.
fn cargo_lock_entries(cargo_lock: &str) -> Vec<CargoPackage> {
    let mut found = Vec::new();
    let mut open: Option<CargoPackage> = None;
    let mut in_deps = false;
    let mut close = |open: &mut Option<CargoPackage>| {
        if let Some(package) = open.take()
            && !package.name.is_empty()
            && !package.version.is_empty()
        {
            found.push(package);
        }
    };
    for line in cargo_lock.lines() {
        if line.starts_with('[') && !in_deps {
            close(&mut open);
            if line.starts_with("[[package]]") {
                open = Some(CargoPackage::default());
            }
            continue;
        }
        let Some(package) = open.as_mut() else {
            continue;
        };
        if in_deps {
            if line.starts_with(']') {
                in_deps = false;
            } else {
                package.dependencies.push(
                    line.trim()
                        .trim_end_matches(',')
                        .trim_matches('"')
                        .to_owned(),
                );
            }
        } else if let Some(v) = line.strip_prefix("name = ") {
            package.name = v.trim_matches('"').to_owned();
        } else if let Some(v) = line.strip_prefix("version = ") {
            package.version = v.trim_matches('"').to_owned();
        } else if let Some(v) = line.strip_prefix("source = ") {
            package.source = Some(v.trim_matches('"').to_owned());
        } else if let Some(v) = line.strip_prefix("checksum = ") {
            package.checksum = Some(v.trim_matches('"').to_owned());
        } else if line.starts_with("dependencies = [") {
            in_deps = !line.trim_end().ends_with(']');
        }
    }
    close(&mut open);
    found
}

/// The `name version` of every package in `Cargo.lock`, whatever its source (registry, git or path).
pub fn cargo_lock_packages(cargo_lock: &str) -> Vec<String> {
    let mut found: Vec<String> = cargo_lock_entries(cargo_lock)
        .iter()
        .map(CargoPackage::key)
        .collect();
    found.sort();
    found.dedup();
    found
}

/// The `crate_features` of one crate of the crate lock, every platform together.
fn locked_features(krate: &json::Json) -> BTreeSet<String> {
    model::flat_list(
        krate
            .get("common_attrs")
            .and_then(|a| a.get("crate_features")),
    )
    .into_iter()
    .filter_map(json::Json::as_str)
    .map(str::to_owned)
    .collect()
}

/// What differs between a crate's `repository` in the crate lock and its `Cargo.lock` entries (those of the same
/// `name version`): a git source whose revision is not the one the lock fetches, or a registry checksum that is not the
/// archive's sha256. A crate with no `repository` record is not judged.
fn source_problem(
    package: &str,
    entries: &[&CargoPackage],
    repository: Option<&json::Json>,
) -> Option<String> {
    let repository = repository?;
    if let Some(git) = repository.get("Git") {
        let built = git
            .get("commitish")
            .and_then(|c| c.get("Rev"))
            .and_then(json::Json::as_str);
        let wanted: Vec<&str> = entries
            .iter()
            .filter_map(|p| p.source.as_deref()?.strip_prefix("git+")?.split_once('#'))
            .map(|(_, rev)| rev)
            .collect();
        if built.is_some_and(|rev| wanted.contains(&rev)) {
            return None;
        }
        let has = if wanted.is_empty() {
            "no git source".to_owned()
        } else {
            wanted.join(" or ")
        };
        return Some(format!(
            "{package} is built from git revision {} in the crate lock but Cargo.lock has {has}",
            built.unwrap_or("(none)"),
        ));
    }
    if let Some(http) = repository.get("Http") {
        let built = http.get("sha256").and_then(json::Json::as_str);
        let wanted: Vec<&str> = entries
            .iter()
            .filter_map(|p| p.checksum.as_deref())
            .collect();
        if built.is_some_and(|sum| wanted.contains(&sum)) {
            return None;
        }
        let has = if wanted.is_empty() {
            "no registry checksum".to_owned()
        } else {
            wanted.join(" or ")
        };
        return Some(format!(
            "{package} has sha256 {} in the crate lock but Cargo.lock has {has}",
            built.unwrap_or("(none)"),
        ));
    }
    None
}

/// What is wrong with crate_universe's own lock (`lockfile =` of `crate.from_cargo`, `cargo-bazel-lock.json`) next to
/// `Cargo.lock` and the members' manifests. The lock is a pruned view of `Cargo.lock`: crate_universe leaves out the
/// crates of platforms it was not pinned for and the crates only behind features nothing enables, so a package of
/// `Cargo.lock` missing from it is no sign of staleness. It is stale when
/// - a crate of the lock is not in `Cargo.lock` at that version (bumped or removed), or
/// - a dependency a member declares (normal, build or dev) that is not optional or that the member's `default` feature
///   turns on, and that is active on one of the hub's `supported_platform_triples` (read from `module`, the text of
///   MODULE.bazel, for the hub whose `lockfile` is `hub_lock`) has no crate in the lock at the exact version the member
///   resolves to in `Cargo.lock` (a new direct dependency, or one that moved to another version, also when the old
///   version stays in the graph for another crate), or
/// - the members' `name version` differ from the lock's `workspace_members`, in either direction.
///
/// A crate reached only through those dependencies is not demanded: its presence follows from the lock's own edges, and a
/// bump of it shows as the first kind. No readable `supported_platform_triples` fails closed when a member has a cfg-gated dependency. Without a fresh lock
/// `MODULE.bazel.lock` records none of the manifests and crate_universe's digest does not cover `Cargo.lock`, so a
/// `cargo update` without a repin would otherwise build the old versions without a word. Empty when they agree.
pub fn crate_lock_problems(
    cargo_lock: &str,
    crate_lock: &str,
    ws: &model::Workspace,
    module: &str,
    hub_lock: &str,
) -> Result<Vec<String>, String> {
    let members = ws.packages.as_slice();
    let lock = json::parse(crate_lock)?;
    let keys = |field: &str| -> Result<Vec<String>, String> {
        let object = lock
            .get(field)
            .and_then(json::Json::as_object)
            .ok_or_else(|| format!("the crate lock has no `{field}` object"))?;
        Ok(object.keys().cloned().collect())
    };
    let member_keys = keys("workspace_members")?;
    let locked: Vec<String> = keys("crates")?
        .into_iter()
        .filter(|key| !member_keys.contains(key))
        .collect();
    let cargo_entries = cargo_lock_entries(cargo_lock);
    let cargo_packages: Vec<String> = cargo_lock_packages(cargo_lock)
        .into_iter()
        .filter(|key| !member_keys.contains(key))
        .collect();
    // The platforms are the hub's `supported_platform_triples` in MODULE.bazel: the lock's `conditions` hold only the
    // triples some crate's `select` names, so a platform no crate selects on would be missing from them.
    let gated = members
        .iter()
        .flat_map(|m| &m.deps)
        .any(|d| matches!(d.applies, cfg::Applies::On(_)));
    let triples = if gated {
        model::hub_platform_triples(module, hub_lock)?
    } else {
        Vec::new()
    };
    if let Some(triple) = triples.iter().find(|t| cfg::Os::of_triple(t).is_none()) {
        return Err(format!(
            "the hub's `supported_platform_triples` in MODULE.bazel names {triple}, which the generator cannot evaluate a cfg-gated dependency for (only Linux, Windows and Android; a member has one): remove it from the list or gate the dependency differently"
        ));
    }
    let active = |applies: &cfg::Applies| match applies {
        cfg::Applies::Always => true,
        cfg::Applies::On(oses) => triples
            .iter()
            .any(|t| cfg::Os::of_triple(t).is_some_and(|os| oses.contains(&os))),
    };
    let mut problems = Vec::new();
    for package in locked.iter().filter(|p| !cargo_packages.contains(p)) {
        problems.push(format!(
            "{package} is in the crate lock but not in Cargo.lock"
        ));
    }
    let crates = lock.get("crates").and_then(json::Json::as_object);
    for package in locked.iter().filter(|p| cargo_packages.contains(p)) {
        let Some(krate) = crates.and_then(|c| c.get(package)) else {
            continue;
        };
        let entries: Vec<&CargoPackage> = cargo_entries
            .iter()
            .filter(|p| p.key() == *package)
            .collect();
        if let Some(problem) = source_problem(package, &entries, krate.get("repository")) {
            problems.push(problem);
        }
    }
    let member_names: Vec<&str> = members.iter().map(|m| m.name.as_str()).collect();
    let ours: Vec<String> = members
        .iter()
        .map(|m| format!("{} {}", m.name, m.version))
        .collect();
    for key in ours.iter().filter(|k| !member_keys.contains(k)) {
        problems.push(format!(
            "{key} is a workspace member but not in the crate lock's workspace_members"
        ));
    }
    for key in member_keys.iter().filter(|k| !ours.contains(k)) {
        problems.push(format!(
            "{key} is in the crate lock's workspace_members but is no workspace member"
        ));
    }
    let resolved: BTreeMap<String, &[String]> = cargo_entries
        .iter()
        .map(|p| (p.key(), p.dependencies.as_slice()))
        .collect();
    // The testing world with dev-dependencies: a superset of the production world, and the hub serves both. The device
    // world is not demanded: a device feature is opt-in and the hub is not pinned with it.
    let all_members: Vec<&str> = member_names.clone();
    let resolved_features = worlds::resolve(ws, &all_members, &|_| Vec::new(), true)?;
    // The features the active edges request, by exact `name version`, each with the first member that asks.
    let mut demanded: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for (member, key) in members.iter().zip(&ours) {
        let entries = resolved.get(key).copied().unwrap_or_default();
        for dep in &member.deps {
            let turned_on = resolved_features
                .optional
                .get(&member.name)
                .is_some_and(|o| o.contains(dep.key()));
            if dep.member.is_some()
                || (dep.optional && !turned_on)
                || member_names.contains(&dep.name.as_str())
                || !active(&dep.applies)
            {
                continue;
            }
            // The version is checked once per dependency; the features of every declaration (normal, build, dev).
            let first = seen.insert((key.clone(), dep.name.clone()));
            // The entries of the member's own `dependencies`: `name` alone names the one version Cargo.lock has.
            let mut wanted = Vec::new();
            for entry in entries {
                let mut parts = entry.split(' ');
                if parts.next() != Some(dep.name.as_str()) {
                    continue;
                }
                match parts.next() {
                    Some(version) => wanted.push(format!("{} {version}", dep.name)),
                    None => wanted.extend(
                        cargo_packages
                            .iter()
                            .filter(|p| p.starts_with(&format!("{} ", dep.name)))
                            .cloned(),
                    ),
                }
            }
            if wanted.is_empty() && first {
                problems.push(format!(
                    "{} is a dependency of workspace member {} but not in Cargo.lock",
                    dep.name, member.name
                ));
            }
            let mut unique = BTreeSet::new();
            wanted.retain(|p| unique.insert(p.clone()));
            for package in &wanted {
                if !locked.contains(package) {
                    if first {
                        problems.push(format!(
                            "{package} is a dependency of workspace member {} but not in the crate lock",
                            member.name
                        ));
                    }
                    continue;
                }
                // Cargo unifies the features of every active edge onto the one version it resolves the edge to.
                let asked = demanded.entry(package.clone()).or_default();
                for feature in &dep.features {
                    asked
                        .entry(feature.clone())
                        .or_insert_with(|| member.name.clone());
                }
            }
        }
    }
    for (package, asked) in &demanded {
        let have = crates
            .and_then(|c| c.get(package))
            .map(locked_features)
            .unwrap_or_default();
        for (feature, member) in asked.iter().filter(|(f, _)| !have.contains(*f)) {
            problems.push(format!(
                "{package} is built without the feature `{feature}` that workspace member {member} turns on in it"
            ));
        }
    }
    Ok(problems)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_glob_matches_by_segment() {
        for (pattern, path) in [
            ("**/a.bin", "a.bin"),
            ("**/a.bin", "x/y/a.bin"),
            ("x/**/a.bin", "x/a.bin"),
            ("x/**/a.bin", "x/y/z/a.bin"),
            ("x/**", "x/y/a.bin"),
            ("x/*.bin", "x/a.bin"),
            ("x/a?.bin", "x/ab.bin"),
            ("x/**/*.b?n", "x/y/a.bin"),
        ] {
            assert!(glob_matches(pattern, path), "{pattern} vs {path}");
        }
        for (pattern, path) in [
            ("x/*.bin", "x/y/a.bin"),
            ("x/a?.bin", "x/a.bin"),
            ("x/a?.bin", "x/a/.bin"),
            ("x/**/a.bin", "y/x/a.bin"),
            ("*.bin", "a.txt"),
            ("x/a.bin", "x/a.bin.txt"),
        ] {
            assert!(!glob_matches(pattern, path), "{pattern} vs {path}");
        }
    }

    #[test]
    fn a_changed_or_missing_file_is_stale() {
        let expected: BTreeMap<String, String> = [
            ("a/BUILD.bazel", "x\n"),
            ("BUILD.bazel", "y\n"),
            ("b/BUILD.bazel", "z\n"),
        ]
        .into_iter()
        .map(|(p, c)| (p.to_owned(), c.to_owned()))
        .collect();
        let on_disk = |path: &str| match path {
            "a/BUILD.bazel" => Some("x\n".to_owned()),
            "BUILD.bazel" => Some("y changed\n".to_owned()),
            _ => None,
        };
        assert_eq!(stale(&expected, &on_disk), ["BUILD.bazel", "b/BUILD.bazel"]);
        assert!(stale(&expected, &|p| expected.get(p).cloned()).is_empty());
    }

    #[test]
    fn a_build_file_the_generator_does_not_write_is_extra() {
        let expected: BTreeMap<String, String> = [("BUILD.bazel", ""), ("a/BUILD.bazel", "")]
            .into_iter()
            .map(|(p, c)| (p.to_owned(), c.to_owned()))
            .collect();
        let on_disk = [
            "BUILD.bazel".to_owned(),
            "removed/BUILD.bazel".to_owned(),
            "a/src/BUILD".to_owned(),
            "a/BUILD.bazel".to_owned(),
        ];
        assert_eq!(
            extra_build_files(&expected, &[], &on_disk),
            ["a/src/BUILD", "removed/BUILD.bazel"]
        );
    }

    #[test]
    fn the_lock_check_names_changed_and_unrecorded_manifests() {
        let digest = sha256::hex_digest(b"[package]\n");
        let lock = format!(
            "  \"FILE:@@//a/Cargo.toml {digest}\",\n  \"FILE:@@//b/Cargo.toml {digest}\"\n  \"FILE:@@rules_rust+//MODULE.bazel 00\"\n"
        );
        let files = |path: &str| match path {
            "a/Cargo.toml" => Some(b"[package]\n".to_vec()),
            "b/Cargo.toml" => Some(b"[package]\nname = \"b\"\n".to_vec()),
            _ => None,
        };
        let required = ["a/Cargo.toml".to_owned(), "c/Cargo.toml".to_owned()];
        assert_eq!(
            lock_problems(&lock, &files, &required),
            [
                "b/Cargo.toml changed since the lock was written",
                "c/Cargo.toml is not recorded"
            ]
        );
        assert!(
            lock_problems(&lock, &|_| Some(b"[package]\n".to_vec()), &required[..1]).is_empty()
        );
    }

    /// Cargo.lock: m the member, a and b registry crates, w a Windows-only crate, o an optional-feature crate, g from git.
    const CARGO_LOCK: &str = "version = 4\n\n[[package]]\nname = \"a\"\nversion = \"1.0.0\"\nsource = \"registry+x\"\n\n\
        [[package]]\nname = \"b\"\nversion = \"2.0.0\"\nsource = \"registry+x\"\n\n\
        [[package]]\nname = \"g\"\nversion = \"0.1.0\"\nsource = \"git+https://x#1\"\n\n\
        [[package]]\nname = \"m\"\nversion = \"0.1.0\"\ndependencies = [\n \"a\",\n \"b\",\n \"g\",\n \"o\",\n \"w\",\n]\n\n\
        [[package]]\nname = \"o\"\nversion = \"3.0.0\"\nsource = \"registry+x\"\n\n\
        [[package]]\nname = \"w\"\nversion = \"4.0.0\"\nsource = \"registry+x\"\n";

    fn crate_lock(crates: &str, conditions: &str) -> String {
        format!(
            r#"{{"crates":{{{crates}}},"workspace_members":{{"m 0.1.0":"m"}},"conditions":{{{conditions}}}}}"#
        )
    }

    /// A MODULE.bazel whose hub (`lockfile = "//:hub.json"`) lists `triples` in `supported_platform_triples`.
    fn module(triples: &[&str]) -> String {
        let list: Vec<String> = triples.iter().map(|t| format!("\"{t}\"")).collect();
        format!(
            "crate.from_cargo(\n    name = \"crates\",\n    lockfile = \"//:hub.json\",\n    supported_platform_triples = [{}],\n)\n",
            list.join(", ")
        )
    }

    /// `super::crate_lock_problems` for a hub listing Linux only.
    fn crate_lock_problems(
        cargo_lock: &str,
        crate_lock: &str,
        members: &[model::Package],
    ) -> Result<Vec<String>, String> {
        with_module(
            cargo_lock,
            crate_lock,
            members,
            &module(&["x86_64-unknown-linux-gnu"]),
        )
    }

    fn with_module(
        cargo_lock: &str,
        crate_lock: &str,
        members: &[model::Package],
        module: &str,
    ) -> Result<Vec<String>, String> {
        let ws = model::Workspace {
            packages: members.to_vec(),
            config: config::Config::default(),
            config_file: None,
            exports: BTreeMap::new(),
            locked: None,
            git_repositories: BTreeMap::new(),
            resolved: Default::default(),
            lock_graph: Vec::new(),
            oses: cfg::Os::DEFAULT.to_vec(),
        };
        super::crate_lock_problems(cargo_lock, crate_lock, &ws, module, "hub.json")
    }

    const LINUX: &str = r#""x86_64-unknown-linux-gnu":["x86_64-unknown-linux-gnu"]"#;

    fn dep(name: &str, kind: model::DepKind, applies: cfg::Applies, optional: bool) -> model::Dep {
        model::Dep {
            name: name.to_owned(),
            rename: None,
            kind,
            applies,
            optional,
            default_features: true,
            features: Vec::new(),
            member: None,
            source: None,
        }
    }

    fn member(deps: Vec<model::Dep>) -> Vec<model::Package> {
        vec![model::Package {
            name: "m".to_owned(),
            version: "0.1.0".to_owned(),
            deps,
            ..Default::default()
        }]
    }

    fn members() -> Vec<model::Package> {
        use cfg::Applies::{Always, On};
        use model::DepKind::{Build, Dev, Normal};
        member(vec![
            dep("a", Normal, Always, false),
            dep("b", Dev, Always, false),
            dep("g", Build, Always, false),
            // Windows-only and optional: not in a Linux hub's lock, and not demanded.
            dep("w", Normal, On(vec![cfg::Os::Windows]), false),
            dep("o", Normal, Always, true),
        ])
    }

    const PRUNED: &str = r#""a 1.0.0":{},"b 2.0.0":{},"g 0.1.0":{},"m 0.1.0":{}"#;

    #[test]
    fn a_fresh_pruned_lock_passes() {
        // Cargo.lock has w (Windows only) and o (optional feature) that the Linux hub's lock leaves out.
        let lock = crate_lock(PRUNED, LINUX);
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &lock, &members()).unwrap(),
            Vec::<String>::new()
        );
    }

    /// A Cargo.lock with a registry crate `r` (checksum `aa`), a git crate `g` at revision `1111`, and a trailing
    /// `[[patch.unused]]` table, which has a `name` and a `version` of its own.
    const SOURCED_LOCK: &str = "version = 4\n\n[[package]]\nname = \"g\"\nversion = \"0.1.0\"\nsource = \"git+https://x/g?rev=main#1111\"\n\n\
        [[package]]\nname = \"m\"\nversion = \"0.1.0\"\ndependencies = [\n \"g\",\n \"r\",\n]\n\n\
        [[package]]\nname = \"r\"\nversion = \"1.0.0\"\nsource = \"registry+x\"\nchecksum = \"aa\"\n\n\
        [[patch.unused]]\nname = \"unused\"\nversion = \"9.9.9\"\nsource = \"registry+x\"\n";

    fn sourced_lock(git_rev: &str, sha256: &str) -> String {
        crate_lock(
            &format!(
                r#""g 0.1.0":{{"repository":{{"Git":{{"remote":"https://x/g","commitish":{{"Rev":"{git_rev}"}}}}}}}},"r 1.0.0":{{"repository":{{"Http":{{"url":"u","sha256":"{sha256}"}}}}}},"m 0.1.0":{{}}"#
            ),
            LINUX,
        )
    }

    fn sourced_members() -> Vec<model::Package> {
        use model::DepKind::Normal;
        member(vec![
            dep("g", Normal, cfg::Applies::Always, false),
            dep("r", Normal, cfg::Applies::Always, false),
        ])
    }

    #[test]
    fn a_git_dependency_moved_to_another_revision_is_stale() {
        assert_eq!(
            crate_lock_problems(
                SOURCED_LOCK,
                &sourced_lock("1111", "aa"),
                &sourced_members()
            )
            .unwrap(),
            Vec::<String>::new()
        );
        let moved = SOURCED_LOCK.replace("#1111", "#2222");
        let problems =
            crate_lock_problems(&moved, &sourced_lock("1111", "aa"), &sourced_members()).unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("g 0.1.0")
                && problems[0].contains("1111")
                && problems[0].contains("2222"),
            "{problems:?}"
        );
    }

    #[test]
    fn a_registry_crate_with_another_checksum_is_stale() {
        let problems = crate_lock_problems(
            SOURCED_LOCK,
            &sourced_lock("1111", "bb"),
            &sourced_members(),
        )
        .unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("r 1.0.0")
                && problems[0].contains("bb")
                && problems[0].contains("aa"),
            "{problems:?}"
        );
    }

    #[test]
    fn a_table_after_the_packages_does_not_overwrite_the_last_package() {
        // `[[patch.unused]]` closes `r`; its own name and version are no package, and `r` keeps its own.
        assert_eq!(
            cargo_lock_packages(SOURCED_LOCK),
            ["g 0.1.0", "m 0.1.0", "r 1.0.0"]
        );
        let metadata =
            format!("{SOURCED_LOCK}\n[metadata]\nname = \"meta\"\nversion = \"0.0.1\"\n");
        assert_eq!(
            cargo_lock_packages(&metadata),
            ["g 0.1.0", "m 0.1.0", "r 1.0.0"]
        );
        // So a freshly repinned lock is not reported as holding a crate Cargo.lock lacks.
        assert_eq!(
            crate_lock_problems(
                SOURCED_LOCK,
                &sourced_lock("1111", "aa"),
                &sourced_members()
            )
            .unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_feature_a_member_turns_on_that_the_lock_does_not_have_is_stale() {
        let mut packages = members();
        packages[0].deps[0].features = vec!["gpu-accel".to_owned()];
        let behind = crate_lock(PRUNED, LINUX);
        let problems = crate_lock_problems(CARGO_LOCK, &behind, &packages).unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("a 1.0.0") && problems[0].contains("gpu-accel"),
            "{problems:?}"
        );
        // Repinned: the feature is among the crate's resolved features, in `common` or a platform's `selects`.
        let common = behind.replace(
            r#""a 1.0.0":{}"#,
            r#""a 1.0.0":{"common_attrs":{"crate_features":{"common":["gpu-accel"],"selects":{}}}}"#,
        );
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &common, &packages).unwrap(),
            Vec::<String>::new()
        );
        let selected = behind.replace(
            r#""a 1.0.0":{}"#,
            r#""a 1.0.0":{"common_attrs":{"crate_features":{"common":[],"selects":{"x86_64-unknown-linux-gnu":["gpu-accel"]}}}}"#,
        );
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &selected, &packages).unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_crate_that_switched_between_registry_and_git_is_stale() {
        // Cargo.lock has `r` from git, the lock still fetches the archive; and the reverse for `g`.
        let to_git = SOURCED_LOCK.replace(
            "source = \"registry+x\"\nchecksum = \"aa\"",
            "source = \"git+https://x/r#3333\"",
        );
        let problems =
            crate_lock_problems(&to_git, &sourced_lock("1111", "aa"), &sourced_members()).unwrap();
        assert!(
            problems.len() == 1
                && problems[0].contains("r 1.0.0")
                && problems[0].contains("sha256"),
            "{problems:?}"
        );
        let to_registry = SOURCED_LOCK.replace(
            "source = \"git+https://x/g?rev=main#1111\"",
            "source = \"registry+x\"\nchecksum = \"cc\"",
        );
        let problems = crate_lock_problems(
            &to_registry,
            &sourced_lock("1111", "aa"),
            &sourced_members(),
        )
        .unwrap();
        assert!(
            problems.len() == 1 && problems[0].contains("g 0.1.0") && problems[0].contains("git"),
            "{problems:?}"
        );
    }

    #[test]
    fn an_alternate_registry_checksum_is_compared_too() {
        let sparse = SOURCED_LOCK.replace("registry+x", "sparse+https://alt/index/");
        assert!(
            crate_lock_problems(&sparse, &sourced_lock("1111", "aa"), &sourced_members())
                .unwrap()
                .is_empty()
        );
        let problems =
            crate_lock_problems(&sparse, &sourced_lock("1111", "bb"), &sourced_members()).unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
    }

    #[test]
    fn a_dev_dependency_feature_is_checked_when_the_normal_declaration_has_none() {
        use model::DepKind::{Dev, Normal};
        let mut dev = dep("a", Dev, cfg::Applies::Always, false);
        dev.features = vec!["macros".to_owned()];
        let packages = member(vec![dep("a", Normal, cfg::Applies::Always, false), dev]);
        let problems =
            crate_lock_problems(CARGO_LOCK, &crate_lock(PRUNED, LINUX), &packages).unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].contains("macros"), "{problems:?}");
    }

    #[test]
    fn a_windows_dependency_is_demanded_for_a_hub_windows_triple_the_lock_does_not_name() {
        // The lock's conditions name only Linux (no crate selects on Windows); the hub lists both.
        let lock = crate_lock(PRUNED, LINUX);
        let both = module(&["x86_64-unknown-linux-gnu", "x86_64-pc-windows-msvc"]);
        assert_eq!(
            with_module(CARGO_LOCK, &lock, &members(), &both).unwrap(),
            ["w 4.0.0 is a dependency of workspace member m but not in the crate lock"]
        );
    }

    #[test]
    fn a_windows_dependency_is_demanded_when_the_lock_has_a_windows_triple() {
        let both = format!(r#"{LINUX},"x86_64-pc-windows-msvc":["x86_64-pc-windows-msvc"]"#);
        let lock = crate_lock(PRUNED, &both);
        let hub = module(&["x86_64-unknown-linux-gnu", "x86_64-pc-windows-msvc"]);
        assert_eq!(
            with_module(CARGO_LOCK, &lock, &members(), &hub).unwrap(),
            ["w 4.0.0 is a dependency of workspace member m but not in the crate lock"]
        );
    }

    #[test]
    fn an_android_triple_is_accepted_and_demands_the_unix_dependencies_of_its_os() {
        // A Windows-only dependency is not demanded of a hub listing Linux and Android; an Android-only one is.
        let hub = module(&["x86_64-unknown-linux-gnu", "aarch64-linux-android"]);
        let lock = crate_lock(PRUNED, LINUX);
        assert_eq!(
            with_module(CARGO_LOCK, &lock, &members(), &hub).unwrap(),
            Vec::<String>::new()
        );
        let mut packages = members();
        packages[0].deps.push(dep(
            "w",
            model::DepKind::Normal,
            cfg::Applies::On(vec![cfg::Os::Android]),
            false,
        ));
        assert_eq!(
            with_module(CARGO_LOCK, &lock, &packages, &hub).unwrap(),
            ["w 4.0.0 is a dependency of workspace member m but not in the crate lock"]
        );
    }

    /// Two members: `a`, whose feature `fast` turns on its optional dependency `o`, and `b`, whose `request` dependency on
    /// `a` asks for `fast`. The crate lock has neither `o` nor any feature of it. Returns Cargo.lock, the crate lock and the members.
    fn feature_workspace(request: model::DepKind) -> (String, String, Vec<model::Package>) {
        let mut optional = dep("o", model::DepKind::Normal, cfg::Applies::Always, true);
        optional.features = Vec::new();
        let a = model::Package {
            name: "a".to_owned(),
            version: "0.1.0".to_owned(),
            deps: vec![optional],
            features: [("fast".to_owned(), vec!["dep:o".to_owned()])].into(),
            ..Default::default()
        };
        let mut edge = dep("a", request, cfg::Applies::Always, false);
        edge.member = Some("a".to_owned());
        edge.features = vec!["fast".to_owned()];
        let b = model::Package {
            name: "b".to_owned(),
            version: "0.1.0".to_owned(),
            deps: vec![edge],
            ..Default::default()
        };
        let cargo_lock = "version = 4\n\n[[package]]\nname = \"a\"\nversion = \"0.1.0\"\ndependencies = [\n \"o\",\n]\n\n\
            [[package]]\nname = \"b\"\nversion = \"0.1.0\"\ndependencies = [\n \"a\",\n]\n\n\
            [[package]]\nname = \"o\"\nversion = \"3.0.0\"\nsource = \"registry+x\"\n";
        let crate_lock = r#"{"crates":{"a 0.1.0":{},"b 0.1.0":{}},"workspace_members":{"a 0.1.0":"a","b 0.1.0":"b"},"conditions":{"x86_64-unknown-linux-gnu":["x86_64-unknown-linux-gnu"]}}"#;
        (cargo_lock.to_owned(), crate_lock.to_owned(), vec![a, b])
    }

    #[test]
    fn an_optional_dependency_another_member_turns_on_through_a_feature_is_demanded() {
        let (cargo_lock, lock, packages) = feature_workspace(model::DepKind::Normal);
        let problems = crate_lock_problems(&cargo_lock, &lock, &packages).unwrap();
        assert_eq!(
            problems,
            ["o 3.0.0 is a dependency of workspace member a but not in the crate lock"]
        );
        // Without the request nothing turns `o` on, and the pruned lock is fresh.
        let mut idle = packages.clone();
        idle[1].deps[0].features.clear();
        assert_eq!(
            crate_lock_problems(&cargo_lock, &lock, &idle).unwrap(),
            Vec::<String>::new()
        );
        // Repinned: `o` is in the lock.
        let repinned = lock.replace(r#""a 0.1.0":{}"#, r#""a 0.1.0":{},"o 3.0.0":{}"#);
        assert_eq!(
            crate_lock_problems(&cargo_lock, &repinned, &packages).unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_feature_only_a_dev_dependency_of_another_member_requests_is_demanded() {
        // The hub serves the test builds too, so the testing world's requests count.
        let (cargo_lock, lock, packages) = feature_workspace(model::DepKind::Dev);
        let problems = crate_lock_problems(&cargo_lock, &lock, &packages).unwrap();
        assert_eq!(
            problems,
            ["o 3.0.0 is a dependency of workspace member a but not in the crate lock"]
        );
    }

    #[test]
    fn an_optional_dependency_the_default_feature_turns_on_is_demanded() {
        let lock = crate_lock(PRUNED, LINUX);
        let mut packages = members();
        packages[0]
            .features
            .insert("default".to_owned(), vec!["extra".to_owned()]);
        packages[0]
            .features
            .insert("extra".to_owned(), vec!["dep:o".to_owned()]);
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &lock, &packages).unwrap(),
            ["o 3.0.0 is a dependency of workspace member m but not in the crate lock"]
        );
        // Off by default: not demanded.
        packages[0]
            .features
            .insert("default".to_owned(), Vec::new());
        assert!(
            crate_lock_problems(CARGO_LOCK, &lock, &packages)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn a_triple_naming_an_unmodelled_os_is_refused() {
        let lock = crate_lock(PRUNED, LINUX);
        let apple = module(&["aarch64-apple-darwin"]);
        let error = with_module(CARGO_LOCK, &lock, &members(), &apple).unwrap_err();
        assert!(error.contains("aarch64-apple-darwin"), "{error}");
    }

    #[test]
    fn one_crate_from_two_sources_at_one_version_is_reported_once() {
        let cargo_lock = "[[package]]\nname = \"g\"\nversion = \"0.1.0\"\nsource = \"git+https://x/g#1111\"\n\n\
            [[package]]\nname = \"g\"\nversion = \"0.1.0\"\nsource = \"registry+x\"\n\n\
            [[package]]\nname = \"m\"\nversion = \"0.1.0\"\ndependencies = [\n \"g 0.1.0 (git+https://x/g#1111)\",\n \"g 0.1.0 (registry+x)\",\n]\n";
        let packages = member(vec![dep(
            "g",
            model::DepKind::Normal,
            cfg::Applies::Always,
            false,
        )]);
        let problems =
            crate_lock_problems(cargo_lock, &crate_lock(r#""m 0.1.0":{}"#, LINUX), &packages)
                .unwrap();
        assert_eq!(
            problems,
            ["g 0.1.0 is a dependency of workspace member m but not in the crate lock"]
        );
    }

    #[test]
    fn a_bumped_or_removed_crate_is_stale() {
        let bumped = crate_lock(&PRUNED.replace("a 1.0.0", "a 0.9.0"), LINUX);
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &bumped, &members()).unwrap(),
            [
                "a 0.9.0 is in the crate lock but not in Cargo.lock",
                "a 1.0.0 is a dependency of workspace member m but not in the crate lock"
            ]
        );
        // A crate the lock keeps that Cargo.lock dropped.
        let removed = crate_lock(&format!(r#"{PRUNED},"x 1.0.0":{{}}"#), LINUX);
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &removed, &members()).unwrap(),
            ["x 1.0.0 is in the crate lock but not in Cargo.lock"]
        );
        // A transitive crate bumped in Cargo.lock only: the lock's old version is no longer in it.
        let transitive = crate_lock(&format!(r#"{PRUNED},"t 1.0.0":{{}}"#), LINUX);
        let cargo_lock = format!(
            "{CARGO_LOCK}\n[[package]]\nname = \"t\"\nversion = \"1.1.0\"\nsource = \"registry+x\"\n"
        );
        assert_eq!(
            crate_lock_problems(&cargo_lock, &transitive, &members()).unwrap(),
            ["t 1.0.0 is in the crate lock but not in Cargo.lock"]
        );
    }

    #[test]
    fn a_new_direct_dependency_is_stale() {
        use cfg::Applies::Always;
        let mut packages = members();
        // A direct dependency Cargo.lock has (the repin of Cargo.lock was done) that the crate lock lacks.
        packages[0]
            .deps
            .push(dep("o", model::DepKind::Normal, Always, false));
        let lock = crate_lock(PRUNED, LINUX);
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &lock, &packages).unwrap(),
            ["o 3.0.0 is a dependency of workspace member m but not in the crate lock"]
        );
        // One Cargo.lock does not have yet.
        packages[0]
            .deps
            .push(dep("n", model::DepKind::Normal, Always, false));
        let problems = crate_lock_problems(CARGO_LOCK, &lock, &packages).unwrap();
        assert!(
            problems.contains(
                &"n is a dependency of workspace member m but not in Cargo.lock".to_owned()
            )
        );
    }

    #[test]
    fn a_dependency_bumped_to_a_new_major_is_stale_while_the_old_one_stays_in_the_graph() {
        // Another crate still needs a 1.0.0, so both versions are in Cargo.lock; m now resolves to 2.0.0.
        let cargo_lock = CARGO_LOCK.replace("\"a\",\n \"b\"", "\"a 2.0.0\",\n \"b\"")
            + "\n[[package]]\nname = \"a\"\nversion = \"2.0.0\"\nsource = \"registry+x\"\n";
        let lock = crate_lock(PRUNED, LINUX);
        assert_eq!(
            crate_lock_problems(&cargo_lock, &lock, &members()).unwrap(),
            ["a 2.0.0 is a dependency of workspace member m but not in the crate lock"]
        );
        let repinned = crate_lock(&format!(r#"{PRUNED},"a 2.0.0":{{}}"#), LINUX);
        assert!(
            crate_lock_problems(&cargo_lock, &repinned, &members())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn an_added_or_bumped_member_is_stale() {
        let lock = crate_lock(PRUNED, LINUX);
        let mut packages = members();
        packages[0].version = "0.2.0".to_owned();
        let bumped = CARGO_LOCK.replace(
            "name = \"m\"\nversion = \"0.1.0\"",
            "name = \"m\"\nversion = \"0.2.0\"",
        );
        assert_eq!(
            crate_lock_problems(&bumped, &lock, &packages).unwrap(),
            [
                "m 0.2.0 is a workspace member but not in the crate lock's workspace_members",
                "m 0.1.0 is in the crate lock's workspace_members but is no workspace member"
            ]
        );
        packages[0].version = "0.1.0".to_owned();
        packages.push(model::Package {
            name: "n".to_owned(),
            version: "0.1.0".to_owned(),
            ..Default::default()
        });
        assert_eq!(
            crate_lock_problems(CARGO_LOCK, &lock, &packages).unwrap(),
            ["n 0.1.0 is a workspace member but not in the crate lock's workspace_members"]
        );
    }

    #[test]
    fn a_hub_triple_the_generator_cannot_evaluate_is_an_error_when_a_dependency_is_cfg_gated() {
        let lock = crate_lock(PRUNED, LINUX);
        let apple = module(&["x86_64-unknown-linux-gnu", "aarch64-apple-darwin"]);
        let error = with_module(CARGO_LOCK, &lock, &members(), &apple).unwrap_err();
        assert!(
            error.contains("aarch64-apple-darwin") && error.contains("MODULE.bazel"),
            "{error}"
        );
        let ungated = member(vec![dep(
            "a",
            model::DepKind::Normal,
            cfg::Applies::Always,
            false,
        )]);
        assert!(with_module(CARGO_LOCK, &lock, &ungated, &apple).is_ok());
    }

    #[test]
    fn a_hub_without_a_readable_platform_list_fails_only_when_a_dependency_is_cfg_gated() {
        let lock = crate_lock(PRUNED, LINUX);
        let none = "crate.from_cargo(name = \"crates\", lockfile = \"//:hub.json\")\n";
        let computed =
            "crate.from_cargo(lockfile = \"//:hub.json\", supported_platform_triples = TRIPLES)\n";
        let other_hub = module(&["x86_64-unknown-linux-gnu"]).replace("hub.json", "other.json");
        // `members()` has a Windows-only dependency: the platforms are needed, whatever the lock names.
        for text in [none, computed, other_hub.as_str(), ""] {
            let error = with_module(CARGO_LOCK, &lock, &members(), text).unwrap_err();
            assert!(error.contains("MODULE.bazel"), "{error}");
        }
        let ungated = member(vec![
            dep("a", model::DepKind::Normal, cfg::Applies::Always, false),
            dep("b", model::DepKind::Dev, cfg::Applies::Always, false),
            dep("g", model::DepKind::Build, cfg::Applies::Always, false),
        ]);
        assert!(
            with_module(CARGO_LOCK, &lock, &ungated, none)
                .unwrap()
                .is_empty()
        );
        assert!(with_module(CARGO_LOCK, "{}", &ungated, none).is_err());
    }

    #[test]
    fn features_two_members_request_of_one_version_are_unified_and_demanded() {
        let (cargo_lock, lock, mut packages) = feature_workspace(model::DepKind::Normal);
        let mut ask = dep("o", model::DepKind::Normal, cfg::Applies::Always, false);
        ask.features = vec!["wide".to_owned()];
        packages.push(model::Package {
            name: "c".to_owned(),
            version: "0.1.0".to_owned(),
            deps: vec![ask],
            ..Default::default()
        });
        let cargo_lock = format!(
            "{cargo_lock}\n[[package]]\nname = \"c\"\nversion = \"0.1.0\"\ndependencies = [\n \"o\",\n]\n"
        );
        let lock = lock
            .replace(
                r#""b 0.1.0":{}"#,
                r#""b 0.1.0":{},"c 0.1.0":{},"o 3.0.0":{}"#,
            )
            .replace(r#""b 0.1.0":"b""#, r#""b 0.1.0":"b","c 0.1.0":"c""#);
        let problems = crate_lock_problems(&cargo_lock, &lock, &packages).unwrap();
        assert_eq!(
            problems,
            ["o 3.0.0 is built without the feature `wide` that workspace member c turns on in it"]
        );
    }

    #[test]
    fn a_windows_only_edge_feature_is_not_demanded_of_a_linux_hub() {
        use cfg::Applies::{Always, On};
        let mut win = dep(
            "a",
            model::DepKind::Normal,
            On(vec![cfg::Os::Windows]),
            false,
        );
        win.features = vec!["win".to_owned()];
        let packages = member(vec![dep("a", model::DepKind::Normal, Always, false), win]);
        let cargo_lock = "version = 4\n\n[[package]]\nname = \"a\"\nversion = \"1.0.0\"\nsource = \"registry+x\"\n\n\
            [[package]]\nname = \"m\"\nversion = \"0.1.0\"\ndependencies = [\n \"a\",\n]\n";
        let lock = crate_lock(r#""a 1.0.0":{},"m 0.1.0":{}"#, LINUX);
        assert_eq!(
            crate_lock_problems(cargo_lock, &lock, &packages).unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_feature_of_one_version_is_not_demanded_of_another() {
        let mut one = dep("x", model::DepKind::Normal, cfg::Applies::Always, false);
        one.features = vec!["f".to_owned()];
        let p = model::Package {
            name: "p".to_owned(),
            version: "0.1.0".to_owned(),
            deps: vec![one],
            ..Default::default()
        };
        let q = model::Package {
            name: "q".to_owned(),
            version: "0.1.0".to_owned(),
            deps: vec![dep(
                "x",
                model::DepKind::Normal,
                cfg::Applies::Always,
                false,
            )],
            ..Default::default()
        };
        let cargo_lock = "version = 4\n\n[[package]]\nname = \"p\"\nversion = \"0.1.0\"\ndependencies = [\n \"x 1.0.0\",\n]\n\n\
            [[package]]\nname = \"q\"\nversion = \"0.1.0\"\ndependencies = [\n \"x 2.0.0\",\n]\n\n\
            [[package]]\nname = \"x\"\nversion = \"1.0.0\"\nsource = \"registry+x\"\n\n\
            [[package]]\nname = \"x\"\nversion = \"2.0.0\"\nsource = \"registry+x\"\n";
        let lock = r#"{"crates":{"p 0.1.0":{},"q 0.1.0":{},"x 1.0.0":{"common_attrs":{"crate_features":{"common":["f"]}}},"x 2.0.0":{}},"workspace_members":{"p 0.1.0":"p","q 0.1.0":"q"},"conditions":{}}"#;
        assert_eq!(
            crate_lock_problems(cargo_lock, lock, &[p, q]).unwrap(),
            Vec::<String>::new()
        );
    }
}
