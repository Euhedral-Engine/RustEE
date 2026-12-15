//! The workspace as the generator sees it: every member's targets, dependencies, features, lints and Bazel settings, read
//! from `cargo metadata --no-deps` and from the members' `Cargo.toml` (`[lints]`, which the metadata does not carry).

use std::collections::{BTreeMap, BTreeSet};

use crate::cfg::{self, Applies, Os};
use crate::config::Config;
use crate::json::Json;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepKind {
    Normal,
    Dev,
    /// `[build-dependencies]`: linked into the package's build script only.
    Build,
}

#[derive(Debug, Clone)]
pub struct Dep {
    /// The package's name, which names its target (`@crates//:name`, the member, the external crate).
    pub name: String,
    /// The key the manifest gives it when that differs from the package name (`k = { package = "name" }`): features
    /// (`dep:k`, `k/f`) and the crate's code (`k` with `-` as `_`) refer to it by this.
    pub rename: Option<String>,
    pub kind: DepKind,
    pub applies: Applies,
    pub optional: bool,
    pub default_features: bool,
    pub features: Vec<String>,
    /// The member this path dependency names, by package name; `None` for a third-party crate.
    pub member: Option<String>,
    /// The manifest's source for it (`git+https://...`, `registry+...`); `None` for a path dependency.
    pub source: Option<String>,
}

impl Dep {
    /// The dependency's key in the manifest: the rename, else the package name.
    pub fn key(&self) -> &str {
        self.rename.as_deref().unwrap_or(&self.name)
    }

    /// The name the crate's code uses for it (the key with `-` as `_`), when that differs from the package's crate name
    /// (`None`: no alias is needed).
    pub fn alias(&self) -> Option<String> {
        let rename = self.rename.as_ref()?;
        let alias = rename.replace('-', "_");
        (alias != self.name.replace('-', "_")).then_some(alias)
    }
}

/// A package's build script (`build.rs`).
#[derive(Debug, Clone)]
pub struct BuildScript {
    /// The root file relative to the package directory, always `build.rs`.
    pub src: String,
    pub edition: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TargetKind {
    Lib,
    Bin,
    Test,
    Example,
}

#[derive(Debug, Clone)]
pub struct Target {
    pub kind: TargetKind,
    pub name: String,
    /// The root file, relative to the package directory, with `/`.
    pub src: String,
    pub edition: String,
    pub required_features: Vec<String>,
    pub test: bool,
    pub doctest: bool,
    /// For a library only: its crate types also include `cdylib`, so it is also built as a shared library.
    pub cdylib: bool,
}

/// One `[lints.<tool>]` entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lint {
    pub tool: String,
    pub name: String,
    pub level: String,
    pub priority: i64,
}

/// `[package.metadata.bazel]` for one test or binary.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Extras {
    /// `data = ["//:workspace_sources"]` and a package-relative `CARGO_MANIFEST_DIR`.
    pub workspace_sources: bool,
    /// `cpus = N`: the test is tagged `cpu:N`.
    pub cpus: Option<u32>,
    /// `tags = ["manual"]`: more tags on the test target, sorted and without duplicates.
    pub tags: Vec<String>,
    /// More `data` labels; the target also gets the package-relative `CARGO_MANIFEST_DIR`.
    pub data: Vec<String>,
    /// The toolchain's cargo as `data`, its path in `CARGO`.
    pub cargo: bool,
    /// A target of this name in the root package that is an alias of this binary.
    pub root_alias: Option<String>,
    /// `size = "small"` on the test rule: one of Bazel's sizes.
    pub size: Option<String>,
    /// `timeout = "short"` on the test rule: one of Bazel's timeouts.
    pub timeout: Option<String>,
    /// `env = { NAME = "value" }`, merged after the environment the generator sets.
    pub env: Vec<(String, String)>,
    /// `features = ["f"]` (a test only): the package's features the test is built with, sorted and without duplicates.
    pub features: Vec<String>,
}

/// The sizes a Bazel test takes.
const SIZES: [&str; 4] = ["small", "medium", "large", "enormous"];
/// The timeouts a Bazel test takes.
const TIMEOUTS: [&str; 4] = ["short", "moderate", "long", "eternal"];

/// The tags the generator sets itself: `external` and `gpu` (a test that opens the card) and `cpu:N` (`cpus`).
fn is_owned_tag(tag: &str) -> bool {
    matches!(tag, "external" | "gpu") || tag.starts_with("cpu:")
}

/// A scalar as the user wrote it; any other value in its debug form.
fn shown(value: &Json) -> String {
    match value {
        Json::String(text) | Json::Number(text) => text.clone(),
        Json::Bool(b) => b.to_string(),
        Json::Null => "null".to_owned(),
        other => format!("{other:?}"),
    }
}

/// The tags of `value`, sorted and without duplicates; the error names `here`, the key and the value.
fn tag_list(value: &Json, here: &str) -> Result<Vec<String>, String> {
    let items = value.as_array().ok_or_else(|| {
        format!(
            "{here}.tags has the wrong type: `{}` is not a list",
            shown(value)
        )
    })?;
    let mut tags = BTreeSet::new();
    for item in items {
        let tag = item.as_str().ok_or_else(|| {
            format!(
                "{here}.tags has the wrong type: `{}` is not a string",
                shown(item)
            )
        })?;
        if tag.is_empty() || tag.contains(char::is_whitespace) {
            return Err(format!(
                "{here}.tags: `{tag}` is empty or has whitespace; a tag is one word"
            ));
        }
        if is_owned_tag(tag) {
            return Err(format!(
                "{here}.tags: `{tag}` is a tag the generator sets itself (`external` and `gpu` follow the card, \
                 `cpu:N` follows `cpus`); remove it"
            ));
        }
        tags.insert(tag.to_owned());
    }
    Ok(tags.into_iter().collect())
}

/// A string of `value` that is one of `allowed`; the error names `key` and the value.
fn choice(value: &Json, here: &str, key: &str, allowed: &[&str]) -> Result<String, String> {
    let text = value
        .as_str()
        .ok_or_else(|| format!("{here}.{key} has the wrong type"))?;
    if allowed.contains(&text) {
        Ok(text.to_owned())
    } else {
        Err(format!(
            "{here}.{key} is `{text}`; Bazel takes {}",
            allowed.join(", ")
        ))
    }
}

#[derive(Debug, Clone, Default)]
pub struct Package {
    pub name: String,
    pub version: String,
    /// The package directory relative to the workspace root, with `/`.
    pub dir: String,
    pub features: BTreeMap<String, Vec<String>>,
    pub deps: Vec<Dep>,
    pub targets: Vec<Target>,
    /// The build script, when the package has one.
    pub build_script: Option<BuildScript>,
    /// Whether the library's crate root holds no code ([`holds_no_code`]); `false` without a library.
    pub lib_has_no_code: bool,
    /// The manifest's `links` key.
    pub links: Option<String>,
    pub lints: Vec<Lint>,
    /// The names `[lints.rust] unexpected_cfgs`'s `check-cfg` declares (`cfg(loom)` gives `loom`).
    pub check_cfg: Vec<String>,
    /// Package-relative files outside `src/` that `src/` loads with `#[path = "..."]` or `include!`, directly or through
    /// a chain of them (`tests/common/scratch.rs`, or `tests/unit/stage.rs` loaded by `tests/unit/lib.rs`), filled by
    /// [`crate::load_workspace`].
    pub path_modules: Vec<String>,
    /// Labels of the files outside the package that a `#[path = "..."]` names (`//other:src/x.rs`), filled by
    /// [`crate::load_workspace`]; every target of the package lists them in `srcs`.
    pub foreign_srcs: Vec<String>,
    /// Labels of the files outside the package that those files load with `include_str!` or `include_bytes!`, for
    /// every target's `compile_data`.
    pub foreign_data: Vec<String>,
    /// Package-relative files of another directory that the files of `tests/` or `examples/` (the key) name in a
    /// `#[path]` or `include!`: those targets' `srcs` glob only their own directory.
    pub local_srcs: BTreeMap<String, Vec<String>>,
    /// Package-relative files that the package's sources load with a literal `include_str!` or `include_bytes!` from
    /// outside the directory their includer's targets already take as `compile_data`, by that directory (`src`,
    /// `tests`, `examples` or `benches`).
    pub local_data: BTreeMap<String, Vec<String>>,
    /// What the build script loads that way: package-relative files, then labels of other packages' files.
    pub build_data: Vec<String>,
    /// The binaries of the package each integration test names with `CARGO_BIN_EXE_<bin>` in its sources, by test name,
    /// filled by [`crate::find_path_modules`]: a test gets only those.
    pub test_bins: BTreeMap<String, BTreeSet<String>>,
    /// By (`test` or `bin`, target name).
    pub extras: BTreeMap<(String, String), Extras>,
}

impl Package {
    /// The files `compile_data` of the targets built from `dir` (`src`, `tests`, ...) lists besides the directory itself.
    pub fn local_data(&self, dir: &str) -> Vec<String> {
        self.local_data.get(dir).cloned().unwrap_or_default()
    }

    pub fn lib(&self) -> Option<&Target> {
        self.targets.iter().find(|t| t.kind == TargetKind::Lib)
    }

    /// The crate name of the package's library: the package name with `-` as `_`.
    pub fn crate_name(&self) -> String {
        self.name.replace('-', "_")
    }

    pub fn extras(&self, kind: &str, name: &str) -> Extras {
        self.extras
            .get(&(kind.to_owned(), name.to_owned()))
            .cloned()
            .unwrap_or_default()
    }
}

#[derive(Debug, Clone)]
pub struct Workspace {
    /// Sorted by directory.
    pub packages: Vec<Package>,
    /// The workspace's `bazel_gen.toml`, or the defaults.
    pub config: Config,
    /// The configuration's root-relative path when it is a file in the workspace (the stale test reads it).
    pub config_file: Option<String>,
    /// The files other packages name in a `#[path]`: by owning Bazel package directory (`""` is the root), by file
    /// relative to it, the directories of the packages that need it.
    pub exports: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
    /// The crate hub's own lock (`[root] crate_lock`), read when `[device]` is set: what crate_universe resolved for each
    /// third-party crate (the features Cargo unified, the crates it links).
    pub locked: Option<Locked>,
    /// The git repositories (normalized by [`git_repository`]) each crate of `Cargo.lock` comes from, by crate name.
    pub git_repositories: BTreeMap<String, BTreeSet<String>>,
    /// What `Cargo.lock` resolved each dependency of each package to, by (package, dependency name): whether it is a git
    /// crate and its repository (empty for a registry or path crate). The lock records a `[patch]`'s replacement, which the
    /// manifest's own source does not.
    pub resolved: Resolved,
    /// `Cargo.lock`'s packages and the edges of their `dependencies` (empty without `[external.crates]` or a test with
    /// `features`).
    pub lock_graph: Vec<LockNode>,
    /// The OSes the cfgs are evaluated over and the selects name: Linux and Windows, and Android when the crate hub lists
    /// an Android triple.
    pub oses: Vec<Os>,
}

/// One package of `Cargo.lock`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockNode {
    pub name: String,
    /// [`git_repository`] of its source, when it is a git crate.
    pub repository: Option<String>,
    /// Indices (into [`Workspace::lock_graph`]) of the packages its `dependencies` name.
    pub deps: Vec<usize>,
}

/// The third-party crates of crate_universe's lock, by crate name (every version and target platform together: more
/// features and edges than one build links, which only tags more).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Locked {
    /// The resolved features of each crate.
    pub features: BTreeMap<String, BTreeSet<String>>,
    /// The crates each crate links (its normal dependencies).
    pub deps: BTreeMap<String, BTreeSet<String>>,
    /// The `links` key of each crate that has one (from its build script's attributes): the crates whose build script
    /// gives its dependents `DEP_<links>_*`.
    pub links: BTreeMap<String, String>,
}

/// The items of a crate lock attribute: a list, or `{ common = [...], selects = { triple = [...] } }` with every triple's
/// items together.
pub fn flat_list(value: Option<&Json>) -> Vec<&Json> {
    match value {
        Some(Json::Array(items)) => items.iter().collect(),
        Some(object) => {
            let mut out: Vec<&Json> = object
                .get("common")
                .and_then(Json::as_array)
                .map(|a| a.iter().collect())
                .unwrap_or_default();
            if let Some(selects) = object.get("selects").and_then(Json::as_object) {
                for list in selects.values() {
                    out.extend(list.as_array().into_iter().flatten());
                }
            }
            out
        }
        None => Vec::new(),
    }
}

impl Locked {
    /// Reads `cargo-bazel-lock.json`'s `crates`.
    pub fn parse(text: &str) -> Result<Locked, String> {
        let lock = crate::json::parse(text)?;
        let crates = lock
            .get("crates")
            .and_then(Json::as_object)
            .ok_or("the crate lock has no `crates` object")?;
        let mut locked = Locked::default();
        for (key, krate) in crates {
            let name = krate
                .get("name")
                .and_then(Json::as_str)
                .unwrap_or_else(|| key.split(' ').next().unwrap_or(key))
                .to_owned();
            let attrs = krate.get("common_attrs");
            let features = locked.features.entry(name.clone()).or_default();
            for feature in flat_list(attrs.and_then(|a| a.get("crate_features"))) {
                features.extend(feature.as_str().map(str::to_owned));
            }
            if let Some(links) = krate
                .get("build_script_attrs")
                .and_then(|a| a.get("links"))
                .and_then(Json::as_str)
            {
                locked.links.insert(name.clone(), links.to_owned());
            }
            let deps = locked.deps.entry(name).or_default();
            for dep in flat_list(attrs.and_then(|a| a.get("deps"))) {
                if let Some(id) = dep.get("id").and_then(Json::as_str) {
                    deps.insert(id.split(' ').next().unwrap_or(id).to_owned());
                }
            }
        }
        Ok(locked)
    }
}

/// The repository a `Cargo.lock` git source names, comparable across spellings: no `git+`, no `?rev=` query or `#sha`
/// fragment, no scheme, `user@` or default port, no trailing `/` or `.git`, in lower case (`git+https://h/o/r.git?rev=x#1` and
/// `ssh://git@h/o/r` are `h/o/r`). `None` for a registry or path source.
pub fn git_repository(source: &str) -> Option<String> {
    let url = source.strip_prefix("git+")?;
    let url = url.split(['#', '?']).next().unwrap_or(url);
    let url = url.split_once("://").map_or(url, |(_, rest)| rest);
    let url = url.split_once('@').map_or(url, |(_, rest)| rest);
    let (host, path) = url.split_once('/').unwrap_or((url, ""));
    let host = [":22", ":443", ":80"]
        .iter()
        .find_map(|port| host.strip_suffix(port))
        .unwrap_or(host);
    let url = format!("{host}/{path}");
    let url = url.trim_end_matches('/');
    let url = url.strip_suffix(".git").unwrap_or(url);
    Some(url.to_ascii_lowercase())
}

type RepositoriesByName = BTreeMap<String, BTreeSet<String>>;
type Resolved = BTreeMap<(String, String), BTreeSet<(bool, String)>>;

/// Whether a `dependencies` entry's `(source)` names the package source `package`. Cargo writes the entry without the
/// package's `#<sha>` fragment (and older locks spell a git source's query differently), so git sources compare by
/// repository and others without the fragment.
fn same_source(entry: &str, package: &str) -> bool {
    fn unfragmented(source: &str) -> &str {
        source.split('#').next().unwrap_or(source)
    }
    match (git_repository(entry), git_repository(package)) {
        (Some(entry), Some(package)) => entry == package,
        (None, None) => unfragmented(entry) == unfragmented(package),
        _ => false,
    }
}

/// The git repositories of `Cargo.lock`'s crates by crate name, and what each package's `dependencies` entries resolve to.
/// An entry that names no package of the lock (a stale or hand-edited lock) is an error.
fn lock_sources(cargo_lock: &str) -> Result<(RepositoriesByName, Resolved, Vec<LockNode>), String> {
    let entries = crate::cargo_lock_entries(cargo_lock);
    let mut by_name: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for package in &entries {
        if let Some(repository) = package.source.as_deref().and_then(git_repository) {
            by_name
                .entry(package.name.clone())
                .or_default()
                .insert(repository);
        }
    }
    let mut resolved: BTreeMap<(String, String), BTreeSet<(bool, String)>> = BTreeMap::new();
    let mut graph: Vec<LockNode> = entries
        .iter()
        .map(|p| LockNode {
            name: p.name.clone(),
            repository: p.source.as_deref().and_then(git_repository),
            deps: Vec::new(),
        })
        .collect();
    for (index, package) in entries.iter().enumerate() {
        for entry in &package.dependencies {
            // `name`, `name version` or `name version (source)`.
            let (head, source) = match entry.split_once(" (") {
                Some((head, source)) => (head, Some(source.trim_end_matches(')'))),
                None => (entry.as_str(), None),
            };
            let (name, version) = match head.split_once(' ') {
                Some((name, version)) => (name, Some(version)),
                None => (head, None),
            };
            let found: Vec<_> = entries
                .iter()
                .enumerate()
                .filter(|(_, c)| {
                    c.name == name
                        && version.is_none_or(|v| c.version == v)
                        && source
                            .is_none_or(|s| c.source.as_deref().is_some_and(|p| same_source(s, p)))
                })
                .collect();
            if found.is_empty() {
                return Err(format!(
                    "Cargo.lock: the dependency `{entry}` of `{}` names no package of the lock: regenerate Cargo.lock",
                    package.name
                ));
            }
            graph[index].deps.extend(found.iter().map(|(i, _)| *i));
            resolved
                .entry((package.name.clone(), name.to_owned()))
                .or_default()
                .extend(found.into_iter().map(|(_, c)| {
                    match c.source.as_deref().and_then(git_repository) {
                        Some(repository) => (true, repository),
                        None => (false, String::new()),
                    }
                }));
        }
    }
    Ok((by_name, resolved, graph))
}

impl Workspace {
    /// The `[external.crates]` crate that comes from a git repository `dep` also comes from in `Cargo.lock`, when `dep` is
    /// not itself mapped: building `dep` from the crate hub would put a second copy of that module in the build.
    pub fn unmapped_module_crate(&self, package: &str, dep: &Dep) -> Option<(String, String)> {
        if dep.member.is_some() || self.config.external_key(dep).is_some() {
            return None;
        }
        let own = self.dependency_repositories(package, dep)?;
        self.config.external.keys().find_map(|key| {
            // A key may be a dependency's rename: the crate is that dependency's package.
            let name = self
                .packages
                .iter()
                .flat_map(|p| &p.deps)
                .find(|d| d.key() == key)
                .map_or(key.as_str(), |d| d.name.as_str());
            let shared = self.git_repositories.get(name)?.intersection(&own).next()?;
            Some((key.clone(), shared.clone()))
        })
    }

    /// The crates `[external.crates]` maps, by their package name (a key may be a dependency's rename).
    fn mapped_crates(&self) -> BTreeSet<&str> {
        self.config
            .external
            .keys()
            .map(|key| {
                self.packages
                    .iter()
                    .flat_map(|p| &p.deps)
                    .find(|d| d.key() == key)
                    .map_or(key.as_str(), |d| d.name.as_str())
            })
            .collect()
    }

    /// The `Cargo.lock` path from the hub crate `dep` of member `package` to a crate of a mapped crate's git repository
    /// (`dep` first, the offender last), with that repository and the mapped crate. Every such crate the hub would build
    /// is an offender, the mapped crate itself included: nothing links a hub crate's dependency to the mapped label, so
    /// the hub builds its own copy. The walk starts at the lock entries the member's own `dependencies` name (a `[patch]`
    /// or a version choice is the lock's), and follows the lock's `dependencies`. `None` when `dep` is not a hub crate,
    /// or nothing of the kind is reachable.
    pub fn transitive_module_crate(
        &self,
        package: &str,
        dep: &Dep,
    ) -> Option<(Vec<String>, String, String)> {
        if dep.member.is_some() || self.config.external_key(dep).is_some() {
            return None;
        }
        let owners: BTreeMap<&String, &str> = self
            .mapped_crates()
            .iter()
            .flat_map(|name| {
                self.git_repositories
                    .get(*name)
                    .into_iter()
                    .flatten()
                    .map(move |repository| (repository, *name))
            })
            .collect();
        let named = |index: &usize| self.lock_graph[*index].name == dep.name;
        let members: Vec<&LockNode> = self
            .lock_graph
            .iter()
            .filter(|n| n.name == package && n.repository.is_none())
            .collect();
        // The edges of the member's own entry; a lock that has none for this dependency (behind the manifest) starts from
        // every crate of the dependency's name, as `dependency_repositories` falls back to the manifest.
        let edges: BTreeSet<usize> = members
            .iter()
            .flat_map(|n| n.deps.iter().copied())
            .filter(named)
            .collect();
        let roots: BTreeSet<usize> = if edges.is_empty() {
            (0..self.lock_graph.len()).filter(named).collect()
        } else {
            edges
        };
        // One name resolved to both a registry and a git crate (an ambiguous `dependencies` entry): the manifest's source
        // kind picks, as in `dependency_repositories`.
        let any_git = roots
            .iter()
            .any(|&i| self.lock_graph[i].repository.is_some());
        let any_other = roots
            .iter()
            .any(|&i| self.lock_graph[i].repository.is_none());
        let roots: BTreeSet<usize> = match dep.source.as_deref().map(|s| s.starts_with("git+")) {
            Some(git) if any_git && any_other => roots
                .into_iter()
                .filter(|&i| self.lock_graph[i].repository.is_some() == git)
                .collect(),
            _ => roots,
        };
        let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
        let mut seen = roots.clone();
        let mut queue: std::collections::VecDeque<usize> = roots.iter().copied().collect();
        while let Some(at) = queue.pop_front() {
            let node = &self.lock_graph[at];
            if let Some(owner) = node.repository.as_ref().and_then(|r| owners.get(r)) {
                let mut path = vec![node.name.clone()];
                let mut up = at;
                while let Some(&next) = parent.get(&up) {
                    path.push(self.lock_graph[next].name.clone());
                    up = next;
                }
                path.reverse();
                let repository = node.repository.clone().unwrap_or_default();
                return Some((path, repository, (*owner).to_owned()));
            }
            for &next in &node.deps {
                if seen.insert(next) {
                    parent.insert(next, at);
                    queue.push_back(next);
                }
            }
        }
        None
    }

    /// The git repositories `package`'s dependency `dep` resolves to in `Cargo.lock`. A package whose lock entry does not
    /// list it (a lock behind the manifest) falls back to the manifest's own source. When the lock resolves one name to
    /// both a registry and a git crate, the manifest's source kind picks.
    fn dependency_repositories(&self, package: &str, dep: &Dep) -> Option<BTreeSet<String>> {
        let manifest_git = dep.source.as_deref().map(|s| s.starts_with("git+"));
        match self.resolved.get(&(package.to_owned(), dep.name.clone())) {
            Some(found) => Some(
                found
                    .iter()
                    .filter(|(git, _)| found.len() == 1 || manifest_git.is_none_or(|m| m == *git))
                    .filter(|(git, _)| *git)
                    .map(|(_, repository)| repository.clone())
                    .collect(),
            ),
            None => Some(match dep.source.as_deref() {
                Some(source) => git_repository(source).into_iter().collect(),
                None => self.git_repositories.get(&dep.name)?.clone(),
            }),
        }
    }

    pub fn package(&self, name: &str) -> Option<&Package> {
        self.packages.iter().find(|p| p.name == name)
    }
}

/// `path` with `\` as `/` and without a trailing `/`.
fn slashes(path: &str) -> String {
    path.replace('\\', "/").trim_end_matches('/').to_owned()
}

/// `path` relative to `root`, both as Cargo prints them (either separator). An absolute path outside the root is an error:
/// no absolute path may reach a generated file.
pub fn relative(root: &str, path: &str) -> Result<String, String> {
    let root = slashes(root);
    let path = slashes(path);
    if path == root {
        return Ok(String::new());
    }
    path.strip_prefix(&format!("{root}/"))
        .map(str::to_owned)
        .ok_or_else(|| format!("{path} is outside the workspace root {root}"))
}

fn str_field<'a>(value: &'a Json, key: &str, what: &str) -> Result<&'a str, String> {
    value
        .get(key)
        .and_then(Json::as_str)
        .ok_or_else(|| format!("cargo metadata: {what} has no string `{key}`"))
}

/// Whether a target's kinds or crate types are a library that is also a cdylib: `cdylib` with `lib` or `rlib`, in
/// either order (Cargo lists them in the order of `Cargo.toml`).
fn is_cdylib_library(types: &[&str]) -> bool {
    let mut sorted = types.to_vec();
    sorted.sort_unstable();
    matches!(sorted.as_slice(), ["cdylib", "lib" | "rlib"])
}

fn str_list(value: Option<&Json>) -> Vec<String> {
    value
        .and_then(Json::as_array)
        .map(|items| {
            items
                .iter()
                .filter_map(Json::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

/// Whether a crate root holds no code: once its comments and whitespace are stripped, only inner attributes (`#![...]`)
/// and inner doc comments (`//!`, `/*! */`) remain. A doc comment that holds a code block (a ``` or ~~~ fence, or a line
/// indented four spaces) is code, as is an inner `doc` attribute (`#![doc = ...]`). Plain comments are stripped. An outer
/// doc comment (`///`, `/** */`), any item, `mod`, `use` or outer attribute is code, and so is text this scan does not
/// read (a comment or a raw string or a char literal inside an inner attribute, an unterminated comment): the answer is
/// then `false`, which tags nothing.
pub fn holds_no_code(text: &str) -> bool {
    let mut rest = text;
    loop {
        rest = rest.trim_start();
        if rest.is_empty() {
            return true;
        }
        if rest.starts_with("///") && !rest.starts_with("////") {
            return false;
        }
        if let Some(after) = rest.strip_prefix("/**")
            && !after.starts_with(['*', '/'])
        {
            return false;
        }
        if let Some(doc) = rest.strip_prefix("//!") {
            let line = doc.split('\n').next().unwrap_or("");
            if doc_line_is_code(line) {
                return false;
            }
            rest = doc.find('\n').map_or("", |i| &doc[i + 1..]);
        } else if rest.starts_with("//") {
            rest = rest.find('\n').map_or("", |i| &rest[i + 1..]);
        } else if rest.starts_with("/*") {
            match skip_block_comment(rest) {
                Some(next) => {
                    if rest.starts_with("/*!")
                        && rest[3..rest.len() - next.len()]
                            .lines()
                            .any(doc_block_line_is_code)
                    {
                        return false;
                    }
                    rest = next;
                }
                None => return false,
            }
        } else if let Some(attribute) = rest.strip_prefix("#![") {
            match skip_inner_attribute(attribute) {
                Some(next) => {
                    let body = &attribute[..attribute.len() - next.len()];
                    if body
                        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                        .any(|word| word == "doc")
                    {
                        return false;
                    }
                    rest = next;
                }
                None => return false,
            }
        } else {
            return false;
        }
    }
}

/// Whether one line of a `//!` doc comment (the text after the marker) is part of a code block: it holds a fence
/// anywhere (a blockquote's `> ```` too), or its indent is four columns or more or holds a tab.
fn doc_line_is_code(line: &str) -> bool {
    let indent = &line[..line.len() - line.trim_start().len()];
    line.contains("```") || line.contains("~~~") || indent.len() >= 4 || indent.contains('\t')
}

/// Whether one line of a `/*! */` doc comment is part of a code block. rustdoc strips an optional leading `*` and the
/// one space after it, so the indent is measured after that (` *     x` is an indented line).
fn doc_block_line_is_code(line: &str) -> bool {
    let content = match line.trim_start().strip_prefix('*') {
        Some(rest) => rest.strip_prefix(' ').unwrap_or(rest),
        None => line,
    };
    doc_line_is_code(content)
}

/// The text after the block comment that opens `text`, nested comments included; `None` when it never ends.
fn skip_block_comment(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i + 1 < bytes.len() {
        match (bytes[i], bytes[i + 1]) {
            (b'/', b'*') => {
                depth += 1;
                i += 2;
            }
            (b'*', b'/') => {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    return Some(&text[i..]);
                }
            }
            _ => i += 1,
        }
    }
    None
}

/// The text after the `]` that closes an inner attribute whose body (after `#![`) is `text`; `None` when the
/// attribute holds a comment, a string or a char literal the scan does not read, or never closes.
fn skip_inner_attribute(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    let mut depth = 1usize;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(&text[i + 1..]);
                }
            }
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'\'' | b'/' => return None,
            b'r' if matches!(bytes.get(i + 1), Some(b'"' | b'#')) => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

/// Reads the workspace from `cargo metadata --no-deps --format-version 1` and each member's manifest text, which `manifest`
/// returns for a path relative to the root (`example-core/Cargo.toml`).
pub fn load(
    metadata: &Json,
    manifest: &dyn Fn(&str) -> Result<String, String>,
    config: Config,
) -> Result<Workspace, String> {
    let root = str_field(metadata, "workspace_root", "the workspace")?;
    let packages_json = metadata
        .get("packages")
        .and_then(Json::as_array)
        .ok_or("cargo metadata: no packages")?;
    let mut dirs = BTreeMap::new();
    for package in packages_json {
        let name = str_field(package, "name", "a package")?;
        let manifest_path = str_field(package, "manifest_path", name)?;
        let manifest_path = slashes(manifest_path);
        let package_dir = manifest_path.strip_suffix("/Cargo.toml").ok_or_else(|| {
            format!("package {name}: manifest {manifest_path} is not a Cargo.toml")
        })?;
        let dir = relative(root, package_dir)?;
        if dir.is_empty() {
            return Err(format!(
                "package {name} is the workspace root: only virtual workspaces are modelled"
            ));
        }
        dirs.insert(dir, name.to_owned());
    }
    // MODULE.bazel is read once: for the OSes here and for the hub check below. Linux and Windows are always in the set,
    // and Android joins when the hub lists an Android triple. A hub that cannot be read here is refused by the lock
    // check when a dependency is gated, so it counts as listing no Android triple.
    let module = config.crate_lock.as_ref().map(|_| manifest("MODULE.bazel"));
    let oses = match (&config.crate_lock, &module) {
        (Some(path), Some(Ok(module))) => hub_platform_triples(module, path)
            .map_or_else(|_| Os::DEFAULT.to_vec(), |triples| Os::of_triples(&triples)),
        _ => Os::DEFAULT.to_vec(),
    };
    let mut packages = Vec::new();
    for package in packages_json {
        packages.push(load_package(root, package, &dirs, manifest, &oses)?);
    }
    packages.sort_by(|a, b| a.dir.cmp(&b.dir));
    // The tags need what crate_universe resolved for the third-party crates: Cargo.toml of a member only says what a
    // member asks for. Without the lock only those requests are seen.
    if config.device.is_some()
        && config.crate_lock.is_none()
        && let Some((package, dep)) = packages.iter().find_map(|p| {
            p.deps
                .iter()
                .find(|d| d.member.is_none() && config.external_key(d).is_none())
                .map(|d| (&p.name, &d.name))
        })
    {
        return Err(format!(
            "[device] is declared and {package} depends on the third-party crate {dep}, but no crate lock is set: without \
             crate_universe's own lock the generator cannot see which third-party crates resolve with a device feature or \
             link one, and would leave card tests untagged. Give the crate hub a lockfile (`lockfile = \
             \"//:cargo-bazel-lock.json\"` in `crate.from_cargo`), write it with `CARGO_BAZEL_REPIN=1 bazel mod deps \
             --lockfile_mode=update`, set `crate_lock = \"cargo-bazel-lock.json\"` under `[root]` in bazel_gen.toml and pass \
             the file as the stale test's `lock`"
        ));
    }
    if let (Some(path), Some(module)) = (&config.crate_lock, module) {
        let module = module.map_err(|e| {
            format!("{e} (`crate_lock` is checked against the hub's `lockfile` in MODULE.bazel: give the stale test the file as `data`)")
        })?;
        hub_lockfile_problem(&module, path)?;
    }
    let locked = match &config.crate_lock {
        Some(path) => {
            let text = manifest(path).map_err(|e| {
                format!(
                    "{e} (the crate lock {path} is read on every run; write it with `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update`, and give the stale test the file as `lock`)"
                )
            })?;
            Some(Locked::parse(&text).map_err(|e| {
                format!(
                    "{path}: {e} (the device tags and the build scripts' `link_deps` read it: give the stale test the file as `lock`)"
                )
            })?)
        }
        None => None,
    };
    // The git repositories of the crates other modules build: a missing lock would let a second copy of a module through.
    let tests_with_features = packages
        .iter()
        .any(|p| p.extras.values().any(|e| !e.features.is_empty()));
    let (git_repositories, resolved, lock_graph) = if config.external.is_empty()
        && !tests_with_features
    {
        Default::default()
    } else {
        lock_sources(&manifest("Cargo.lock").map_err(|e| {
            format!(
                "{e} ([external.crates] or a test's `features` is set, so Cargo.lock is read to see which git repository \
                 each crate comes from and which third-party crates exist: give the stale test the file as `data`)"
            )
        })?)?
    };
    Ok(Workspace {
        packages,
        config,
        config_file: None,
        exports: BTreeMap::new(),
        locked,
        git_repositories,
        resolved,
        lock_graph,
        oses,
    })
}

/// The `supported_platform_triples` of the `crate.from_cargo` call whose `lockfile` is `crate_lock` (root-relative), read
/// from MODULE.bazel. The list must be a literal list of strings; a missing or computed one is an error naming the hub.
pub fn hub_platform_triples(module: &str, crate_lock: &str) -> Result<Vec<String>, String> {
    let label = lockfile_label(crate_lock);
    let hub = format!("the crate hub with `lockfile = \"{label}\"` in MODULE.bazel");
    let text: String = module
        .lines()
        .map(|l| l.split('#').next().unwrap_or_default())
        .collect::<Vec<_>>()
        .join("\n");
    let call = hub_call(&text, &label).ok_or_else(|| format!("MODULE.bazel has no {hub}"))?;
    let key = "supported_platform_triples";
    let at = word_at(call, key).ok_or_else(|| {
        format!(
            "{hub} has no `{key}`, so the platforms its lock is pinned for are unknown: list them in its `crate.from_cargo` call"
        )
    })?;
    let not_literal = || {
        format!(
            "{hub} has a `{key}` that is not a literal list of strings, which the generator cannot read: write the triples out in the call"
        )
    };
    let value = call[at + key.len()..]
        .trim_start()
        .strip_prefix('=')
        .ok_or_else(not_literal)?
        .trim_start()
        .strip_prefix('[')
        .ok_or_else(not_literal)?;
    let (list, after) = value.split_once(']').ok_or_else(not_literal)?;
    if !after.trim_start().starts_with([',', ')']) {
        return Err(not_literal());
    }
    let mut triples = Vec::new();
    for item in list.split(',').map(str::trim).filter(|i| !i.is_empty()) {
        let triple = item
            .strip_prefix('"')
            .and_then(|i| i.strip_suffix('"'))
            .filter(|t| !t.contains('"'))
            .ok_or_else(not_literal)?;
        triples.push(triple.to_owned());
    }
    Ok(triples)
}

/// The label of the root-relative `crate_lock` as a `lockfile = "..."` names it.
fn lockfile_label(crate_lock: &str) -> String {
    match crate_lock.rsplit_once('/') {
        Some((dir, file)) => format!("//{dir}:{file}"),
        None => format!("//:{crate_lock}"),
    }
}

/// The offset of `word` in `text` as a whole identifier, followed by `=`.
fn word_at(text: &str, word: &str) -> Option<usize> {
    text.match_indices(word).map(|(at, _)| at).find(|&at| {
        let before = text[..at].chars().next_back();
        !before.is_some_and(|c| c.is_alphanumeric() || c == '_')
            && text[at + word.len()..].trim_start().starts_with('=')
    })
}

/// The text of the call (from its `(` to the matching `)`) that has the argument `lockfile = "<label>"`.
fn hub_call<'a>(text: &'a str, label: &str) -> Option<&'a str> {
    let mut from = 0;
    while let Some(at) = word_at(&text[from..], "lockfile").map(|a| a + from) {
        from = at + "lockfile".len();
        let value = text[from..].trim_start().strip_prefix('=')?.trim_start();
        let named = value
            .strip_prefix('"')
            .and_then(|v| v.split_once('"'))
            .map(|(l, _)| l.trim_start_matches('@'));
        if named != Some(label) {
            continue;
        }
        let mut depth = 0usize;
        let mut start = None;
        for (i, c) in text[..at].char_indices().rev() {
            match c {
                ')' => depth += 1,
                '(' if depth == 0 => {
                    start = Some(i);
                    break;
                }
                '(' => depth -= 1,
                _ => {}
            }
        }
        let start = start?;
        let mut depth = 0usize;
        for (i, c) in text[start..].char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(&text[start..start + i + 1]);
                    }
                }
                _ => {}
            }
        }
        return None;
    }
    None
}

/// Refuses a `[root] crate_lock` that no `lockfile = "..."` of MODULE.bazel names: the generator would read, and the stale
/// test would check, a file crate_universe does not use. `crate_lock` is root-relative (`cargo-bazel-lock.json`, or
/// `locks/hub.json` for the label `//locks:hub.json`).
pub fn hub_lockfile_problem(module: &str, crate_lock: &str) -> Result<(), String> {
    let label = lockfile_label(crate_lock);
    let named = lockfile_labels(module);
    if named.contains(&label) {
        return Ok(());
    }
    Err(if named.is_empty() {
        format!(
            "[root] crate_lock = \"{crate_lock}\" but MODULE.bazel has no `lockfile = \"{label}\"` in `crate.from_cargo`: \
             crate_universe would not write or check that file"
        )
    } else {
        format!(
            "[root] crate_lock = \"{crate_lock}\" is not the crate hub's lockfile: MODULE.bazel names {} (expected \
             `lockfile = \"{label}\"`)",
            named.join(", ")
        )
    })
}

/// The labels of every `lockfile = "..."` argument of MODULE.bazel (not `cargo_lockfile`, not a comment), `@//` and `@@//`
/// read as `//`.
fn lockfile_labels(module: &str) -> Vec<String> {
    let mut found = Vec::new();
    for line in module.lines() {
        let line = line.split('#').next().unwrap_or_default();
        let mut rest = line;
        while let Some(at) = rest.find("lockfile") {
            let before = rest[..at].chars().next_back();
            let after = rest[at + "lockfile".len()..].trim_start();
            rest = &rest[at + "lockfile".len()..];
            let is_word = before.is_some_and(|c| c.is_alphanumeric() || c == '_');
            let Some(value) = after.strip_prefix('=') else {
                continue;
            };
            let Some(value) = value.trim_start().strip_prefix('"') else {
                continue;
            };
            if is_word {
                continue;
            }
            if let Some((label, _)) = value.split_once('"') {
                let label = label.trim_start_matches('@');
                found.push(label.to_owned());
            }
        }
    }
    found
}

fn load_package(
    root: &str,
    package: &Json,
    dirs: &BTreeMap<String, String>,
    manifest: &dyn Fn(&str) -> Result<String, String>,
    oses: &[Os],
) -> Result<Package, String> {
    let name = str_field(package, "name", "a package")?.to_owned();
    let version = str_field(package, "version", &name)?.to_owned();
    let dir = dirs
        .iter()
        .find(|(_, n)| **n == name)
        .map(|(d, _)| d.clone())
        .ok_or_else(|| format!("package {name} has no directory"))?;
    let mut features = BTreeMap::new();
    if let Some(map) = package.get("features").and_then(Json::as_object) {
        for (feature, entries) in map {
            features.insert(feature.clone(), str_list(Some(entries)));
        }
    }

    let mut deps = Vec::new();
    for dep in package
        .get("dependencies")
        .and_then(Json::as_array)
        .unwrap_or_default()
    {
        let dep_name = str_field(dep, "name", &name)?.to_owned();
        let what = format!("{name}'s dependency {dep_name}");
        let kind = match dep.get("kind").and_then(Json::as_str) {
            None => DepKind::Normal,
            Some("dev") => DepKind::Dev,
            Some("build") => DepKind::Build,
            Some(other) => {
                return Err(format!("{what}: {other}-dependencies are not modelled"));
            }
        };
        let rename = dep.get("rename").and_then(Json::as_str).map(str::to_owned);
        let target = dep.get("target").and_then(Json::as_str);
        let applies = cfg::applies(target, oses).map_err(|e| format!("{what}: {e}"))?;
        let member = match dep.get("path").and_then(Json::as_str) {
            Some(path) => {
                let dep_dir = relative(root, path)?;
                Some(dirs.get(&dep_dir).cloned().ok_or_else(|| {
                    format!("{what} is a path dependency outside the workspace's members")
                })?)
            }
            None => None,
        };
        if member.is_some() && applies != Applies::Always {
            return Err(format!(
                "{what} is a first-party dependency under [target.*]: not modelled"
            ));
        }
        deps.push(Dep {
            name: dep_name,
            rename,
            kind,
            applies,
            optional: dep.get("optional").and_then(Json::as_bool).unwrap_or(false),
            default_features: dep
                .get("uses_default_features")
                .and_then(Json::as_bool)
                .unwrap_or(true),
            features: str_list(dep.get("features")),
            member,
            source: dep.get("source").and_then(Json::as_str).map(str::to_owned),
        });
    }

    let mut targets = Vec::new();
    let mut build_script = None;
    for target in package
        .get("targets")
        .and_then(Json::as_array)
        .unwrap_or_default()
    {
        let target_name = str_field(target, "name", &name)?.to_owned();
        let kinds = str_list(target.get("kind"));
        let what = format!("{name}'s target {target_name}");
        let (kind, cdylib) = match kinds
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice()
        {
            ["custom-build"] => {
                let src = relative(
                    &format!("{root}/{dir}"),
                    str_field(target, "src_path", &what)?,
                )?;
                if src != "build.rs" {
                    return Err(format!(
                        "{dir}/Cargo.toml: the build script {src} is not `build.rs` (only that file is modelled)"
                    ));
                }
                build_script = Some(BuildScript {
                    src,
                    edition: str_field(target, "edition", &what)?.to_owned(),
                });
                continue;
            }
            ["lib"] => (TargetKind::Lib, false),
            ["bin"] => (TargetKind::Bin, false),
            ["test"] => (TargetKind::Test, false),
            ["example"] => (TargetKind::Example, false),
            other if is_cdylib_library(other) => (TargetKind::Lib, true),
            other => {
                return Err(format!(
                    "{what} has kind {other:?}: only lib, bin, test and example targets, and a library that is also a cdylib, are modelled \
                     (a bench, proc-macro or other crate type is a generator change)"
                ));
            }
        };
        let crate_types = str_list(target.get("crate_types"));
        let crate_types_ok = if cdylib {
            is_cdylib_library(&crate_types.iter().map(String::as_str).collect::<Vec<_>>())
        } else {
            let expected = if kind == TargetKind::Lib {
                "lib"
            } else {
                "bin"
            };
            crate_types == [expected]
        };
        if !crate_types_ok {
            return Err(format!(
                "{what} has crate types {crate_types:?}: not modelled"
            ));
        }
        let src = relative(
            &format!("{root}/{dir}"),
            str_field(target, "src_path", &what)?,
        )?;
        targets.push(Target {
            kind,
            name: target_name,
            src,
            edition: str_field(target, "edition", &what)?.to_owned(),
            required_features: str_list(target.get("required-features")),
            test: target.get("test").and_then(Json::as_bool).unwrap_or(true),
            doctest: target
                .get("doctest")
                .and_then(Json::as_bool)
                .unwrap_or(false),
            cdylib,
        });
    }
    targets.sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
    if let Some(lib) = targets.iter().find(|t| t.kind == TargetKind::Lib)
        && lib.name != name.replace('-', "_")
    {
        return Err(format!(
            "{dir}/Cargo.toml names its library `{}`: a `[lib] name` other than the package's is not modelled",
            lib.name
        ));
    }

    let text = manifest(&format!("{dir}/Cargo.toml"))?;
    let (mut lints, mut check_cfg, inherits) =
        lint_tables(&text, "lints").map_err(|e| format!("{dir}/Cargo.toml: {e}"))?;
    if inherits {
        // `[lints] workspace = true`: the root manifest's `[workspace.lints.<tool>]` tables.
        (lints, check_cfg, _) = lint_tables(&manifest("Cargo.toml")?, "workspace.lints")
            .map_err(|e| format!("Cargo.toml: {e}"))?;
    }
    if sets_harness(&text) {
        return Err(format!(
            "{dir}/Cargo.toml sets `harness`: targets without the test harness are not modelled"
        ));
    }
    let extras = parse_extras(&name, package.get("metadata"), &targets)?;
    let lib_has_no_code = match targets.iter().find(|t| t.kind == TargetKind::Lib) {
        Some(lib) => holds_no_code(&manifest(&format!("{dir}/{}", lib.src))?),
        None => false,
    };
    Ok(Package {
        name,
        version,
        dir,
        features,
        deps,
        targets,
        build_script,
        lib_has_no_code,
        links: package
            .get("links")
            .and_then(Json::as_str)
            .map(str::to_owned),
        lints,
        check_cfg,
        path_modules: Vec::new(),
        foreign_srcs: Vec::new(),
        foreign_data: Vec::new(),
        local_srcs: BTreeMap::new(),
        local_data: BTreeMap::new(),
        build_data: Vec::new(),
        test_bins: BTreeMap::new(),
        extras,
    })
}

/// An environment variable name: letters, digits and `_`, not starting with a digit.
fn is_env_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn parse_extras(
    package: &str,
    metadata: Option<&Json>,
    targets: &[Target],
) -> Result<BTreeMap<(String, String), Extras>, String> {
    let mut out = BTreeMap::new();
    let Some(bazel) = metadata.and_then(|m| m.get("bazel")) else {
        return Ok(out);
    };
    let what = format!("{package}'s [package.metadata.bazel]");
    let table = bazel
        .as_object()
        .ok_or_else(|| format!("{what} is not a table"))?;
    for (section, entries) in table {
        if section == "lib" {
            // The library's unit test takes this table itself: it has no target name under it.
            if !targets.iter().any(|t| t.kind == TargetKind::Lib && t.test) {
                return Err(format!(
                    "{what}.lib: {package} has no library unit test (it has no library, or its `[lib] test = false`)"
                ));
            }
            let here = format!("{what}.lib");
            let extras = settings(&here, entries, Role::LibUnitTest)?;
            out.insert(("lib".to_owned(), String::new()), extras);
            continue;
        }
        let kind = match section.as_str() {
            "test" => TargetKind::Test,
            "bin" => TargetKind::Bin,
            other => return Err(format!("{what}: unknown key `{other}` (test, bin, lib)")),
        };
        for (target, entries) in entries
            .as_object()
            .ok_or_else(|| format!("{what}.{section} is not a table"))?
        {
            let here = format!("{what}.{section}.{target}");
            if !targets.iter().any(|t| t.kind == kind && t.name == *target) {
                return Err(format!(
                    "{here}: {package} has no {section} target `{target}`"
                ));
            }
            let extras = settings(&here, entries, Role::Target(kind))?;
            out.insert((section.clone(), target.clone()), extras);
        }
    }
    Ok(out)
}

/// Whose settings a `[package.metadata.bazel]` table is: a test's or a bin's, or the library's unit test's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    Target(TargetKind),
    LibUnitTest,
}

/// One `[package.metadata.bazel]` table of `role`. `here` names the table in the errors.
fn settings(here: &str, table: &Json, role: Role) -> Result<Extras, String> {
    let mut extras = Extras::default();
    for (key, value) in table
        .as_object()
        .ok_or_else(|| format!("{here} is not a table"))?
    {
        let bad = || format!("{here}.{key} has the wrong type");
        match key.as_str() {
            "workspace_sources" => extras.workspace_sources = value.as_bool().ok_or_else(bad)?,
            "cargo" => extras.cargo = value.as_bool().ok_or_else(bad)?,
            "cpus" => {
                let Json::Number(n) = value else {
                    return Err(bad());
                };
                extras.cpus = Some(n.parse().map_err(|_| bad())?);
            }
            "tags" => extras.tags = tag_list(value, here)?,
            "data" => {
                let items = value.as_array().ok_or_else(bad)?;
                for item in items {
                    extras.data.push(item.as_str().ok_or_else(bad)?.to_owned());
                }
            }
            "root_alias" if role == Role::Target(TargetKind::Bin) => {
                extras.root_alias = Some(value.as_str().ok_or_else(bad)?.to_owned());
            }
            "features" | "root_alias" if role == Role::LibUnitTest => {
                return Err(format!(
                    "{here}.{key}: the library's unit test takes no `{key}`: it is built with the package's features \
                     and is not an alias; remove it"
                ));
            }
            "size" => extras.size = Some(choice(value, here, "size", &SIZES)?),
            "timeout" => extras.timeout = Some(choice(value, here, "timeout", &TIMEOUTS)?),
            "features" if role == Role::Target(TargetKind::Test) => {
                let items = value.as_array().ok_or_else(bad)?;
                let mut features = BTreeSet::new();
                for item in items {
                    features.insert(item.as_str().ok_or_else(bad)?.to_owned());
                }
                extras.features = features.into_iter().collect();
            }
            "env" => {
                for (name, text) in value.as_object().ok_or_else(bad)? {
                    if !is_env_name(name) {
                        return Err(format!(
                            "{here}.env: `{name}` is not an environment variable name"
                        ));
                    }
                    let text = text
                        .as_str()
                        .ok_or_else(|| format!("{here}.env.{name} is not a string"))?;
                    extras.env.push((name.clone(), text.to_owned()));
                }
            }
            other => return Err(format!("{here}: unknown key `{other}`")),
        }
    }
    Ok(extras)
}

/// A piece of one manifest line: a quoted string (its content), a bare word, or one punctuation character.
#[derive(PartialEq)]
enum Tok {
    Text(String),
    Punct(char),
}

/// Splits one manifest line into tokens. Basic (`"..."`, with `\` escapes) and literal (`'...'`) strings are single
/// tokens, so brackets and `#` inside them mean nothing; a `#` outside a string starts a comment. `multiline` carries
/// the quote of a `"""` or `'''` string that is still open at the end of the line into the next call.
fn tokens(line: &str, multiline: &mut Option<char>) -> Vec<Tok> {
    let mut out = Vec::new();
    let mut chars = line.chars().peekable();
    // Skips to the end of a multi-line string; false when the line ends first.
    fn close(chars: &mut std::iter::Peekable<std::str::Chars<'_>>, q: char) -> bool {
        while let Some(d) = chars.next() {
            if d == '\\' && q == '"' {
                chars.next();
            } else if d == q {
                let mut rest = chars.clone();
                if rest.next() == Some(q) && rest.next() == Some(q) {
                    chars.next();
                    chars.next();
                    return true;
                }
            }
        }
        false
    }
    if let Some(q) = *multiline {
        if !close(&mut chars, q) {
            return out;
        }
        *multiline = None;
        out.push(Tok::Text(String::new()));
    }
    while let Some(c) = chars.next() {
        match c {
            '#' => break,
            '"' | '\'' => {
                let mut rest = chars.clone();
                if rest.next() == Some(c) && rest.next() == Some(c) {
                    chars.next();
                    chars.next();
                    if !close(&mut chars, c) {
                        *multiline = Some(c);
                    }
                    out.push(Tok::Text(String::new()));
                    continue;
                }
                let mut text = String::new();
                while let Some(d) = chars.next() {
                    if d == c {
                        break;
                    }
                    if d == '\\' && c == '"' {
                        text.extend(chars.next());
                    } else {
                        text.push(d);
                    }
                }
                out.push(Tok::Text(text));
            }
            '=' | '[' | ']' | '{' | '}' | ',' => out.push(Tok::Punct(c)),
            c if c.is_whitespace() => {}
            _ => {
                let mut text = c.to_string();
                while let Some(&d) = chars.peek() {
                    if d.is_whitespace() || "=[]{},\"'#".contains(d) {
                        break;
                    }
                    text.push(d);
                    chars.next();
                }
                out.push(Tok::Text(text));
            }
        }
    }
    out
}

/// Whether a target table of the manifest (`[lib]`, `[[bin]]`, `[[test]]`, `[[bench]]`, `[[example]]`) has a `harness`
/// key (bare, `"harness"` or `'harness'`), on its own line or in an inline table of a target array.
fn sets_harness(text: &str) -> bool {
    fn has_harness(toks: &[Tok]) -> bool {
        toks.windows(2)
            .any(|w| matches!((&w[0], &w[1]), (Tok::Text(k), Tok::Punct('=')) if k == "harness"))
    }
    fn is_target(name: &str) -> bool {
        matches!(name, "lib" | "bin" | "test" | "bench" | "example")
    }
    fn depth(toks: &[Tok]) -> i32 {
        let count = |c| toks.iter().filter(|t| **t == Tok::Punct(c)).count() as i32;
        count('[') - count(']')
    }
    let mut in_target = false;
    let mut multiline = None;
    // Open brackets of a target array that continues on the next lines.
    let mut open = 0;
    for line in text.lines() {
        let toks = tokens(line, &mut multiline);
        if toks.is_empty() {
            continue;
        }
        if open > 0 {
            if has_harness(&toks) {
                return true;
            }
            open += depth(&toks);
            continue;
        }
        if toks[0] == Tok::Punct('[') {
            let names: Vec<&Tok> = toks
                .iter()
                .filter(|t| !matches!(t, Tok::Punct('[' | ']')))
                .collect();
            in_target = matches!(names.as_slice(), [Tok::Text(h)]
                if is_target(h));
            continue;
        }
        if let [Tok::Text(key), Tok::Punct('='), value @ ..] = toks.as_slice() {
            // `harness = false` in a target table, or the dotted `lib.harness = false`.
            let dotted = key
                .split_once('.')
                .is_some_and(|(t, k)| is_target(t) && k == "harness");
            if (in_target && key == "harness") || dotted {
                return true;
            }
            // `test = [{ name = "t", harness = false }]` and the like, also over several lines.
            if is_target(key) {
                if has_harness(value) {
                    return true;
                }
                open = depth(value).max(0);
            }
        }
    }
    false
}

/// The quoted strings of a TOML inline array, `['cfg(loom)', "cfg(x)"]`.
fn quoted_strings(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(start) = rest.find(['"', '\'']) {
        let quote = rest.as_bytes()[start] as char;
        let after = &rest[start + 1..];
        let Some(end) = after.find(quote) else { break };
        out.push(after[..end].to_owned());
        rest = &after[end + 1..];
    }
    out
}

/// The `[lints.rust]`, `[lints.clippy]` and `[lints.rustdoc]` tables, one entry per line (`name = "level"` or
/// `name = { level = "...", priority = N, check-cfg = [...] }`). Anything else in a lints table is an error.
pub fn parse_lints(text: &str) -> Result<(Vec<Lint>, Vec<String>), String> {
    let (lints, check_cfg, inherits) = lint_tables(text, "lints")?;
    if inherits {
        return Err("[lints] workspace = true names the root manifest's lints".to_owned());
    }
    Ok((lints, check_cfg))
}

/// The `[<prefix>.rust]`, `[<prefix>.clippy]` and `[<prefix>.rustdoc]` tables of a manifest (`prefix` is `lints` in a
/// member, `workspace.lints` in the root), and whether a member's `[lints]` says `workspace = true` (which Cargo allows
/// only alone).
fn lint_tables(text: &str, prefix: &str) -> Result<(Vec<Lint>, Vec<String>, bool), String> {
    let mut lints = Vec::new();
    let mut check_cfg = Vec::new();
    let mut inherits = false;
    let mut in_lints = false;
    let mut tool: Option<String> = None;
    for line in text.lines() {
        let line = line.split(" #").next().unwrap_or("").trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') {
            let header = line.trim_matches(|c| c == '[' || c == ']').trim();
            tool = None;
            in_lints = false;
            if header == prefix {
                if prefix != "lints" {
                    return Err(format!(
                        "[{header}] is not modelled; use [{header}.<tool>] tables"
                    ));
                }
                in_lints = true;
            } else if let Some(name) = header
                .strip_prefix(prefix)
                .and_then(|h| h.strip_prefix('.'))
            {
                match name {
                    "rust" | "clippy" | "rustdoc" => tool = Some(name.to_owned()),
                    other => return Err(format!("[{prefix}.{other}] is not modelled")),
                }
            }
            continue;
        }
        if in_lints {
            let setting: Vec<&str> = line.splitn(2, '=').map(str::trim).collect();
            if setting != ["workspace", "true"] {
                return Err(format!(
                    "[lints]: `{line}` is not modelled (only `workspace = true`)"
                ));
            }
            inherits = true;
            continue;
        }
        let Some(tool) = &tool else { continue };
        let (name, value) = line
            .split_once('=')
            .ok_or_else(|| format!("[{prefix}.{tool}]: cannot read `{line}`"))?;
        let name = name.trim().trim_matches('"').to_owned();
        if name.is_empty()
            || !name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        {
            // A dotted key (`x.level = "warn"`) is a table, not a lint.
            return Err(format!("[{prefix}.{tool}]: `{name}` is not a lint name"));
        }
        let value = value.trim();
        let (level, priority) =
            if let Some(table) = value.strip_prefix('{').and_then(|v| v.strip_suffix('}')) {
                let mut level = None;
                let mut priority = 0;
                // check-cfg holds commas inside its array: take it out first.
                let (plain, cfgs) = match table.split_once("check-cfg") {
                    Some((before, after)) => {
                        let array = after
                            .split_once('[')
                            .and_then(|(_, a)| a.split_once(']'))
                            .ok_or_else(|| {
                                format!("[{prefix}.{tool}] {name}: cannot read check-cfg")
                            })?;
                        (format!("{before}{}", array.1), Some(array.0.to_owned()))
                    }
                    None => (table.to_owned(), None),
                };
                if let Some(cfgs) = cfgs {
                    if name != "unexpected_cfgs" {
                        return Err(format!(
                            "[{prefix}.{tool}] {name}: check-cfg outside unexpected_cfgs"
                        ));
                    }
                    for cfg in quoted_strings(&cfgs) {
                        let inner = cfg
                            .strip_prefix("cfg(")
                            .and_then(|c| c.strip_suffix(')'))
                            .filter(|c| c.chars().all(|ch| ch.is_alphanumeric() || ch == '_'))
                            .ok_or_else(|| {
                                format!("check-cfg `{cfg}`: only names without values are modelled")
                            })?;
                        check_cfg.push(inner.to_owned());
                    }
                }
                for part in plain.split(',') {
                    let part = part.trim();
                    if part.is_empty() {
                        continue;
                    }
                    let (key, value) = part
                        .split_once('=')
                        .ok_or_else(|| format!("[{prefix}.{tool}] {name}: cannot read `{part}`"))?;
                    match key.trim() {
                        "level" => level = Some(value.trim().trim_matches('"').to_owned()),
                        "priority" => {
                            priority = value
                                .trim()
                                .parse()
                                .map_err(|_| format!("[{prefix}.{tool}] {name}: bad priority"))?;
                        }
                        other => {
                            return Err(format!("[{prefix}.{tool}] {name}: unknown key `{other}`"));
                        }
                    }
                }
                (
                    level.ok_or_else(|| format!("[{prefix}.{tool}] {name}: no level"))?,
                    priority,
                )
            } else {
                (value.trim_matches('"').to_owned(), 0)
            };
        if !matches!(
            level.as_str(),
            "allow" | "warn" | "deny" | "forbid" | "force-warn"
        ) {
            return Err(format!("[{prefix}.{tool}] {name}: unknown level `{level}`"));
        }
        lints.push(Lint {
            tool: tool.clone(),
            name,
            level,
            priority,
        });
    }
    lints.sort_by(|a, b| (a.priority, &a.tool, &a.name).cmp(&(b.priority, &b.tool, &b.name)));
    check_cfg.sort();
    check_cfg.dedup();
    if inherits && !lints.is_empty() {
        return Err(
            "[lints] workspace = true with [lints.<tool>] tables: Cargo allows one or the other"
                .to_owned(),
        );
    }
    Ok((lints, check_cfg, inherits))
}

/// The module files a source file's `#[path = "..."]` attributes name, relative to the workspace root: `file` is the
/// root-relative path of the source. Each path resolves the way rustc does: against the file's directory, plus, inside
/// an inline `mod name { ... }`, the module's name (and, in a file that is not a crate root or `mod.rs`, the file's
/// stem first). A path that leaves the workspace is an error naming the file.
pub fn path_attributes(file: &str, text: &str) -> Result<Vec<String>, String> {
    let mut dir: Vec<&str> = file.split('/').collect();
    let name = dir.pop().unwrap_or("");
    let mod_rs = matches!(name, "mod.rs" | "main.rs" | "lib.rs")
        || matches!(
            dir.last().copied(),
            Some("tests" | "examples" | "benches" | "bin")
        );
    let stem = name.strip_suffix(".rs").unwrap_or(name);
    let mut out = Vec::new();
    // The inline modules the scan is inside: (name, brace depth outside it).
    let mut inline: Vec<(String, usize)> = Vec::new();
    let mut depth = 0usize;
    for line in text.lines() {
        let code = line.split("//").next().unwrap_or("");
        if let Some(rest) = code.trim().strip_prefix("#[path") {
            let target = rest
                .trim_start()
                .strip_prefix('=')
                .and_then(|r| r.split_once(']').map(|(inside, _)| inside))
                .and_then(|r| r.trim().strip_prefix('"'))
                .and_then(|r| r.strip_suffix('"'))
                .ok_or_else(|| format!("{file}: unreadable path attribute `{}`", code.trim()))?;
            let target = target.replace('\\', "/");
            if target.starts_with('/') {
                return Err(format!("{file}: path `{target}` is absolute"));
            }
            let mut parts = dir.clone();
            if !mod_rs && !inline.is_empty() {
                parts.push(stem);
            }
            parts.extend(inline.iter().map(|(n, _)| n.as_str()));
            for part in target.split('/') {
                match part {
                    "" | "." => {}
                    ".." => {
                        parts.pop().ok_or_else(|| {
                            format!("{file}: path `{target}` leaves the workspace")
                        })?;
                    }
                    other => parts.push(other),
                }
            }
            out.push(parts.join("/"));
        }
        // Track the inline modules: `mod name {` opens one, its closing brace ends it.
        let mut words = code
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .filter(|w| !w.is_empty());
        let mut opening = None;
        while let Some(word) = words.next() {
            if word == "mod"
                && let Some(name) = words.next()
            {
                let after = code
                    .split_once(&format!("mod {name}"))
                    .map_or("", |(_, r)| r);
                if after.trim_start().starts_with('{') {
                    opening = Some(name.to_owned());
                }
            }
        }
        let mut in_string = false;
        let mut prev = ' ';
        for c in code.chars() {
            if c == '"' && prev != '\\' {
                in_string = !in_string;
            } else if !in_string && c == '{' {
                if let Some(name) = opening.take() {
                    inline.push((name, depth));
                }
                depth += 1;
            } else if !in_string && c == '}' {
                depth = depth.saturating_sub(1);
                if inline.last().is_some_and(|(_, d)| *d == depth) {
                    inline.pop();
                }
            }
            prev = c;
        }
    }
    Ok(out)
}

/// The files a source file loads with `include_str!`, `include_bytes!` or `include!` whose argument is a string literal,
/// or `concat!(env!("CARGO_MANIFEST_DIR"), "<literal>")`, relative to the workspace root, each with whether it is
/// source (`include!`). `file` is the root-relative path of the source and `manifest_dir` that of the crate being
/// built; a literal is relative to the file's directory, a `CARGO_MANIFEST_DIR` one to the crate's. Any other argument
/// is not read.
pub fn include_files(
    file: &str,
    manifest_dir: &str,
    text: &str,
) -> Result<Vec<(String, bool)>, String> {
    const MANIFEST: &str = "concat!(env!(\"CARGO_MANIFEST_DIR\"),";
    let mut out = Vec::new();
    for line in text.lines() {
        let code = line.split("//").next().unwrap_or("");
        for (macro_name, source) in [
            ("include_str!(", false),
            ("include_bytes!(", false),
            ("include!(", true),
        ] {
            let mut rest = code;
            while let Some((before, after)) = rest.split_once(macro_name) {
                rest = after;
                // `my_include!(` is another macro.
                if before.ends_with(|c: char| c.is_alphanumeric() || c == '_') {
                    continue;
                }
                let arg = after.trim_start();
                let (base, arg) = match arg.strip_prefix(MANIFEST) {
                    Some(r) => (manifest_dir, r.trim_start()),
                    None => (file.rsplit_once('/').map_or("", |(d, _)| d), arg),
                };
                let Some(literal) = arg.strip_prefix('"') else {
                    continue;
                };
                let Some((target, _)) = literal.split_once('"') else {
                    continue;
                };
                let mut parts: Vec<&str> = base.split('/').filter(|p| !p.is_empty()).collect();
                for part in target.split('/') {
                    match part {
                        "" | "." => {}
                        ".." => {
                            parts.pop().ok_or_else(|| {
                                format!("{file}: path `{target}` leaves the workspace")
                            })?;
                        }
                        other => parts.push(other),
                    }
                }
                out.push((parts.join("/"), source));
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lint_tables_are_read() {
        let text = "[package]\nname = \"x\"\n\n[lints.rust]\nunsafe_op_in_unsafe_fn = \"deny\"\n\
            unexpected_cfgs = { level = \"warn\", check-cfg = ['cfg(loom)', \"cfg(x_y)\"] }\n\n\
            [lints.clippy]\ntodo = { level = \"warn\", priority = -1 }\n\n[features]\na = []\n";
        let (lints, cfgs) = parse_lints(text).unwrap();
        let got: Vec<_> = lints
            .iter()
            .map(|l| {
                (
                    l.tool.as_str(),
                    l.name.as_str(),
                    l.level.as_str(),
                    l.priority,
                )
            })
            .collect();
        assert_eq!(
            got,
            [
                ("clippy", "todo", "warn", -1),
                ("rust", "unexpected_cfgs", "warn", 0),
                ("rust", "unsafe_op_in_unsafe_fn", "deny", 0),
            ]
        );
        assert_eq!(cfgs, ["loom", "x_y"]);
    }

    #[test]
    fn unmodelled_lint_forms_are_refused() {
        for text in [
            "[lints]\nworkspace = true\n",
            "[lints.rust]\nunexpected_cfgs = { level = \"warn\", check-cfg = ['cfg(x, values(\"a\"))'] }\n",
            "[lints.rust]\nx = \"loud\"\n",
            "[lints.rust.unexpected_cfgs]\nlevel = \"warn\"\n",
            "[lints.rust]\nunexpected_cfgs.level = \"warn\"\n",
        ] {
            assert!(parse_lints(text).is_err(), "{text} was accepted");
        }
    }

    #[test]
    fn only_a_target_tables_harness_key_is_refused() {
        for text in [
            "[[test]]\nname = \"t\"\nharness = false\n",
            "[lib]\nharness = false\n",
            "test = [{ name = \"t\", harness = false }]\n",
            "test = [\n  { name = \"a\" },\n  {\n    name = \"t\",\n    harness = false,\n  },\n]\n",
            "test = [\n  { name = \"a]b\" },\n  { name = \"t\", harness = false },\n]\n",
            "[[test]]\nname = \"t\"\n'harness' = false\n",
            "[[test]]\nname = \"t\"\n\"harness\" = false\n",
            "lib = { harness = false }\n",
            "lib.harness = false\n",
            "test.harness = false\n",
            "bench.harness = false\n",
        ] {
            assert!(sets_harness(text), "{text} was accepted");
        }
        for text in [
            "[features]\nharness = []\n",
            "[package]\n# harness = false is not used here\nname = \"x\"\n",
            "[dependencies]\nharness = \"1\"\n",
            "test = [\n  { name = \"a#b\" },\n]\n[features]\nharness = []\n",
            "test = [\"a#]b\"]\n[dependencies]\nharness = \"1\"\n",
            "[package]\ndescription = \"\"\"\n[lib]\nharness = false\n\"\"\"\n",
            "[package]\ndescription = \'\'\'\n[lib]\nharness = false\n\'\'\'\n",
        ] {
            assert!(!sets_harness(text), "{text} was refused");
        }
    }

    #[test]
    fn a_crate_root_holds_no_code_only_without_items_doc_code_or_a_comment_in_an_attribute() {
        assert!(holds_no_code("//! Docs.\n#![no_std]\n"));
        assert!(holds_no_code(""));
        assert!(holds_no_code(
            "/*! Docs. */\n// plain\n#![allow(dead_code)]\n"
        ));
        assert!(holds_no_code("#![cfg_attr(docsrs, feature(doc_cfg))]\n"));
        assert!(!holds_no_code("fn one() {}\n"));
        assert!(!holds_no_code("mod inner;\n"));
        assert!(!holds_no_code("/// outer\n"));
        assert!(!holds_no_code("/** outer */\n"));
        assert!(!holds_no_code("//! ```\n//! assert_eq!(1, 2);\n//! ```\n"));
        assert!(!holds_no_code("//! ~~~\n"));
        assert!(!holds_no_code("//!     let x = 1;\n"));
        assert!(!holds_no_code("/*! ```\n * code\n``` */\n"));
        assert!(!holds_no_code("#![doc = include_str!(\"../README.md\")]\n"));
        assert!(!holds_no_code("#![doc(html_root_url = \"x\")]\n"));
        assert!(!holds_no_code(
            "#![allow(unused /* [ */)]\nfn real() {}\n// ]\n"
        ));
        assert!(!holds_no_code("#![allow(unused // ]\n)]\n"));
        assert!(!holds_no_code(
            "/*!\n * Docs.\n *\n *     assert!(false);\n */\n"
        ));
        assert!(!holds_no_code("//! > ```\n//! assert!(false);\n//! ```\n"));
        assert!(!holds_no_code("//!\tassert!(false);\n"));
    }

    #[test]
    fn path_attributes_resolve_from_the_file() {
        let text = "#[cfg(test)]\n#[path = \"../tests/common/scratch.rs\"]\nmod scratch;\n  #[path=\"x/y.rs\"] mod y;\n";
        assert_eq!(
            path_attributes("p/src/lib.rs", text),
            Ok(vec![
                "p/tests/common/scratch.rs".to_owned(),
                "p/src/x/y.rs".to_owned()
            ])
        );
        assert_eq!(
            path_attributes("p/src/lib.rs", "#[path = \"../../other/x.rs\"]\n"),
            Ok(vec!["other/x.rs".to_owned()])
        );
        let err = path_attributes("p/src/lib.rs", "#[path = \"../../../x.rs\"]\n").unwrap_err();
        assert!(err.contains("p/src/lib.rs") && err.contains("leaves the workspace"));
    }

    #[test]
    fn path_attributes_follow_inline_modules() {
        let text = "mod a {\n    mod b {\n        #[path = \"x.rs\"]\n        mod x;\n    }\n    #[path = \"y.rs\"]\n    mod y;\n}\n#[path = \"z.rs\"]\nmod z;\n";
        // A crate root or mod.rs resolves against its directory plus the module names.
        assert_eq!(
            path_attributes("p/src/lib.rs", text),
            Ok(vec![
                "p/src/a/b/x.rs".to_owned(),
                "p/src/a/y.rs".to_owned(),
                "p/src/z.rs".to_owned()
            ])
        );
        // Any other file adds its stem.
        assert_eq!(
            path_attributes("p/src/net.rs", text),
            Ok(vec![
                "p/src/net/a/b/x.rs".to_owned(),
                "p/src/net/a/y.rs".to_owned(),
                "p/src/z.rs".to_owned()
            ])
        );
    }

    #[test]
    fn included_files_resolve_from_the_file() {
        let text = "static A: &[u8] = include_bytes!(\"../data/a.bin\");\nconst B: &str = include_str!( \"b.txt\" ); // include_str!(\"c\")\nconst C: &str = include_str!(concat!(env!(\"OUT_DIR\"), \"/d\"));\ninclude!(\"gen.rs\");\nconst E: &str = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/data/e.txt\"));\nmy_include!(\"f\");\n";
        let mut got = include_files("p/src/x.rs", "p", text).unwrap();
        got.sort();
        assert_eq!(
            got,
            vec![
                ("p/data/a.bin".to_owned(), false),
                ("p/data/e.txt".to_owned(), false),
                ("p/src/b.txt".to_owned(), false),
                ("p/src/gen.rs".to_owned(), true),
            ]
        );
    }

    #[test]
    fn paths_are_relative_with_forward_slashes() {
        assert_eq!(
            relative("/w/r", "/w/r/example-core/src/lib.rs"),
            Ok("example-core/src/lib.rs".into())
        );
        assert_eq!(
            relative(r"C:\w\r", r"C:\w\r\tools\bazel-gen\src\lib.rs"),
            Ok("tools/bazel-gen/src/lib.rs".into())
        );
        assert!(relative("/w/r", "/w/rx/src/lib.rs").is_err());
    }
}

#[cfg(test)]
mod hub_lockfile_tests {
    use super::hub_lockfile_problem;

    const HUB: &str =
        "crate.from_cargo(\n    name = \"crates\",\n    lockfile = \"//:hub-lock.json\",\n)\n";

    #[test]
    fn the_crate_lock_must_be_the_hubs_lockfile() {
        assert_eq!(hub_lockfile_problem(HUB, "hub-lock.json"), Ok(()));
        let other = hub_lockfile_problem(HUB, "other.json").expect_err("not the hub's file");
        assert!(
            other.contains("other.json") && other.contains("//:hub-lock.json"),
            "{other}"
        );
        let none = hub_lockfile_problem("crate.from_cargo(name = \"crates\")\n", "hub-lock.json")
            .expect_err("a hub with no lockfile");
        assert!(none.contains("no `lockfile"), "{none}");
        // A commented-out lockfile is not the hub's.
        assert!(
            hub_lockfile_problem("# lockfile = \"//:hub-lock.json\",\n", "hub-lock.json").is_err()
        );
        // A subdirectory is a package label.
        // One-line calls, other arguments before it, and the repository-qualified label forms.
        let one_line = "crate.from_cargo(name = \"c\", cargo_lockfile = \"//:Cargo.lock\", lockfile = \"//:hub-lock.json\")\n";
        assert_eq!(hub_lockfile_problem(one_line, "hub-lock.json"), Ok(()));
        assert!(hub_lockfile_problem(one_line, "Cargo.lock").is_err());
        assert_eq!(
            hub_lockfile_problem("lockfile = \"@//:hub-lock.json\",\n", "hub-lock.json"),
            Ok(())
        );
        assert_eq!(
            hub_lockfile_problem("lockfile = \"@@//:hub-lock.json\",\n", "hub-lock.json"),
            Ok(())
        );
        let nested = "lockfile = \"//locks:hub.json\",\n";
        assert_eq!(hub_lockfile_problem(nested, "locks/hub.json"), Ok(()));
    }
}
