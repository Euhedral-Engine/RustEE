//! The feature resolver for workspace crates, its feature worlds (production, testing, device testing, device production) and the per-test variants (build/module/bazel-gen/README.md).
//!
//! A world is one consistent choice of features for every member. Resolution follows Cargo's resolver for first-party
//! crates: a selected member gets its `default` feature (and the world's extras), every active dependency edge requests
//! its `features` (and `default` unless `default-features = false`), `dep:x` turns on an optional dependency, `x/f` turns
//! on `x` and its feature `f`, and dev-dependencies count only for the selected members and only when the world builds
//! tests. Third-party crates are `crate_universe`'s: the resolver only records which optional ones are on.

use std::collections::{BTreeMap, BTreeSet};

use crate::cfg::Applies;
use crate::config::Config;
use crate::model::{Dep, DepKind, Workspace};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum World {
    /// Each member's defaults, no dev-dependencies: what a consumer of the crate gets.
    Production,
    /// `cargo test --workspace`: defaults plus every member's dev-dependency features.
    Testing,
    /// Testing plus the device feature (`[device] feature`, `cuda`) on every member that has it.
    CudaTesting,
    /// Production plus the device feature on every member that has it (`[device] production = true`): libraries and
    /// binaries only, no tests.
    CudaProduction,
    /// The testing world plus the `features` one package's tests ask for (index into [`variants`]'s result): the
    /// library copies only where they differ from the testing world's, and that package's tests that ask for them.
    Variant(u16),
}

impl World {
    pub fn builds_tests(self) -> bool {
        !matches!(self, World::Production | World::CudaProduction)
    }

    /// The world whose targets this world's are compared with: a library whose features and dependency targets equal the
    /// base's uses the base's target. `None` for the production world.
    pub fn base(self) -> Option<World> {
        match self {
            World::Production => None,
            World::Testing | World::CudaProduction => Some(World::Production),
            World::CudaTesting | World::Variant(_) => Some(World::Testing),
        }
    }

    /// The slot of the world's suffix for a crate of another module ([`Config::external_worlds`]): a variant links the
    /// testing world's crates.
    pub fn slot(self) -> usize {
        match self {
            World::Production => 0,
            World::Testing | World::Variant(_) => 1,
            World::CudaTesting => 2,
            World::CudaProduction => crate::config::DEVICE_PRODUCTION_SLOT,
        }
    }

    /// Whether the configuration has a device world: a member or a crate of another module takes part. A `[device]` alone
    /// (a third-party crate resolved with the feature) builds none.
    pub fn has_device_world(config: &Config) -> bool {
        config
            .device
            .as_ref()
            .is_some_and(|d| d.member.is_some() || !config.external.is_empty())
    }

    /// The worlds the configuration builds, but for the variants: the device world only with a `[device]` that has one,
    /// the device-production world only with `production = true`.
    pub fn built(config: &Config) -> Vec<World> {
        let mut built = vec![World::Production, World::Testing];
        if World::has_device_world(config) {
            built.push(World::CudaTesting);
            if config.device.as_ref().is_some_and(|d| d.production) {
                built.push(World::CudaProduction);
            }
        }
        built
    }

    /// The last world that builds tests: the one with the device feature when there is one.
    pub fn last_test(config: &Config) -> World {
        if World::has_device_world(config) {
            World::CudaTesting
        } else {
            World::Testing
        }
    }

    /// The suffix of a fixed world's library targets (`_testing`, `_cuda_testing`, `_cuda`). A variant's is
    /// [`Variant::suffix`].
    pub fn lib_suffix(self, config: &Config) -> String {
        match self {
            World::Production => String::new(),
            World::Testing => "_testing".to_owned(),
            World::CudaTesting => format!("_{}_testing", device_feature(config)),
            World::CudaProduction => format!("_{}", device_feature(config)),
            World::Variant(_) => unreachable!("a variant's suffix is its own"),
        }
    }

    /// The infix of the world's test targets (`unit_test`, `unit_cuda_test`).
    pub fn test_infix(self, config: &Config) -> String {
        match self {
            World::CudaTesting => format!("_{}", device_feature(config)),
            _ => String::new(),
        }
    }
}

fn device_feature(config: &Config) -> &str {
    config
        .device
        .as_ref()
        .map(|d| d.feature.as_str())
        .expect("the device world exists only with a [device]")
}

/// One package's tests that ask for the same features: the testing world plus those features on the package, resolved
/// through Cargo's rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variant {
    pub package: String,
    /// Sorted, without duplicates.
    pub features: Vec<String>,
    /// The tests (integration test targets of `package`) that ask for these features.
    pub tests: Vec<String>,
    /// The features joined with `_` (a `-` as `_`), after the package's name when another package asks for the same set:
    /// the name of the variant's targets.
    pub tag: String,
}

impl Variant {
    /// The tests and the key that ask for the variant's features, for a refusal.
    pub fn describe(&self) -> String {
        format!(
            "the features {:?} of {}'s test{} {} (`features` in [package.metadata.bazel.test.<name>])",
            self.features,
            self.package,
            if self.tests.len() == 1 { "" } else { "s" },
            self.tests
                .iter()
                .map(|t| format!("`{t}`"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }

    /// The suffix of the variant's library, build script and binary targets (`_testing_<tag>`).
    pub fn suffix(&self) -> String {
        format!("_testing_{}", self.tag)
    }
}

/// The variants the tests' `features` ask for, in package then feature order; `World::Variant(i)` is `result[i]`. Refuses a
/// feature the package does not declare, a device feature, and two feature sets that would name their targets alike.
pub fn variants(ws: &Workspace) -> Result<Vec<Variant>, String> {
    let device = ws.config.device.as_ref();
    let mut found: BTreeMap<(String, Vec<String>), Vec<String>> = BTreeMap::new();
    for package in &ws.packages {
        for ((section, test), extras) in &package.extras {
            if section != "test" || extras.features.is_empty() {
                continue;
            }
            let here = format!(
                "{}'s [package.metadata.bazel.test.{test}] `features`",
                package.name
            );
            for feature in &extras.features {
                if let Some(device) = device
                    && device.all_features().any(|f| f == feature)
                {
                    return Err(format!(
                        "{here} lists the device feature `{feature}`: the device world already builds the tests with it and \
                         tags them `gpu`; a test that needs the card and another feature is not modelled"
                    ));
                }
                if !package.features.contains_key(feature) {
                    return Err(format!(
                        "{here} lists `{feature}`, which {} does not declare",
                        package.name
                    ));
                }
            }
            found
                .entry((package.name.clone(), extras.features.clone()))
                .or_default()
                .push(test.clone());
        }
    }
    let join = |features: &[String]| {
        features
            .iter()
            .map(|f| f.replace('-', "_"))
            .collect::<Vec<_>>()
            .join("_")
    };
    let mut out: Vec<Variant> = Vec::new();
    for ((package, features), tests) in &found {
        let tag = join(features);
        // Two packages that ask for the same features have different worlds: the package's name tells them apart.
        let shared = found.keys().filter(|(_, other)| other == features).count() > 1;
        let tag = if shared {
            format!("{}_{tag}", package.replace('-', "_"))
        } else {
            tag
        };
        if let Some(earlier) = out.iter().find(|v| v.tag == tag) {
            return Err(format!(
                "the `features` of {package}'s tests ({features:?}) and of {}'s ({:?}) both name their targets \
                 `_testing_{tag}` (the features joined with `_`, after the package's name when two packages ask for the \
                 same set): ask for a different set or rename a feature or package",
                earlier.package, earlier.features
            ));
        }
        out.push(Variant {
            package: package.clone(),
            features: features.clone(),
            tests: tests.clone(),
            tag,
        });
    }
    Ok(out)
}

/// The features and optional dependencies one resolution turned on.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Resolved {
    /// Every package the selected members reach, with its features (possibly none).
    pub features: BTreeMap<String, BTreeSet<String>>,
    /// The optional dependencies turned on, by package.
    pub optional: BTreeMap<String, BTreeSet<String>>,
    /// The features requested of crates of other modules (`[external.crates]`), by crate: the world those crates are
    /// taken from has to have them. A renamed dependency is under its key and under its package name.
    pub external: BTreeMap<String, BTreeSet<String>>,
    /// The features requested of every third-party crate (not a member), by package name, on any active edge: Cargo
    /// unifies them, so the crate links with all of them.
    pub third_party: BTreeMap<String, BTreeSet<String>>,
    /// The features each member is asked for on a build-dependency edge, with whether `default` is among them. Cargo
    /// (resolver 2) builds a build-dependency apart from the normal build, so these never join `features`.
    pub build_requests: BTreeMap<String, (bool, BTreeSet<String>)>,
    roots: BTreeSet<String>,
    dev: bool,
}

impl Resolved {
    pub fn features_of(&self, package: &str) -> Vec<String> {
        self.features
            .get(package)
            .map(|f| f.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// Whether any member resolves `feature`.
    pub fn has_any(&self, feature: &str) -> bool {
        self.features.values().any(|f| f.contains(feature))
    }

    pub fn has(&self, package: &str, feature: &str) -> bool {
        self.features
            .get(package)
            .is_some_and(|f| f.contains(feature))
    }

    /// Whether `dep` of `package` is part of the build in this resolution (optional ones only when turned on). A
    /// dev-dependency is on only for a selected member in a world that builds tests.
    pub fn dep_on(&self, package: &str, dep: &Dep) -> bool {
        let kind_on = match dep.kind {
            DepKind::Normal | DepKind::Build => true,
            DepKind::Dev => self.dev && self.roots.contains(package),
        };
        kind_on
            && (!dep.optional
                || self
                    .optional
                    .get(package)
                    .is_some_and(|o| o.contains(dep.key())))
    }
}

struct Resolver<'a> {
    ws: &'a Workspace,
    out: Resolved,
}

impl Resolver<'_> {
    fn package(&self, name: &str) -> Result<&crate::model::Package, String> {
        self.ws
            .package(name)
            .ok_or_else(|| format!("{name} is not a workspace member"))
    }

    fn deps_in_build<'b>(
        &self,
        package: &'b crate::model::Package,
    ) -> impl Iterator<Item = &'b Dep> + use<'b> {
        let dev = self.out.dev && self.out.roots.contains(&package.name);
        package.deps.iter().filter(move |d| {
            (d.kind != DepKind::Dev || dev) && d.applies != Applies::On(Vec::new())
        })
    }

    fn activate(&mut self, name: &str) -> Result<(), String> {
        if self.out.features.contains_key(name) {
            return Ok(());
        }
        self.out.features.insert(name.to_owned(), BTreeSet::new());
        let package = self.package(name)?;
        let deps: Vec<Dep> = self
            .deps_in_build(package)
            .filter(|d| !d.optional)
            .cloned()
            .collect();
        for dep in deps {
            self.edge(&dep)?;
        }
        Ok(())
    }

    /// An active dependency edge: a member gets the edge's features.
    fn edge(&mut self, dep: &Dep) -> Result<(), String> {
        let Some(member) = &dep.member else {
            self.out
                .third_party
                .entry(dep.name.clone())
                .or_default()
                .extend(dep.features.iter().cloned());
            if let Some(key) = self.ws.config.external_key(dep) {
                // Under the entry's key and under the package: `[device] external` names either.
                for name in [key, dep.name.as_str()] {
                    self.out
                        .external
                        .entry(name.to_owned())
                        .or_default()
                        .extend(dep.features.iter().cloned());
                }
            }
            return Ok(());
        };
        if dep.kind == DepKind::Build {
            self.request_build(member, dep.default_features, &dep.features);
            return Ok(());
        }
        self.activate(member)?;
        if dep.default_features {
            self.feature(member, "default", true)?;
        }
        for feature in &dep.features {
            self.feature(member, feature, false)?;
        }
        Ok(())
    }

    /// Notes what a build-dependency edge asks of `member`, apart from the world's features.
    fn request_build<'b>(
        &mut self,
        member: &str,
        default: bool,
        features: impl IntoIterator<Item = &'b String>,
    ) {
        let asked = self
            .out
            .build_requests
            .entry(member.to_owned())
            .or_default();
        asked.0 |= default;
        asked.1.extend(features.into_iter().cloned());
    }

    fn optional(&mut self, package: &str, dep_name: &str) -> Result<(), String> {
        let first = self
            .out
            .optional
            .entry(package.to_owned())
            .or_default()
            .insert(dep_name.to_owned());
        if !first {
            return Ok(());
        }
        let pkg = self.package(package)?;
        let deps: Vec<Dep> = self
            .deps_in_build(pkg)
            .filter(|d| d.optional && d.key() == dep_name)
            .cloned()
            .collect();
        if deps.is_empty() && !pkg.deps.iter().any(|d| d.optional && d.key() == dep_name) {
            return Err(format!("{package} has no optional dependency {dep_name}"));
        }
        for dep in deps {
            self.edge(&dep)?;
        }
        Ok(())
    }

    /// Turns on `feature` of the active member `package`. `default` may be absent (`if_exists`).
    fn feature(&mut self, package: &str, feature: &str, if_exists: bool) -> Result<(), String> {
        let pkg = self.package(package)?;
        let Some(entries) = pkg.features.get(feature).cloned() else {
            if if_exists && feature == "default" {
                return Ok(());
            }
            return Err(format!("{package} has no feature `{feature}`"));
        };
        let set = self.out.features.entry(package.to_owned()).or_default();
        if !set.insert(feature.to_owned()) {
            return Ok(());
        }
        for entry in entries {
            if let Some(dep) = entry.strip_prefix("dep:") {
                self.optional(package, dep)?;
            } else if entry.contains("?/") {
                return Err(format!(
                    "{package} feature `{feature}` has the weak entry `{entry}`: weak dependency features are not modelled"
                ));
            } else if let Some((dep_name, dep_feature)) = entry.split_once('/') {
                let pkg = self.package(package)?;
                let deps: Vec<Dep> = self
                    .deps_in_build(pkg)
                    .filter(|d| d.key() == dep_name)
                    .cloned()
                    .collect();
                if !pkg.deps.iter().any(|d| d.key() == dep_name) {
                    return Err(format!(
                        "{package} feature `{feature}` names `{entry}`, but {package} has no dependency {dep_name}"
                    ));
                }
                for dep in deps {
                    if dep.member.is_none()
                        && let Some(key) = self.ws.config.external_key(&dep)
                    {
                        if dep.optional {
                            self.optional(package, dep_name)?;
                        }
                        for name in [key, dep.name.as_str()] {
                            self.out
                                .external
                                .entry(name.to_owned())
                                .or_default()
                                .insert(dep_feature.to_owned());
                        }
                        self.out
                            .third_party
                            .entry(dep.name.clone())
                            .or_default()
                            .insert(dep_feature.to_owned());
                        continue;
                    }
                    let Some(member) = &dep.member else {
                        return Err(format!(
                            "{package} feature `{feature}` sets the third-party feature `{entry}`: not modelled \
                             (it needs a crate.annotation in MODULE.bazel and a generator change; a crate of another \
                             Bazel module goes in [external.crates] of bazel_gen.toml)"
                        ));
                    };
                    if dep.optional {
                        self.optional(package, dep_name)?;
                        // As in Cargo, `x/f` also turns on a feature named `x`, the implicit one or a declared one.
                        if self.package(package)?.features.contains_key(dep_name) {
                            self.feature(package, dep_name, false)?;
                        }
                    }
                    if dep.kind == DepKind::Build {
                        self.request_build(member, false, [&dep_feature.to_owned()]);
                    } else {
                        self.feature(member, dep_feature, false)?;
                    }
                }
            } else {
                self.feature(package, &entry, false)?;
            }
        }
        Ok(())
    }
}

/// Resolves the features of everything `roots` reach, each root with `default` plus its `extras`; `dev` counts the roots'
/// dev-dependencies.
pub fn resolve(
    ws: &Workspace,
    roots: &[&str],
    extras: &dyn Fn(&str) -> Vec<String>,
    dev: bool,
) -> Result<Resolved, String> {
    let mut resolver = Resolver {
        ws,
        out: Resolved {
            roots: roots.iter().map(|r| (*r).to_owned()).collect(),
            dev,
            ..Resolved::default()
        },
    };
    for root in roots {
        resolver.activate(root)?;
    }
    for root in roots {
        resolver.feature(root, "default", true)?;
        for extra in extras(root) {
            resolver.feature(root, &extra, false)?;
        }
    }
    Ok(resolver.out)
}

/// Refuses a build-dependency member that Cargo would build with features the world's target of it lacks. Cargo builds
/// the build-dependency tree apart from the normal one (resolver 2), so those features must not join the world's; the
/// build script links the world's target of the member, so it has to have them already.
fn check_build_features(ws: &Workspace, world: &Resolved, name: &str) -> Result<(), String> {
    let mut tree = Resolver {
        ws,
        out: Resolved {
            build_requests: world.build_requests.clone(),
            ..Resolved::default()
        },
    };
    loop {
        let before = tree.out.build_requests.clone();
        for (member, (default, features)) in &before {
            tree.activate(member)?;
            if *default {
                tree.feature(member, "default", true)?;
            }
            for feature in features {
                tree.feature(member, feature, false)?;
            }
        }
        if tree.out.build_requests == before {
            break;
        }
    }
    for (member, wanted) in &tree.out.features {
        let missing: Vec<&String> = wanted.iter().filter(|f| !world.has(member, f)).collect();
        if !missing.is_empty() {
            return Err(format!(
                "{member} is a build-dependency built with the features {missing:?}, which its normal build in the {name} world \
                 lacks: Cargo builds a build-dependency apart from the normal build (resolver 2) and the generator links one \
                 target per world, so it cannot give the build script those features without giving them to the normal \
                 build too. Make the {member} normal build in that world have them: put them in its `default` when every world \
                 may have them, or add a dev-dependency on {member} with those features (for the testing worlds), or put them \
                 in {member}'s own device feature (a device feature never goes in `default`); `{member}/<feature>` on the \
                 build-dependency edge's own feature does not give them to the normal build; or \
                 make the build script not need them"
            ));
        }
    }
    Ok(())
}

/// Refuses a testing-base resolution (`what` names it) that turns a device feature on for the device member or for a crate of
/// another module: `cargo test --workspace` would link the device build of either, but the testing world links the member's
/// build and the other module's `_testing` label without the feature. The device world builds those tests.
fn check_testing_device(ws: &Workspace, resolved: &Resolved, what: &str) -> Result<(), String> {
    let Some(device) = ws.config.device.as_ref() else {
        return Ok(());
    };
    let opened = device
        .member
        .iter()
        .filter(|m| device.all_features().any(|f| resolved.has(m, f)))
        .chain(ws.config.external.keys().filter(|c| {
            device.all_features().any(|f| {
                resolved
                    .external
                    .get(*c)
                    .is_some_and(|features| features.contains(f))
            })
        }))
        .next();
    match opened {
        Some(opened) => Err(format!(
            "{what} resolves {opened} with a device feature: a dependency would build it with the device backend, but the \
             testing world links its build without. Remove that feature request; the {} testing world builds those tests",
            device.feature
        )),
        None => Ok(()),
    }
}

/// The features of every member in `variant`'s world: the testing world's resolution with the variant's features on its
/// package. Refuses what the testing world cannot link: a device feature on the device member or a crate of another module,
/// a feature asked of a crate of another module that the testing world does not ask (the `_testing` label has the features
/// the testing world's requests chose), and a third-party crate the variant turns on that `Cargo.lock` does not have.
pub fn resolve_variant(
    ws: &Workspace,
    variant: &Variant,
    testing: &Resolved,
) -> Result<Resolved, String> {
    let members: Vec<&str> = ws.packages.iter().map(|p| p.name.as_str()).collect();
    let extras = |name: &str| -> Vec<String> {
        if name == variant.package {
            variant.features.clone()
        } else {
            Vec::new()
        }
    };
    let here = variant.describe();
    let resolved = resolve(ws, &members, &extras, true)?;
    check_build_features(ws, &resolved, &format!("variant {:?}", variant.features))?;
    check_testing_device(ws, &resolved, &here)?;
    for (krate, features) in &resolved.external {
        let known = testing.external.get(krate);
        if let Some(feature) = features
            .iter()
            .find(|f| !known.is_some_and(|k| k.contains(*f)))
        {
            return Err(format!(
                "{here} ask the crate of another module `{krate}` for the feature `{feature}`, which the testing world does \
                 not ask: a variant links the crate's testing-world label (`[external.worlds] testing`), which has the \
                 features the testing world's requests chose, so the variant cannot have `{feature}`"
            ));
        }
    }
    if !ws.lock_graph.is_empty() {
        for krate in resolved.third_party.keys() {
            let new = !testing.third_party.contains_key(krate);
            let hub = !ws.config.external.contains_key(krate);
            if new && hub && !ws.lock_graph.iter().any(|n| n.name == *krate) {
                return Err(format!(
                    "{here} turn on the third-party crate `{krate}`, which Cargo.lock does not have: nothing locked it. Add it \
                     as a dependency with `default-features = false` to a non-published workspace member that the hub's \
                     `manifests` list, then run `cargo update` (README, \"Optional third-party crates\"; C11)"
                ));
            }
            let lacking: Vec<&String> = match &ws.locked {
                Some(locked) if hub => locked.features.get(krate).map_or_else(Vec::new, |have| {
                    resolved.third_party[krate]
                        .iter()
                        .filter(|f| !have.contains(*f))
                        .collect()
                }),
                _ => Vec::new(),
            };
            if !lacking.is_empty() {
                return Err(format!(
                    "{here} link the hub's `{krate}`, which is built without the features {lacking:?} that the variant's edge \
                     asks for: the hub would give the variant the wrong crate. Add the crate with the edge's own \
                     `default-features` and `features` to a non-published workspace member that the hub's `manifests` \
                     list and repin (README, \"Optional third-party crates\"; C11)"
                ));
            }
            if new
                && hub
                && let Some(locked) = &ws.locked
                && !locked.features.contains_key(krate)
            {
                return Err(format!(
                    "{here} turn on the third-party crate `{krate}`, which the crate hub's lock ([root] crate_lock) does not \
                     have: crate_universe leaves an optional dependency out of the hub when nothing enables it, so \
                     `@{}//:{krate}` would not exist. Add the crate with `default-features = false` to a non-published \
                     workspace member that the hub's `manifests` list and repin (README, \"Optional third-party \
                     crates\"; C11)",
                    ws.config.crates
                ));
            }
        }
    }
    Ok(resolved)
}

/// The features of every member in `world`.
pub fn resolve_world(ws: &Workspace, world: World) -> Result<Resolved, String> {
    let device = ws.config.device.as_ref();
    if let Some(member) = device.and_then(|d| d.member.as_deref()) {
        let feature = &device.expect("a member is a device's").feature;
        if !ws
            .package(member)
            .is_some_and(|p| p.features.contains_key(feature.as_str()))
        {
            // The tags and the testing-world refusal look for this feature by name: without it they would pass silently.
            return Err(format!(
                "no member {member} with the feature `{feature}`: the generator finds the device backend by that name \
                 ([device] in bazel_gen.toml); update it with the rename"
            ));
        }
    }
    let members: Vec<&str> = ws.packages.iter().map(|p| p.name.as_str()).collect();
    let extras = |name: &str| -> Vec<String> {
        let Some(device) = device else {
            return Vec::new();
        };
        // The device-production world ships: its device feature only, since the `also` features are test features.
        let features: Vec<&str> = match world {
            World::CudaTesting => device.all_features().collect(),
            World::CudaProduction => vec![device.feature.as_str()],
            _ => return Vec::new(),
        };
        features
            .into_iter()
            .filter(|f| {
                ws.package(name)
                    .is_some_and(|p| p.features.contains_key(*f))
            })
            .map(str::to_owned)
            .collect()
    };
    let resolved = resolve(ws, &members, &extras, world.builds_tests())?;
    check_build_features(ws, &resolved, &format!("{world:?}"))?;
    if world == World::Testing {
        check_testing_device(ws, &resolved, "the testing world")?;
    }
    // A declared device feature that nothing resolves is a stale declaration: the tags would never fire. The last world
    // built is the one that has it (the device world, else the testing world).
    if world == World::last_test(&ws.config)
        && let Some(device) = device
        && let Some(dead) = device.all_features().find(|f| {
            !(resolved.has_any(f)
                || resolved.third_party.values().any(|t| t.contains(*f))
                || ws
                    .locked
                    .as_ref()
                    .is_some_and(|l| l.features.values().any(|t| t.contains(*f))))
        })
    {
        return Err(format!(
            "[device] declares the feature `{dead}`, but no crate of the workspace or of its dependencies is resolved with \
             it in the {} world: the declaration is stale (remove it, or the dependency's feature was dropped)",
            if world == World::CudaTesting {
                "device"
            } else {
                "testing"
            },
        ));
    }
    if world == World::Production {
        // One consistent world: every member a member reaches when built alone must have the features it has with all of
        // them built, since both link the same target. An empty `default` turns on nothing, so it may differ.
        let effective = |package: &str, resolved: &Resolved| -> Vec<String> {
            let empty_default = ws
                .package(package)
                .and_then(|p| p.features.get("default"))
                .is_some_and(Vec::is_empty);
            resolved
                .features_of(package)
                .into_iter()
                .filter(|f| !(empty_default && f == "default"))
                .collect()
        };
        for member in &members {
            let alone = resolve(ws, &[member], &|_| Vec::new(), false)?;
            for reached in alone.features.keys() {
                if effective(reached, &alone) != effective(reached, &resolved) {
                    return Err(format!(
                        "{reached}'s production features differ with every member built ({:?}) and with {member} \
                         built alone ({:?}): a member's normal dependency turns on a feature of another; not modelled",
                        resolved.features_of(reached),
                        alone.features_of(reached),
                    ));
                }
            }
        }
    }
    Ok(resolved)
}
