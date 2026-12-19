# How the trust is checked

- `tests/verus-trusted.toml` lists every trusted item by source file and spelling, with its reason, and pins the hash of
  each file derived from Verus. The workspace test `verus_trust` (`tests/verus_trust.rs`, run by `cargo test -p euhedral-hashing --test verus_trust`)
  scans every source of the workspace and fails on a use not listed, on a count that differs and on a listed use that
  is gone, and on any use outside `euhedral-weak-memory` of the names only it may use. It also counts every `verus_keep_ghost` and
  `feature = "verus"` cfg. Code only a plain build compiles is refused when it holds a `fn` (wherever its verified
  twin is), when it is a module of more than `type X = ();` aliases, a whole file, a statement or any item but a `use`,
  module, impl, trait or macro call, when it is an impl or trait whose body is not empty, and in any `cfg_attr` or
  `cfg!` of Verus; each other such item is listed by its header in a `[[plain_only]]` table, with its reason. These
  rules fix what a module, `use`, impl or trait may hold, so its `[[cfg]]` row below carries no hash; any other item
  (a macro call, say) keeps its hash.
- The same test holds the build-divergence allow-list, the check that a plain build compiles what Verus checked. In
  every file under `src/` of a crate whose manifest has `[package.metadata.verus]`, each `cfg`, `cfg_attr` and `cfg!`,
  each `macro_rules!` and each macro call is listed in `tests/verus-trusted.toml`: a `[[cfg]]` row by the attribute and
  the header of what it gates, with the SHA-256 of the whole gated item (of the function around a `cfg!`, of the file
  for an inner attribute), a `[[macro_rules]]` row by name and the SHA-256 of the definition, a `[[macro_call]]` row by
  the called path. In a file that also holds verified code (a `verus!` block or a `#[verus_verify]` item), each other
  item that is outside `verus!` and lacks `#[verus_verify]` (Verus compiles it and does not verify it, as with the
  count's `Default` and the guard's `Drop`) is an `[[unverified]]` row: its header and the SHA-256 of the whole item. A `mod x;` is
  such an item, and the file it names (under the folders of any inline modules around it) is read the same way, since
  a child module reaches its parent's private items. Anything unlisted fails, and so does a gated item or a macro whose text changed, so each new or
  edited difference between the builds is reviewed. A `cfg_attr` that sets a `path` or a `cfg` is refused (the item
  would not be what its header shows), and so are a build script in such a crate and a `verus` feature that turns on
  more than optional dependencies and the `verus` feature of another verified crate. Every macro these files call
  must come from Rust's crates, Verus's, or a verified crate (whose `macro_rules!` the scan pins): it refuses
  `#[macro_use]`, an `extern crate` under another name, a `use` that binds one of those crates' names to another
  path, a `use` that binds a name the files call as a macro under another name, and a glob import, a `use` of
  a called macro name or a macro call by path whose root is any other crate. Attribute macros and derives are macros
  too: an attribute or derive named by one segment must be one of Rust's or Verus's built-in ones (the `ATTRIBUTES`
  and `DERIVES` lists, which a `use` from another crate may not shadow), and one named by a path must start at an
  allowed root or a tool (`verifier`, `clippy`, `rustfmt`). It reads source text: a dependency built
  differently is outside it. The CI `verus` job verifies both crates once, with `--release`: the
  proof covers the release build, and what a debug build adds under `cfg(debug_assertions)` is out of its scope.
- `scripts/verus/verus-vir-trusted.toml` lists the same trust by module, as Verus saw the code after macro expansion and name
  resolution. The CI `verus` job verifies each crate with `--log vir` and runs `scripts/verus/vir_trust.py` on the logs
  (of every crate the list names, every crate logged and every workspace crate whose manifest sets `verify = true`; one
  with no row fails), which counts every external body, external specification (of another crate's function too, under
  the crate that wrote it), `assume`, `Objective` impl, relaxed ordering, view made from nothing and function Verus
  compiles without verifying in or below a module that holds a verified function (`external_fn`), per module and
  per item that holds it (`Objective` impls per module only: the VIR names them by number), and fails on any
  difference from the list or on a missing or empty log. A renamed import, a macro or an attribute-style function
  cannot hide a use from it. Items are keyed by their path below the module (`impl&%2::enter`), so a new impl ahead
  of others renumbers rows. What it cannot see, the text scan counts per file: a trusted spelling inside an external
  body (every token of a file is counted, a relaxed ordering only in a file Verus reads, which a file with an external
  body is), and the type of each `Objective` impl (an `[[objective_for]]` table per type, so swapping one type for
  another fails).
- `scripts/verus/objective_audit.py` checks that every vstd and workspace type that can hold a permission or a view is
  classified in `scripts/verus/objective-audit.txt`, and that no crate but `euhedral-weak-memory` writes an `Objective` impl by hand, under any
  imported name. It reads type declarations by pattern, so it is a review aid: the compiler's `Objective` bound is the
  guard.
- The Cargo manifests may tell cargo-verus only `verify = true` (`verus_trust` checks it): its `trusted_crates`
  setting would build a crate without verifying it.

This file is not read by Verus. Verus has no file that states what a crate proves or trusts: cargo-verus (the release
pinned in `scripts/ci/verus-version`) reads only the `[package.metadata.verus]` and `[workspace.metadata.verus]` tables
of the Cargo manifests (its `cargo-verus/src/metadata.rs`), whose settings say which crates to verify and which to
trust unverified. What is trusted is what the checks above count.
