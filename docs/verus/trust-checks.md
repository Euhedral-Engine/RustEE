# How the trust is checked

Proven code is validated at its edges and trusted inside. The workspace test `verus_trust` (`tests/verus_trust.rs`,
run by `cargo test -p euhedral-hashing --test verus_trust`) checks the axioms below, each the simplest way that is
sound: it accepts a short allowed set and refuses the rest, so it may refuse harmless code (a reviewed change to a list
fixes that) but accepts nothing outside the lists. Each failure names its axiom. `tests/verus-trusted.toml` classes
the crates and files and lists every trusted item with its reason.

A `[[crate]]` row classes each workspace crate, and each dependency of a crate with proven or trusted code: proven
(every source file is proven), partly (the files its `[[file]]` rows list are proven), trusted or plain. A `[[file]]`
row classes a file of a partly crate: proven, or trusted and pinned by its SHA-256. Anything unclassified fails.
`euhedral-hashing` is trusted: a pure function with no concurrency and no dependencies, whose proof would check only
its arithmetic. Trusted does not open it to proven files: A2 and A3 still refuse its paths and macros.

| Axiom | Check |
| --- | --- |
| A1 Crates | A proven, partly or trusted crate has only listed manifest tables, no build script, no feature but `verus`, and only classified dependencies (a proven or trusted crate: only proven or trusted ones, each pinned with `=` or by path); only a proven or partly crate is verified, and `verify = true` is the only Verus setting a manifest may give. |
| A2 Paths | In a proven file each `use` and each path from a crate root starts at `crate`, `self` or `super` and lands in a proven or trusted file, or starts at an inline module of the file, `core`, a Verus crate or a proven crate; no `extern crate`; each `mod x;` is a proven or trusted file. |
| A3 Names | In a proven file each macro, attribute and derive is on the lists (`A3_MACROS` plus the `macro_rules!` of proven files, `A3_ATTRIBUTES`, `verifier::` with `A3_VERIFIER`, `A3_DERIVES`); a crate with proven code has no `#[macro_use]`, and no `macro_rules!` outside its proven files takes a listed name. |
| A4 Build conditions | A proven file tests only `verus_keep_ghost`, `not(verus_keep_ghost)`, `not(doc)` and a target's atomics, has no `cfg!`, `#![cfg]` or `cfg_attr` that sets a `path` or `cfg`, and gates to Verus only a `use`, a `mod x;`, a trait, a function, a `const _` or an `Objective` impl. So that no name resolves differently in the two builds, a `use` only one build compiles is a glob from `crate`, `self`, `super`, a proven crate or an inline module (a name two globs share is an error rustc reports), a module, trait or function only one build declares is named in its crate's proven files only inside items of that build, and no proven or trusted file declares or imports a name of the prelude, a primitive type or a crate outside an impl, trait or function body. |
| A5 Sources | A proven file has no `#[path]`, `include!`, `include_str!`, `include_bytes!`, `env!` or `option_env!`, and no file takes in a proven or trusted file or one the scan does not read. |
| A6 Items | In a proven file each item Verus does not verify (outside `verus!` and `#[verus_verify]`, or marked `external` or `external_body`) is an `[[unverified]]` row with the SHA-256 of the whole item, each `macro_rules!` a `[[macro_rules]]` row with its SHA-256; a trusted file keeps its pinned SHA-256; Verus code is only in proven files. |
| A7 Plain-only code | Code only a plain build compiles (under a negated Verus `cfg`) is a `use`, a module of only `type X = ();` aliases and empty traits and impls, or an impl or trait with an empty body, never a function or a macro call, and each such item is a `[[plain_only]]` row; no `cfg!` or `cfg_attr` of Verus. |
| A8 Trusted base | Each trusted construct (assumption, external body or specification, objective declaration, relaxed ordering) is counted per file in `[[trusted]]`, each `Objective` impl's type in `[[objective_for]]`, each vendored file pinned in `[[vendored]]`; outside `euhedral-weak-memory` no file names what only it may use; the VIR list below counts the same trust by module. |

The scan reads source text. Inside a body Verus verifies, the calls, types and trait impls are Verus's to check: Verus
refuses a call from verified code to a function it neither verified nor was given a specification for, and each
specification it was given is counted (A8). Only the release build is proven: the CI `verus` job verifies with
`--release`, and what a debug build adds under `cfg(debug_assertions)` is out of scope.

- `scripts/verus/verus-vir-trusted.toml` lists the same trust by module, as Verus saw the code after macro expansion and
  name resolution. The CI `verus` job verifies each crate with `--log vir` and runs `scripts/verus/vir_trust.py` on the
  logs (of every crate the list names, every crate logged and every workspace crate whose manifest sets
  `verify = true`; one with no row fails), which counts every external body, external specification (of another
  crate's function too, under the crate that wrote it), `assume`, `Objective` impl, relaxed ordering, view made from
  nothing and function Verus compiles without verifying in or below a module that holds a verified function
  (`external_fn`), per module and per item that holds it (`Objective` impls per module only: the VIR names them by
  number), and fails on any difference from the list or on a missing or empty log. Items are keyed by their path below
  the module (`impl&%2::enter`), so a new impl ahead of others renumbers rows.
- `scripts/verus/objective_audit.py` checks that every vstd and workspace type that can hold a permission or a view is
  classified in `scripts/verus/objective-audit.txt`, and that no crate but `euhedral-weak-memory` writes an `Objective`
  impl by hand, under any imported name. It reads type declarations by pattern, so it is a review aid: the compiler's
  `Objective` bound is the guard.

This file is not read by Verus. Verus has no file that states what a crate proves or trusts: cargo-verus (the release
pinned in `scripts/ci/verus-version`) reads only the `[package.metadata.verus]` and `[workspace.metadata.verus]` tables
of the Cargo manifests (its `cargo-verus/src/metadata.rs`), whose settings say which crates to verify and which to
trust unverified. What is trusted is what the checks above count.
