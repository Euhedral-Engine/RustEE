# Running the release checks

Install the [pinned Verus release](../../scripts/ci/verus-version) on
`PATH`. Run the following commands in Bash from the workspace root.
The fresh target directory ensures Cargo runs the verifier for both
crates even if an earlier build is cached.

```bash
set -eo pipefail
mkdir -p target
work=$(mktemp -d "$PWD/target/verus.XXXXXXXX")
REAL_CARGO="$(command -v cargo)" CARGO="$PWD/scripts/verus/route_vir.py" \
  VIR_OUTPUT="$work/vir" CARGO_TARGET_DIR="$work/target" \
  cargo-verus verus verify --locked --release \
    -p euhedral-weak-memory -p euhedral-data-structures --features verus \
    -- --log vir 2>&1 | tee "$work/verify.log"
```

One release build produces two kinds of evidence. The console log gives
the verification count for each crate. The verifier's intermediate
representation (VIR) identifies declarations, bodies and their source
locations. The solver reports aggregate results for each crate. Calling
`cargo-verus` directly lets the [Cargo wrapper](../../scripts/verus/route_vir.py)
give each crate a separate log directory.

## Check the same build

Run both audits in the same shell. They read the saved logs and can run
again without compiling anything. Keep the checkout at the same revision
as the logs because the second audit compares them with the source files.

```bash
python3 -I scripts/verus/check_verified.py "$work/verify.log" \
  vstd euhedral-weak-memory euhedral-data-structures
python3 -I scripts/verus/vir_trust.py "$work/vir"
```

The first audit requires a positive verification count and zero errors
for each crate. It also rejects diagnostics about automatically selected
quantifier triggers. The second matches supported named definitions and
method macro invocations in active `proven` sources against their VIR
bodies. It also flags unchecked bodies and assumptions outside the
[allowed cases](../../docs/verus/trust-checks.md#release-coverage).
Only Verus checks the proof obligations. Neither audit judges whether
a specification captures the intended behavior.

## Check the proof boundaries

The [source checks](../../docs/verus/trust-checks.md) check the file labels
and the digests of hand-reviewed code. The Objective audit checks how
types that can hold permissions or views are classified. The probes run
separate examples through Verus, including cases that must fail for a
specific reason.

```bash
cargo test --locked -p euhedral-hashing --test verus_trust
python3 -I scripts/verus/objective_audit.py
python3 -I scripts/verus/probes.py
```
