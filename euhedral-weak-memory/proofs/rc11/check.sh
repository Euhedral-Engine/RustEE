#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
scratch_dir="$(cd -- "${1:?pass a writable scratch directory}" && pwd)"
build_dir="$(mktemp -d "$scratch_dir/rc11-full-fence.XXXXXXXX")"
trap 'rm -f -- "$build_dir"/{FullFence,Audit}.{v,vo,vok,vos,glob} "$build_dir"/.{FullFence,Audit}.aux; rmdir -- "$build_dir"' EXIT

cp -- "$source_dir/FullFence.v" "$build_dir/"
cd -- "$build_dir"

cat > Audit.v <<'V'
Require Import FullFence.
Print Assumptions recheck_timestamp.
Print Assumptions retry_timestamp.
V

expect_report() {
    local expected="$1" actual
    shift
    if ! actual="$("$@" 2>&1)"; then
        printf '%s\n' "$actual" >&2
        return 1
    fi
    if ! diff -u <(printf '%s\n' "$expected" | sed '/^[[:space:]]*$/d') \
                  <(printf '%s\n' "$actual" | sed '/^[[:space:]]*$/d'); then
        printf 'Unexpected output from %s\n' "$*" >&2
        return 1
    fi
    printf '%s\n' "$actual"
}

expect_report '' coqc -q FullFence.v
expect_report 'Closed under the global context
Closed under the global context' coqc -q Audit.v
expect_report 'CONTEXT SUMMARY
===============
* Theory: Set is predicative
* Axioms: <none>
* Constants/Inductives relying on type-in-type: <none>
* Constants/Inductives relying on unsafe (co)fixpoints: <none>
* Inductives whose positivity is assumed: <none>' coqchk -silent -o FullFence
