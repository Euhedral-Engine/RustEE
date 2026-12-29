#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
scratch_dir="$(cd -- "${1:?pass a writable scratch directory}" && pwd)"
build_dir="$(mktemp -d "$scratch_dir/rc11-full-fence.XXXXXXXX")"
cleanup_fence_build() {
    rm -f -- "$build_dir"/{FullFence,Publication,Audit}.{v,vo,vok,vos,glob} \
        "$build_dir"/.{FullFence,Publication,Audit}.aux "$build_dir"/.lia.cache
    rmdir -- "$build_dir"
}
trap cleanup_fence_build EXIT

cp -- "$source_dir/FullFence.v" "$source_dir/../../tests/rc11/Publication.v" "$build_dir/"
cd -- "$build_dir"

cat > Audit.v <<'V'
Require Import FullFence Publication.
Print Assumptions recheck_timestamp.
Print Assumptions retry_timestamp.
Print Assumptions published_flag_and_new_claim_are_admissible.
Print Assumptions recheck_cannot_miss.
Print Assumptions retry_cannot_read_before_unlock.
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
expect_report '' coqc -q Publication.v
expect_report 'Closed under the global context
Closed under the global context
Closed under the global context
Closed under the global context
Closed under the global context' coqc -q Audit.v
expect_report 'CONTEXT SUMMARY
===============
* Theory: Set is predicative
* Axioms: <none>
* Constants/Inductives relying on type-in-type: <none>
* Constants/Inductives relying on unsafe (co)fixpoints: <none>
* Inductives whose positivity is assumed: <none>' coqchk -silent -o FullFence Publication
