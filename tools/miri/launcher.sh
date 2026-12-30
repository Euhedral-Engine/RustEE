#!/bin/bash
set -eu

workspace="$TEST_SRCDIR/_main"
exec /usr/bin/python3 -B "$workspace/{runner}" \
    "$workspace" "$workspace/{cargo}" "$workspace/{rustc}" "$workspace/{miri}" \
    "$workspace/{sysroot}" "$workspace/{vendor}" '{commands}' '{seed_range}' "$@"
