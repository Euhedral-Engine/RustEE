#!/bin/bash
set -eu

workspace="$TEST_SRCDIR/{workspace}"
exec /usr/bin/python3 -B "$workspace/tools/miri/runner.py" \
    "$workspace" "$workspace/{cargo}" "$workspace/{rustc}" "$workspace/{miri}" \
    "$workspace/{sysroot}" "$workspace/{vendor}" '{shard}' '{seed_range}' "$@"
