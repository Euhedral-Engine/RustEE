#!/usr/bin/bash
# Stage normalized proof inputs and generate the matching Bazel rules.
set -euo pipefail
/usr/bin/python3 -I scripts/verus/inventory.py --stage "$1"
