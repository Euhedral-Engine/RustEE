"""Bounded target selection receipts with shared ancestor identifiers."""

import json
import re

MAX_SELECTION_BYTES = 48 * 1024
TRUSTED_PICK_PATHS = [
    ".gitea/workflows/ci.yml", "scripts/ci/action_graph.py", "scripts/ci/attest.py", "scripts/ci/catalog.py",
    "scripts/ci/digest.py", "scripts/ci/merge_push.py", "scripts/ci/pick.py",
    "scripts/ci/native_identity.py", "scripts/ci/pick_workflow.py", "scripts/ci/proof_digest.py",
    "scripts/ci/run_selected.py", "scripts/ci/run_miri_shard.py", "scripts/ci/select_checks.py",
    "scripts/ci/windows_picker.py", "scripts/ci/run_windows_selected.sh", "scripts/ci/windows_wire.py",
    "scripts/verus/inventory.py",
    "scripts/ci/analyze_windows.sh", "scripts/ci/windows_clippy.sh", "scripts/ci/selection_wire.py",
]
ANCESTOR = re.compile(r"[0-9a-f]{40}")


def receipt_groups(mapping):
    groups = {}
    for key, sha in mapping.items():
        groups.setdefault(sha, []).append(key)
    return [[sha, keys] for sha, keys in groups.items()]


def encode(selection):
    return {
        "selected": selection["selected"],
        "carried": receipt_groups(selection["carried"]),
        "merged": receipt_groups(selection["merged"]),
    }


def decode(raw):
    if len(raw.encode("utf-8")) > MAX_SELECTION_BYTES:
        raise ValueError("Selection receipt exceeds its transport limit")
    try:
        return decode_value(json.loads(raw))
    except RecursionError as error:
        raise ValueError("Invalid selection receipt") from error


def decode_value(value):
    if not isinstance(value, dict) or not isinstance(value.get("selected"), list):
        raise ValueError("Invalid selected targets")
    selected = value["selected"]
    if any(not isinstance(key, str) or not key for key in selected) or len(set(selected)) != len(selected):
        raise ValueError("Invalid selected targets")
    seen = set(selected)
    result = {"selected": selected}
    for source in ("carried", "merged"):
        entries = value.get(source, {})
        if isinstance(entries, dict):
            entries = receipt_groups(entries)
        if not isinstance(entries, list):
            raise ValueError("Invalid carried targets")
        carried = {}
        for entry in entries:
            if not isinstance(entry, list) or len(entry) != 2:
                raise ValueError("Invalid carried target group")
            sha, keys = entry
            if not isinstance(sha, str) or not ANCESTOR.fullmatch(sha) or not isinstance(keys, list):
                raise ValueError("Invalid carried target group")
            for key in keys:
                if not isinstance(key, str) or not key or key in seen:
                    raise ValueError("Invalid or repeated carried target")
                seen.add(key)
                carried[key] = sha
        result[source] = carried
    return result
