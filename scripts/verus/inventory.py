"""Discover proof roots and their local Cargo input closures."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import json
import re
import shlex
import subprocess
import tomllib


ALIASES = {
    "euhedral-weak-memory": "weak",
    "euhedral-data-structures": "structures",
    "euhedral-core": "core",
}
DEPENDENCY_TABLES = ("dependencies", "build-dependencies", "dev-dependencies")


@dataclass(frozen=True)
class VerifiedCrate:
    crate: str
    package: str
    member: str
    verify_vstd: bool
    features: tuple[str, ...]
    inputs: tuple[str, ...]


def read_manifest(directory):
    path = directory / "Cargo.toml"
    if path.is_symlink():
        raise ValueError(f"Symlinked Cargo manifest: {path}")
    with path.open("rb") as source:
        return tomllib.load(source)


def safe_name(name):
    return isinstance(name, str) and re.fullmatch(r"[a-z][a-z0-9_-]*", name)


def dependency_paths(root, member, manifest, inherited):
    tables = [manifest, *manifest.get("target", {}).values()]
    for table in tables:
        for section in DEPENDENCY_TABLES:
            for name, dependency in table.get(section, {}).items():
                if not isinstance(dependency, dict):
                    continue
                base = root / member
                if dependency.get("workspace"):
                    dependency = inherited[name]
                    base = root
                if isinstance(dependency, dict) and "path" in dependency:
                    yield (base / dependency["path"]).resolve()


def closure(member, edges):
    visited = {member}
    pending = [member]
    while pending:
        for dependency in edges[pending.pop()]:
            if dependency not in visited:
                visited.add(dependency)
                pending.append(dependency)
    return tuple(sorted(visited))


def workspace_members(root: Path) -> dict[str, dict]:
    root = root.resolve()
    manifests = {}
    for member in read_manifest(root)["workspace"]["members"]:
        if not isinstance(member, str) or not safe_name(member) or "_" in member:
            raise ValueError(f"Unsupported workspace member: {member!r}")
        location = root / member
        if location.resolve() != location or member in manifests:
            raise ValueError(f"Duplicate or symlinked workspace member: {member}")
        manifests[member] = read_manifest(location)
    return manifests


def discover(root: Path) -> dict[str, VerifiedCrate]:
    root = root.resolve()
    manifests = workspace_members(root)
    config = read_manifest(root)["workspace"]
    locations = {root / member: member for member in manifests}
    owners = {}
    verified = {}
    for member, manifest in manifests.items():
        location = root / member
        package = manifest["package"]
        name = package["name"]
        if not safe_name(name):
            raise ValueError(f"Unsupported Cargo package name: {name!r}")
        crate = manifest.get("lib", {}).get("name", name.replace("-", "_"))
        if crate != name.replace("-", "_") or crate in owners or manifest.get("lib", {}).get("path", "src/lib.rs") != "src/lib.rs":
            raise ValueError(f"Invalid or colliding Rust crate name: {crate!r}")
        owners[crate] = member
        metadata = package.get("metadata", {}).get("verus", {})
        enabled = metadata.get("verify", False)
        inventory = location / "verus-files.toml"
        if inventory.is_symlink() or (inventory.exists() and not inventory.is_file()):
            raise ValueError(f"Unsupported verification inventory: {inventory}")
        if type(enabled) is not bool or (enabled and not inventory.is_file()):
            raise ValueError(f"Verification metadata and verus-files.toml disagree for {member}")
        if inventory.is_file():
            with inventory.open("rb") as source:
                proven = tomllib.load(source).get("proven", [])
            if not isinstance(proven, list) or enabled != bool(proven):
                raise ValueError(f"Proof declarations and Cargo verification disagree for {member}")
        if enabled:
            layer = ALIASES.get(name, name)
            if layer in verified:
                raise ValueError(f"Colliding proof layer: {layer}")
            verified[layer] = (name, crate, member, manifest)
    if not verified:
        raise ValueError("The workspace has no verified crates")

    edges = {}
    for member, manifest in manifests.items():
        dependencies = dependency_paths(root, member, manifest, config.get("dependencies", {}))
        edges[member] = tuple(locations.get(path, path) for path in dependencies)

    result = {}
    for layer, (name, crate, member, manifest) in verified.items():
        # Follow local paths only. A verified input outside the declared workspace
        # has no archive or digest identity.
        try:
            inputs = closure(member, edges)
        except KeyError as error:
            raise ValueError(f"Unsupported local proof dependency: {error.args[0]}") from error
        features = ("verus",) if "verus" in manifest.get("features", {}) else ()
        result[layer] = VerifiedCrate(crate, name, member, layer == "weak", features, inputs)
    return result


def matrix(crates):
    budgets = {"weak": 4, "structures": 32, "core": 13}
    return {"include": [
        {"root": layer, "crate": proof.package, "memory_gib": budgets.get(layer, 13)}
        for layer, proof in crates.items()
    ]}


def pack(root, output, name, *paths):
    subprocess.run(
        ["tar", "--sort=name", "--mtime=@0", "--owner=0", "--group=0", "--mode=u+rwX,go+rX,go-w",
         "-cf", str(output / f"{name}.tar"), *paths],
        cwd=root, check=True, timeout=120,
    )


def stage(root, output, crates):
    manifests = workspace_members(root)
    targets = [f"{member}/src/lib.rs" for member in manifests]
    for member, manifest in manifests.items():
        for target_kind in ("example", "bin", "test", "bench"):
            for target in manifest.get(target_kind, []):
                path = target.get("path")
                if path is None:
                    if not safe_name(target.get("name")):
                        raise ValueError(f"Unsupported Cargo {target_kind} target: {target!r}")
                    folder = {"example": "examples", "bin": "src/bin", "test": "tests", "bench": "benches"}[target_kind]
                    path = f"{folder}/{target['name']}.rs"
                if not re.fullmatch(r"(?:[a-zA-Z0-9_-]+/)*[a-zA-Z0-9_-]+[.]rs", path):
                    raise ValueError(f"Unsupported Cargo target path: {path!r}")
                targets.append(f"{member}/{path}")
    (output / "targets.txt").write_text("".join(f"{target}\n" for target in sorted(set(targets))), encoding="utf-8")
    pack(
        root, output, "workspace", "Cargo.toml", "Cargo.lock", "mise.toml",
        "scripts/ci/verus-version", "scripts/verus/route_vir.py", "scripts/verus/check_verified.py",
        *(f"{member}/Cargo.toml" for member in manifests),
    )
    names = {member: f"member-{member}" for proof in crates.values() for member in proof.inputs}
    verified = {proof.member for proof in crates.values()}
    for member, name in sorted(names.items()):
        excludes = [f"--exclude={member}/BUILD.bazel"]
        if member == "euhedral-hashing" and member not in verified:
            excludes += [f"--exclude={member}/tests", f"--exclude={member}/verus-files.toml"]
        pack(root, output, name, *excludes, member)
    pack(root, output, "verus", "-C", str(output), "verus")
    pack(root, output, "vendor", "-C", str(output), "vendor", ".cargo")

    template = (root / "scripts/verus/proofs.bazel.in").read_text(encoding="utf-8")
    rules = []
    for layer, proof in crates.items():
        archives = [f"{names[member]}.tar" for member in proof.inputs]
        mode = "verify" if proof.verify_vstd else "focus"
        features = ",".join(proof.features) or "-"
        arguments = shlex.join([proof.package, proof.crate, mode, features, *archives])
        rules.append(template.format(
            layer=json.dumps(layer),
            archives=json.dumps(archives),
            output=json.dumps(f"{layer}.vir.zst"),
            command=json.dumps(f"bash verify.sh $@ {arguments}"),
        ))
    (output / "BUILD.bazel").write_text("\n".join(rules) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--github-output", type=Path)
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--layer")
    args = parser.parse_args()
    root = Path.cwd()
    crates = discover(root)
    if args.layer is not None and args.layer not in crates:
        parser.error(f"Unknown proof layer: {args.layer}")
    if args.stage:
        stage(root, args.stage.resolve(), crates)
    if args.github_output:
        with args.github_output.open("a", encoding="utf-8") as output:
            output.write(f"verus_matrix={json.dumps(matrix(crates), separators=(',', ':'))}\n")


if __name__ == "__main__":
    main()
