"""Canonical Bazel action and source inputs."""

from collections import defaultdict, deque
from concurrent.futures import wait
from functools import cache
import hashlib
import json
import re
from time import perf_counter


def content_key(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def file_key(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def label(name):
    return name[2:] if name.startswith("@@//") else name


class SourceInputs:
    def __init__(self, workspace, output_base, pool=None):
        self._workspace = workspace
        self._output_base = output_base
        self._pool = pool
        self._scheduled = set()
        self.read_seconds = 0.0

    def ordered_keys(self, paths):
        names = sorted(paths)
        if self._pool is not None:
            pending = [name for name in names if name not in self._scheduled]
            if pending:
                start = perf_counter()
                futures = [self._pool.submit(self.digest, name) for name in pending]
                # Finish all reads before the next root can reuse them, even on
                # failure. Only successful digests are cached.
                wait(futures)
                self.read_seconds += perf_counter() - start
                self._scheduled.update(pending)
                for future in futures:
                    future.result()
        return [(name, self.digest(name)) for name in names]

    @cache
    def digest(self, name):
        if name in ("bazel-out/stable-status.txt", "bazel-out/volatile-status.txt"):
            return "status:" + name
        if name.startswith("external/"):
            _, repository, relative = name.split("/", 2)
            path = self._output_base / name
            if "data_manifest" in repository:
                normalized = re.sub(
                    rb"^([0-9a-f]{64} [0-9]+) [0-9]+ ", rb"\1 ", path.read_bytes(), flags=re.MULTILINE
                )
                return hashlib.sha256(normalized).hexdigest()
            root = self._output_base / "external" / repository
            if root.is_symlink():
                key = root.readlink().parent.name
                if re.fullmatch(r"[0-9a-f]{64}", key) and path.exists():
                    return f"repo:{key}:{relative}"
            return file_key(path)
        return file_key(self._workspace / name)


class MissingAction(ValueError):
    """A required configured action was absent."""


class ActionGraph:
    def __init__(self, graph):
        fragments = {item["id"]: item for item in graph.get("pathFragments", [])}

        @cache
        def path(fragment_id):
            fragment = fragments[fragment_id]
            parent = fragment.get("parentId")
            return path(parent) + "/" + fragment["label"] if parent else fragment["label"]

        self._paths = {
            item["id"]: path(item["pathFragmentId"]) for item in graph.get("artifacts", [])
        }
        self._targets = {item["id"]: label(item["label"]) for item in graph.get("targets", [])}
        self._configs = {
            item["id"]: {key: value for key, value in item.items() if key != "id"}
            for item in graph.get("configuration", [])
        }
        self._aspects = {
            item["id"]: (item["name"], sorted((p["key"], p.get("value", "")) for p in item.get("parameters", [])))
            for item in graph.get("aspectDescriptors", [])
        }
        self._sets = {item["id"]: item for item in graph.get("depSetOfFiles", [])}
        self._actions = graph.get("actions", [])
        self._by_root = defaultdict(list)
        self._producers = defaultdict(list)
        for index, action in enumerate(self._actions):
            self._by_root[self._targets[action["targetId"]]].append(index)
            for output in action.get("outputIds", []):
                self._producers[output].append(index)

    @cache
    def _expand(self, set_id):
        entry = self._sets[set_id]
        artifacts = set(entry.get("directArtifactIds", []))
        for child in entry.get("transitiveDepSetIds", []):
            artifacts.update(self._expand(child))
        return frozenset(artifacts)

    @cache
    def _inputs(self, index):
        return frozenset().union(
            *(self._expand(entry) for entry in self._actions[index].get("inputDepSetIds", []))
        )

    @cache
    def _action_key(self, index):
        action = self._actions[index]
        mnemonic = action["mnemonic"]
        # These keys embed the absolute execroot even when the actions are equivalent.
        key = "" if mnemonic in ("SourceSymlinkManifest", "SymlinkTree") else action.get("actionKey", "")
        return content_key((
            self._targets[action["targetId"]],
            mnemonic,
            self._configs[action["configurationId"]],
            sorted(self._aspects[aspect] for aspect in action.get("aspectDescriptorIds", [])),
            key,
            action.get("arguments", []),
            sorted((entry["key"], entry.get("value", "")) for entry in action.get("environmentVariables", [])),
            sorted(self._paths[output] for output in action.get("outputIds", [])),
            content_key(sorted({self._paths[artifact] for artifact in self._inputs(index)})),
            sorted((entry["execPath"], entry.get("arguments", [])) for entry in action.get("paramFiles", [])),
            action.get("executionPlatform", ""),
        ))

    def clear_cache(self):
        self._expand.cache_clear()
        self._inputs.cache_clear()
        self._action_key.cache_clear()

    def digest(self, roots, sources, metadata, expected_action=None):
        pending = deque()
        for root in roots:
            actions = self._by_root[label(root)]
            if not actions or (expected_action and not any(
                self._actions[index]["mnemonic"] == expected_action for index in actions
            )):
                raise MissingAction(f"{root} has no {expected_action or 'configured'} action")
            pending.extend(actions)

        visited = set()
        source_paths = set()
        while pending:
            index = pending.popleft()
            if index in visited:
                continue
            visited.add(index)
            for artifact in self._inputs(index):
                producers = self._producers.get(artifact)
                if producers:
                    pending.extend(producers)
                else:
                    source_paths.add(self._paths[artifact])
        return content_key((
            metadata,
            sorted(self._action_key(index) for index in visited),
            sources.ordered_keys(source_paths),
        ))[:16]
