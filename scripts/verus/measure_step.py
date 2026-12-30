#!/usr/bin/env python3
"""Report Linux CI step resource use and return the command's exit status."""

from pathlib import Path
import resource
import subprocess
import sys
import time


def cgroup_memory_file():
    try:
        for line in Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::/"):
                return Path("/sys/fs/cgroup") / line.removeprefix("0::/") / "memory.current"
    except OSError:
        pass
    return None


def memory_sample(path):
    if path is None:
        return None
    try:
        return int(path.read_text())
    except (OSError, ValueError):
        return None


def main(argv):
    if len(argv) < 2:
        raise SystemExit("usage: measure_step.py LABEL COMMAND [ARG ...]")
    label, *command = argv
    memory_file = cgroup_memory_file()
    initial = memory_sample(memory_file)
    peak = None
    started = time.monotonic()
    with subprocess.Popen(command) as child:
        while True:
            try:
                status = child.wait(timeout=0.1)
                break
            except subprocess.TimeoutExpired:
                sample = memory_sample(memory_file)
                if sample is not None and (peak is None or sample > peak):
                    peak = sample
    elapsed = time.monotonic() - started
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    initial_bytes = str(initial) if initial is not None else "unavailable"
    peak_bytes = str(peak) if peak is not None else "unavailable"
    status = 128 - status if status < 0 else status
    print(
        f"verus-metrics step={label} wall_s={elapsed:.3f} user_s={usage.ru_utime:.3f} "
        f"sys_s={usage.ru_stime:.3f} max_child_rss_kib={usage.ru_maxrss} "
        f"cgroup_memory_before_bytes={initial_bytes} sampled_cgroup_memory_peak_bytes={peak_bytes} "
        f"status={status}",
        file=sys.stderr,
    )
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
