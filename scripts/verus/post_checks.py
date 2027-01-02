#!/usr/bin/env python3
"""Run the release VIR audit and independent probes, reporting the audit first."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))
from inventory import discover


def measured(label, script, *arguments):
    python = [sys.executable, "-I"]
    return [*python, str(SCRIPTS / "measure_step.py"), label, *python, str(SCRIPTS / script), *arguments]


def main(argv):
    if len(argv) != 2:
        raise SystemExit("usage: post_checks.py VIR_DIRECTORY LAYER")
    proof = discover(SCRIPTS.parents[1]).get(argv[1])
    if proof is None:
        raise SystemExit(f"Unknown proof layer: {argv[1]}")
    audit = measured("vir-trust", "vir_trust.py", *argv)
    if not proof.verify_vstd:
        return subprocess.run(audit).returncode

    # One of the eight job threads remains available for the audit.
    probe_jobs = str(max(1, min(7, len(os.sched_getaffinity(0)) - 1)))
    environment = os.environ | {"CARGO_BUILD_JOBS": probe_jobs}
    probes = measured("probes", "probes.py", "--jobs", probe_jobs)
    with tempfile.TemporaryFile(dir=os.environ["RUNNER_TEMP"]) as output:
        with subprocess.Popen(probes, env=environment, stdout=output, stderr=subprocess.STDOUT) as probe:
            audit_status = subprocess.run(audit).returncode
            probe_status = probe.wait()
        if audit_status:
            return audit_status
        output.seek(0)
        shutil.copyfileobj(output, sys.stdout.buffer)
    return probe_status


if __name__ == "__main__":
    status = main(sys.argv[1:])
    sys.exit(128 - status if status < 0 else status)
