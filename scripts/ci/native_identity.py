"""Bind device passes to the GPU and driver inputs on the executing runner."""

import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

LIB = Path("/usr/lib/x86_64-linux-gnu")
DRIVER_FILES = tuple(LIB / name for name in (
    "libcuda.so.1", "libnvidia-ptxjitcompiler.so.1", "libnvidia-encode.so.1",
    "libnvcuvid.so.1", "libnvidia-opticalflow.so.1", "libnvidia-ml.so.1",
    "libvulkan.so.1", "libGLX_nvidia.so.0",
))
ICD = Path("/usr/share/vulkan/icd.d/nvidia_icd.json")
GPU_UUID = re.compile(r"GPU-[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}")
DRIVER = re.compile(r"[0-9]+(?:\.[0-9]+)+")


def proc_devices(proc):
    version = (proc / "version").read_text(encoding="ascii").splitlines()[0]
    driver = re.search(r"Kernel Module(?: for [A-Za-z0-9_-]+)?\s+([0-9.]+)\b", version)
    if driver is None:
        raise ValueError("NVIDIA kernel module version is missing")
    devices = []
    for path in sorted((proc / "gpus").iterdir()):
        fields = dict(
            (name.strip(), value.strip())
            for line in (path / "information").read_text(encoding="ascii").splitlines()
            for name, separator, value in [line.partition(":")] if separator
        )
        devices.append((fields.get("GPU UUID", ""), fields.get("Model", ""), driver[1]))
    return devices


def smi_devices():
    output = subprocess.run(
        ["nvidia-smi", "--query-gpu=uuid,name,driver_version", "--format=csv,noheader"],
        check=True, capture_output=True, text=True, timeout=15,
    ).stdout
    return [tuple(field.strip() for field in row) for row in csv.reader(output.splitlines(), strict=True)]


def card_identity(proc, visible):
    try:
        devices = proc_devices(proc)
    except FileNotFoundError:
        devices = smi_devices()

    # The runner may allocate any physical GPU when it opens the test fence.
    if len(devices) != 1:
        raise ValueError("device selection requires a single physical GPU")
    uuid, model, driver = devices[0]
    if not GPU_UUID.fullmatch(uuid) or not DRIVER.fullmatch(driver) or not model:
        raise ValueError("GPU identity is incomplete")
    if model.casefold().strip("[]") in {"n/a", "unknown", "not supported", "not available"}:
        raise ValueError("GPU model is unavailable")
    if visible is not None and visible not in {"0", uuid}:
        raise ValueError("CUDA visibility differs from the identified GPU")
    return uuid, model, driver


def runtime_identity(env):
    card = card_identity(Path("/proc/driver/nvidia"), env.get("CUDA_VISIBLE_DEVICES"))
    nvrtc = Path(env["EUHEDRAL_NVRTC"])
    runtime = [*DRIVER_FILES, ICD, nvrtc, nvrtc.with_name("libnvrtc-builtins.so.13.1")]
    env_names = ("CUDA_HOME", "CUDA_PATH", "LD_LIBRARY_PATH", "VK_ICD_FILENAMES", "VK_DRIVER_FILES")
    for name in ("VK_ICD_FILENAMES", "VK_DRIVER_FILES"):
        if value := env.get(name):
            runtime.extend(Path(path) for path in value.split(os.pathsep))
    files = {}
    for path in runtime:
        with path.open("rb") as stream:
            files[str(path)] = hashlib.file_digest(stream, "sha256").hexdigest()
    fields = [card, env["GATE_IMAGE"], {name: env.get(name) for name in env_names}, files]
    return hashlib.sha256(json.dumps(fields, sort_keys=True).encode()).hexdigest()


def main():
    try:
        print(runtime_identity(os.environ))
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, IndexError) as error:
        print(f"Device runner identity unavailable ({type(error).__name__})", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
