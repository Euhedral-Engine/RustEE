#!/usr/bin/env -S python3 -I
"""Forward to Verus, recording the probe invocation that Cargo's verbose output omits flags from."""

import json
import os
import pathlib
import sys

driver = os.environ["PROBE_DRIVER"]
args = sys.argv[1:]
if os.environ.get("CARGO_PRIMARY_PACKAGE") and "--crate-name" in args and "src/lib.rs" in args:
    # Cargo credentials and jobserver descriptors must never reach the recording.
    env = {key: value for key, value in os.environ.items()
           if key.lstrip().startswith("__VERUS_DRIVER_") or key.startswith(("CARGO_PKG_", "CARGO_MANIFEST_"))
           or key in ("CARGO_CRATE_NAME", "CARGO_PRIMARY_PACKAGE", "RUSTC_BOOTSTRAP")}
    with pathlib.Path(os.environ["PROBE_COMMAND"]).open("x") as output:
        json.dump(([driver, *args], env), output)
os.execv(driver, [driver, *args])
