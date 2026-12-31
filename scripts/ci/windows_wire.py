"""Bounded ASCII transport for Windows target history and evidence."""

import base64
import binascii
import json
import os
from pathlib import Path
import sys
import zlib

PREFIX = "z1:"
MAX_WIRE_BYTES = 24 * 1024
MAX_JSON_BYTES = 256 * 1024


def pack(value):
    data = json.dumps(value, separators=(",", ":")).encode("ascii")
    if len(data) > MAX_JSON_BYTES:
        raise ValueError("Windows payload exceeds its decoded size limit")
    payload = PREFIX + base64.urlsafe_b64encode(zlib.compress(data)).decode("ascii")
    if len(payload) > MAX_WIRE_BYTES:
        raise ValueError("Windows payload exceeds its wire size limit")
    return payload


def unpack(payload):
    if not isinstance(payload, str) or not payload.isascii() or len(payload) > MAX_WIRE_BYTES:
        raise ValueError("Invalid Windows payload")
    expanded = payload
    if payload.startswith(PREFIX):
        try:
            data = base64.b64decode(payload[len(PREFIX):], altchars=b"-_", validate=True)
            decoder = zlib.decompressobj()
            expanded = decoder.decompress(data, MAX_JSON_BYTES + 1)
        except (binascii.Error, zlib.error) as error:
            raise ValueError("Invalid compressed Windows payload") from error
        if len(expanded) > MAX_JSON_BYTES or not decoder.eof or decoder.unused_data:
            raise ValueError("Invalid decoded Windows payload size")
    try:
        return json.loads(expanded)
    except (RecursionError, UnicodeError) as error:
        raise ValueError("Invalid decoded Windows JSON") from error


def emit_results(path, output):
    with path.open(encoding="ascii") as stream:
        rows = stream.read(MAX_JSON_BYTES + 1)
    if len(rows) > MAX_JSON_BYTES:
        raise ValueError("Windows target evidence exceeds its decoded size limit")
    encoded = pack(",".join(sorted(set(rows.splitlines()))))
    with output.open("a", encoding="ascii", newline="\n") as stream:
        stream.write(f"targets={encoded}\n")


def main():
    path = Path(os.environ["BAZEL_RESULTS"])
    if not path.is_file():
        return
    try:
        emit_results(path, Path(os.environ["GITHUB_OUTPUT"]))
    except (OSError, ValueError) as error:
        print(f"Windows target evidence unavailable: {error}", file=sys.stderr)
    finally:
        path.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
