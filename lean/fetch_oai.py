#!/usr/bin/env python3
"""Fetch the pinned Lean import closure of OpenAI/math, checking every Git blob."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1
from pathlib import Path
from urllib.request import urlopen
import argparse
import json
import re
import tempfile
import time

ROOT = Path(__file__).resolve().parent
DEST = ROOT / "vendor"
COMMIT = "d8a83e95f2784780115951f4e26343f0de305676"


def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def download(relative):
    url = f"https://raw.githubusercontent.com/openai/math/{COMMIT}/lean/{relative}"
    for attempt in range(4):
        try:
            with urlopen(url, timeout=60) as response:
                return response.read()
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true", help="verify the local tree without fetching")
    modes.add_argument("--source", type=Path, help="copy from an OpenAI/math lean directory offline")
    parser.add_argument("--workers", type=int, default=4, choices=range(1, 17), metavar="N")
    args = parser.parse_args()
    lock = json.loads((ROOT / "oai-lock.json").read_text(encoding="utf-8"))
    if lock["commit"] != COMMIT:
        raise ValueError("Unexpected upstream revision")
    entries = {"LICENSE": lock["license"]}
    for module, digest in lock["modules"].items():
        if not re.fullmatch(r"OAI(?:\.[\w']+)+", module):
            raise ValueError(f"Malformed module name {module}")
        entries[module.replace(".", "/") + ".lean"] = digest
    if DEST.is_symlink():
        raise ValueError("The vendor directory must be local")

    def acquire(item):
        relative, expected = item
        path = DEST / relative
        if path.resolve() != path:
            raise ValueError(f"Unexpected symlink at {path}")
        if path.is_file():
            data = path.read_bytes()
        elif args.check:
            raise FileNotFoundError(path)
        elif args.source is not None:
            data = (args.source / relative).read_bytes()
        else:
            data = download(relative)
        if git_blob(data) != expected:
            raise ValueError(f"Git blob mismatch for {relative}, expected {expected}")
        if not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
                tmp.write(data)
            Path(tmp.name).replace(path)

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for count, _ in enumerate(pool.map(acquire, entries.items()), start=1):
            if count % 100 == 0:
                print(f"Verified {count}/{len(entries)} files", flush=True)
    print(f"Verified {len(entries)-1} OpenAI/math modules and LICENSE at {COMMIT}")


if __name__ == "__main__":
    main()
