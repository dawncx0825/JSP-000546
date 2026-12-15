#!/usr/bin/env python3
"""Check the finite-set formulation using the pinned upstream AP definition."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

REV = "3bc39c3ca064f803f3c959ece04039846e6b3b33"
MODULE = "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
SHA256 = "def47ca6e921c684f5b90fab64aee3eda43b04b0b82bc5ae510207ebb1262a94"
HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="use an existing Basic.lean file offline")
    args = parser.parse_args()
    if args.source is not None:
        data = args.source.read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{REV}/{MODULE}"
        with urlopen(url, timeout=60) as response:
            data = response.read()
    if sha256(data).hexdigest() != SHA256:
        raise ValueError("Upstream AP source differs from its pinned digest")
    if not os.environ.get("LEAN_PATH"):
        raise RuntimeError("Run from lean/ with lake env python3 ../checks/ap.py")
    with TemporaryDirectory(prefix="ap-") as tmp:
        root = Path(tmp).resolve()
        basic = root / MODULE
        basic.parent.mkdir(parents=True)
        basic.write_bytes(data)
        env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.environ["LEAN_PATH"])
        lean = ["lean", "-j1", "-R", str(root)]
        subprocess.run([*lean, "-o", basic.with_suffix(".olean"), basic], env=env, check=True)
        answer = root / "Answer.lean"
        answer.write_bytes((HERE / "Answer.lean").read_bytes())
        subprocess.run([*lean, answer], env=env, check=True)


if __name__ == "__main__":
    main()
