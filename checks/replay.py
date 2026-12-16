#!/usr/bin/env python3
"""Compile the three paper modules in a fresh directory and inspect all axiom reports."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parents[1] / "lean"
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
LEAN = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MODULES = {
    "Twist": ("cancellation", "fibre_card", "twist_loss_bound", "twist_weighted"),
    "Powers": ("common_modulus", "twisted_power_bound", "power_bound", "power_transform", "power_degrees"),
    "Overlap": ("representation_bound", "overlap"),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def query(cmd, workdir, env=None):
    r = subprocess.run(cmd, cwd=workdir, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        raise SystemExit(r.stdout)
    return r.stdout.strip()


def main():
    # Resolve Lake's relative search paths before changing directories.
    paths = [str(Path(s).resolve()) for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    mathlib = Path(os.environ.get("MATHLIB_ROOT", SOURCE / ".lake/packages/mathlib")).resolve()
    rev = query(["git", "rev-parse", "HEAD"], mathlib)
    if rev != MATHLIB:
        raise SystemExit(f"Expected mathlib {MATHLIB}, found {rev}")
    if query(["git", "diff", "--name-only", "HEAD", "--", "Mathlib"], mathlib):
        raise SystemExit("Tracked mathlib sources differ from the pinned checkout.")
    version = query(["lean", "--version"], SOURCE)
    if "version 4.24.0," not in version or LEAN not in version:
        raise SystemExit(f"Unexpected Lean version {version}")
    print("Lean 4.24.0", LEAN)
    print("mathlib", rev)
    with tempfile.TemporaryDirectory(prefix="order-") as tmp:
        work = Path(tmp)
        shutil.copyfile(SOURCE / "lean-toolchain", work / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work)] + paths),
                   LEAN_NUM_THREADS="1")
        for module, expected in MODULES.items():
            src = module + ".lean"
            data = (SOURCE / src).read_bytes()
            (work / src).write_bytes(data)
            print(hashlib.sha256(data).hexdigest(), src)
            out = query(["lean", "-j1", "-DautoImplicit=false", "-DElab.async=false",
                         "-o", module + ".olean", src], work, env)
            reports = re.findall(
                r"'PrescribedOrder\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", out)
            if tuple(name for name, _ in reports) != expected or re.search(
                    r"warning:|error|sorryAx|native_decide", out):
                raise SystemExit(f"Unexpected Lean output for {src}\n{out}")
            for name, deps in reports:
                if set(x.strip() for x in deps.split(",")) != AXIOMS:
                    raise SystemExit(f"Unexpected axioms for {name}: {deps}")
            print(out)
    print("All eleven axiom reports checked.")


if __name__ == "__main__":
    main()
