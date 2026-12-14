#!/usr/bin/env python3
"""Compare the original Jain statement with the final Lean theorem."""

from __future__ import annotations

import argparse
from contextlib import contextmanager, ExitStack
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHALLENGE = "JainFirst.ComparatorChallenge"
CONTROL = "JainFirst.ComparatorNegativeControl"
SOLUTION = "JainFirst.Unconditional.FinalTheorem.Main"
TARGET = "JainFirst.jainFirstConjecture"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
MODULES = {"challenge": CHALLENGE, "negative": CONTROL, "solution": SOLUTION}
SETTINGS = ("comparator.json", "lean-toolchain")

# Lake/CLI/Check.lean in Lean 4.36.0, compareIt with Quot.sound and no definition holes.
PRIMITIVES = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
""".split()
DECLS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", TARGET, *AXIOMS, *PRIMITIVES]


def check_policy():
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        raise ValueError("Check the exporter arguments against the new Lean toolchain")
    if json.loads((ROOT / "comparator.json").read_text()) != {
        "challenge_module": CHALLENGE, "solution_module": SOLUTION,
        "theorem_names": [TARGET], "definition_names": [], "permitted_axioms": AXIOMS,
    }:
        raise ValueError("Unexpected Comparator target, axiom policy or configuration")


@contextmanager
def stage(module: str, source: str):
    """Expose a test input to the existing Lake library only during this run."""
    data = (ROOT / "comparator" / source).read_bytes()
    path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    f = path.open("xb")
    identity = os.fstat(f.fileno())
    try:
        with f:
            f.write(data)
        yield
    finally:
        if not os.path.samestat(identity, path.lstat()) or path.read_bytes() != data:
            raise RuntimeError(f"Staged file changed externally, leaving it in place: {path}")
        path.unlink()


def build_inputs():
    ci = [sys.executable, "tools/lean/local_ci.py"]
    with tempfile.TemporaryDirectory() as work:
        plan = Path(work) / "plan.json"
        roots = [arg for m in MODULES.values() for arg in ("--module", m)]
        subprocess.run([*ci, "plan", *roots, "--output", plan], cwd=ROOT, check=True)
        subprocess.run([*ci, "build", "--plan", plan, "--jobs", "1",
                        "--memory-mib", "4000"], cwd=ROOT, check=True)


def copy_hash(src, dst=None) -> str:
    sha = hashlib.sha256()
    while chunk := src.read(1024 * 1024):
        sha.update(chunk)
        if dst is not None:
            dst.write(chunk)
    return sha.hexdigest()


def transport_hashes(directory: Path) -> str:
    lines = []
    for name in [*SETTINGS, *(stem + ".ndjson.gz" for stem in MODULES)]:
        with (directory / name).open("rb") as src:
            lines.append(f"{copy_hash(src)}  {name}\n")
    return "".join(lines)


def export(directory: Path):
    directory.mkdir(mode=0o700)
    build_inputs()
    for name in SETTINGS:
        shutil.copyfile(ROOT / name, directory / name)
    lines = []
    for stem, module in MODULES.items():
        name = stem + ".ndjson"
        print(f"Exporting {module}", flush=True)
        cmd = ["lake", "env", "leanexport", module, "--", *DECLS]
        with gzip.open(directory / (name + ".gz"), "xb", compresslevel=1) as dst:
            with subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE,
                                  env=dict(os.environ, LEAN_ABORT_ON_PANIC="1")) as proc:
                with proc.stdout as src:
                    digest = copy_hash(src, dst)
            if proc.returncode:
                raise subprocess.CalledProcessError(proc.returncode, cmd)
        lines.append(f"{digest}  {name}\n")
    (directory / "exported.sha256").write_text("".join(lines))
    (directory / "transferred.sha256").write_text(transport_hashes(directory))
    print("Exports ready. Run --check on Linux for a verdict.")


def unpack(directory: Path, work: Path):
    for name in SETTINGS:
        if (directory / name).read_bytes() != (ROOT / name).read_bytes():
            raise ValueError(f"{name} differs from the checked-out version")
    if transport_hashes(directory) != (directory / "transferred.sha256").read_text():
        raise ValueError("Compressed export checksum mismatch")
    lines = []
    for stem in MODULES:
        name = stem + ".ndjson"
        with gzip.open(directory / (name + ".gz"), "rb") as src, (work / name).open("xb") as dst:
            lines.append(f"{copy_hash(src, dst)}  {name}\n")
    if "".join(lines) != (directory / "exported.sha256").read_text():
        raise ValueError("Unpacked export checksum mismatch")


def replay(directory: Path, flags: list[str]):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        unpack(directory, work)
        cmd = ["lake", "comparator", f"--challenge-from-export={work / 'challenge.ndjson'}"]
        control = subprocess.run([*cmd, f"--solution-from-export={work / 'negative.ndjson'}"],
                                 cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if control.returncode != 1 or "Illegal axiom detected: 'sorryAx'" not in control.stdout:
            raise ValueError(f"Expected rejection of the unproved control. Got {control.stdout!r}")
        print("Control rejected for sorryAx. Checking the proof.", flush=True)
        subprocess.run([*cmd, f"--solution-from-export={work / 'solution.ndjson'}", *flags],
                       cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--export", type=Path, metavar="NEW_DIR",
                       help="export from a trusted warm checkout for later Linux verification")
    modes.add_argument("--check", type=Path, metavar="DIR",
                       help="check the exported control and proof on Linux")
    parser.add_argument("--paranoid", action="store_true", help="also use the bundled external kernels")
    args = parser.parse_args()
    check_policy()
    if args.export and args.paranoid:
        parser.error("--paranoid is a verification option")
    if not args.export and sys.platform != "linux":
        parser.error("verification needs Linux and bubblewrap. Use --export for a split run")
    version = subprocess.check_output(["lake", "--version"], cwd=ROOT, text=True).strip()
    if "(Lean version 4.36.0)" not in version:
        parser.error(f"expected Lean 4.36.0, got {version}")
    print(version, flush=True)
    flags = ["--paranoid"] if args.paranoid else []
    if args.check:
        replay(args.check.resolve(), flags)
        return
    baseline = ROOT.joinpath(".lake/build/lib/lean", *SOLUTION.split(".")).with_suffix(".olean")
    if not baseline.is_file():
        parser.error("use an isolated warm checkout with the final theorem built (docs/build-cache.md)")
    with ExitStack() as stack:
        stack.enter_context(stage(CHALLENGE, "Challenge.lean"))
        if args.export:
            stack.enter_context(stage(CONTROL, "NegativeControl.lean"))
            export(args.export.absolute())
        else:
            subprocess.run(["lake", "comparator", *flags], cwd=ROOT, check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode)
    except (OSError, ValueError, RuntimeError, EOFError) as e:
        sys.exit(f"Comparator setup failed: {e}")
