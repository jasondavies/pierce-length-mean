"""Rebuild every local Lean module in a fresh directory and check axiom output."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = re.findall(r'^name = "(Pierce\w+)"', (ROOT / "lakefile.toml").read_text(),
                     re.MULTILINE)


def run(*args: str, **kwargs) -> str:
    p = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, **kwargs)
    if p.returncode:
        raise SystemExit(p.stdout or f"Command failed with exit code {p.returncode}")
    return p.stdout.strip()


def verify() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path,
                        help="directory containing compiled Mathlib and its dependencies")
    parser.add_argument("--jobs", default=2, type=int, help="threads per Lean process")
    parser.add_argument("--replay", action="store_true",
                        help="also replay each compiled module with Lean's kernel")
    parser.add_argument("--audit-only", action="store_true",
                        help="use an existing Lake build to check the complete axiom list")
    opt = parser.parse_args()
    if opt.audit_only and (opt.packages or opt.replay):
        parser.error("--audit-only uses Lake and cannot be combined with --packages or --replay")
    if opt.jobs < 1:
        parser.error("--jobs must be positive")
    version = run("lean", "--version")
    if "version 4.35.0," not in version:
        raise SystemExit(f"Unexpected toolchain {version}")
    print(version, flush=True)
    if opt.audit_only:
        paths = []
    elif opt.packages is not None:
        pkgs = opt.packages.resolve()
        paths = [str(p) for p in sorted(pkgs.glob("*/.lake/build/lib/lean")) if p.is_dir()]
        if not (pkgs / "mathlib/.lake/build/lib/lean").is_dir():
            parser.error("compiled mathlib missing under --packages")
    else:
        paths = run("lake", "env", "printenv", "LEAN_PATH").splitlines()[-1].split(os.pathsep)
        local = (ROOT / ".lake/build/lib/lean").resolve()
        paths = [str(Path(p).resolve()) for p in paths if p and Path(p).resolve() != local]
    expected = [line.split()[-1] for line in (ROOT / "Axioms.lean").read_text().splitlines()
                if line.startswith("#print axioms ")]
    if len(expected) != len(set(expected)) or not expected:
        raise SystemExit("Axioms.lean has a duplicate name or is empty")
    sources = {p.stem for p in ROOT.glob("Pierce*.lean")}
    if set(MODULES) != sources:
        raise SystemExit("The module list does not match the local sources")
    declared = []
    for mod in MODULES:
        ns = []
        for line in (ROOT / f"{mod}.lean").read_text().splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif ns and line == "end " + ns[-1]:
                ns.pop()
            elif line.startswith("theorem "):
                declared.append(".".join([*ns, line.split()[1]]))
    if declared != expected:
        raise SystemExit("The axiom list must cover all public theorem statements in source order")
    lean = ("lean", "-DautoImplicit=false", "-DwarningAsError=true", f"-j{opt.jobs}")
    if opt.audit_only:
        report = run("lake", "env", *lean, "Axioms.lean")
    else:
        with tempfile.TemporaryDirectory(prefix="pierce-lean-") as build:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([build, *paths]))
            for mod in MODULES:
                print(f"Checking {mod}", flush=True)
                output = run(*lean, "-o", f"{build}/{mod}.olean", f"{mod}.lean", env=env)
                if output:
                    raise SystemExit(output)
            report = run(*lean, "Axioms.lean", env=env)
            if opt.replay:
                for mod in MODULES:
                    print(run("leanchecker", "--verbose", mod, env=env), flush=True)
    names = []
    used = set()
    for line in report.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        if not match:
            raise SystemExit(f"Unexpected Lean output {line}")
        names.append(match[1])
        axioms = set(match[2].split(", ")) if match[2] else set()
        if axioms - ALLOWED:
            raise SystemExit(f"Unexpected axiom in {line}")
        used.update(axioms)
    if names != expected:
        raise SystemExit("Lean output does not match Axioms.lean")
    print(report)
    print(f"Passed {len(names)} theorem checks. Axioms used {', '.join(sorted(used))}.")


if __name__ == "__main__":
    verify()
