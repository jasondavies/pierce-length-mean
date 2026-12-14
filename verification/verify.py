"""Check the local Lean proofs and every public theorem's axiom dependencies."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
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


def declarations() -> list[str]:
    """Check the source conventions and the public import graph used in this project."""
    sources = {p.stem for p in ROOT.glob("*.lean")} - {"Axioms"}
    if len(MODULES) != len(sources) or set(MODULES) != sources:
        raise SystemExit("The module list does not match the local sources")
    audit = (ROOT / "Axioms.lean").read_text().splitlines()
    if [s for s in audit if s.startswith("import ")] != ["import PierceResults"]:
        raise SystemExit("The audit should use the single public entry point")
    expected = [s.split()[-1] for s in audit if s.startswith("#print axioms ")]
    if len(expected) != len(set(expected)) or not expected:
        raise SystemExit("Axioms.lean has a duplicate name or is empty")
    declared = []
    imports = {}
    for mod in MODULES:
        source = (ROOT / f"{mod}.lean").read_text()
        deps = re.findall(r"^public import (Pierce\w+)$", source, re.MULTILINE)
        if missing := set(deps) - imports.keys():
            raise SystemExit(f"{mod} must follow its dependencies {sorted(missing)}")
        imports[mod] = {mod}.union(*(imports[d] for d in deps))
        ns = []
        for line in source.splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif ns and line == "end " + ns[-1]:
                ns.pop()
            elif line.startswith("theorem "):
                declared.append(".".join([*ns, line.split()[1]]))
    if imports.get("PierceResults") != sources:
        raise SystemExit("PierceResults must publicly import all the proof modules")
    if declared != expected:
        raise SystemExit("The axiom list must cover all public theorem statements in source order")
    return expected


def audit_axioms(report: str, expected: list[str]) -> None:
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
    print(f"Passed {len(names)} theorem checks. Axioms used {', '.join(sorted(used))}.",
          flush=True)


def check_export(path: Path, expected: list[str]) -> None:
    """Read the names and declaration headers of Lean 4.35's NDJSON export.

    This tests coverage. Checking proof terms is the separate job of lake check.
    """
    names = {0: ""}
    found = set()
    axioms = set()
    digest = sha256()
    with path.open("rb") as f:
        for row in f:
            digest.update(row)
            if row.startswith(b'{"in":'):
                entry = json.loads(row)
                part = entry.get("str") or entry["num"]
                parent = names[part["pre"]]
                component = part["str"] if "str" in part else str(part["i"])
                names[entry["in"]] = (parent + "." if parent else "") + component
            elif row.startswith(b'{"thm":'):
                found.add(names[json.loads(row)["thm"]["name"]])
            elif row.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(row)["axiom"]["name"]])
    if missing := set(expected) - found:
        raise SystemExit(f"Missing exported theorems {sorted(missing)}")
    if axioms != ALLOWED:
        raise SystemExit(f"Unexpected exported axiom list {sorted(axioms)}")
    print(f"Export contains all {len(expected)} results among {len(found)} theorems.")
    print(f"Exported axioms {', '.join(sorted(axioms))}.")
    print(f"{digest.hexdigest()}  {path}", flush=True)


def export(path: Path, expected: list[str], env: dict[str, str]) -> None:
    tool = Path(run("lean", "--print-prefix")) / "bin/leanexport"
    print(f"Exporting proofs to {path}", flush=True)
    with path.open("xb") as dest:
        subprocess.run([tool, "PierceResults", "--", *expected], cwd=ROOT,
                       stdout=dest, env=env, check=True)
    check_export(path, expected)


def verify() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path,
                        help="directory containing compiled Mathlib and its dependencies")
    parser.add_argument("--jobs", default=2, type=int, help="threads per Lean process")
    parser.add_argument("--replay", action="store_true",
                        help="also replay each compiled module with Lean's kernel")
    parser.add_argument("--audit-only", action="store_true",
                        help="use an existing Lake build to check the complete axiom list")
    parser.add_argument("--export", type=Path, metavar="FILE",
                        help="write a new NDJSON proof export for lake check --from-export")
    opt = parser.parse_args()
    if opt.audit_only and (opt.packages or opt.replay):
        parser.error("--audit-only uses Lake and cannot be combined with --packages or --replay")
    if opt.jobs < 1:
        parser.error("--jobs must be positive")
    if opt.export and (opt.export.exists() or not opt.export.parent.is_dir()):
        parser.error("--export requires a new file in an existing directory")
    version = run("lean", "--version")
    if "version 4.35.0," not in version:
        raise SystemExit(f"Unexpected toolchain {version}")
    print(version, flush=True)
    expected = declarations()
    lean = ("lean", "-DautoImplicit=false", "-DwarningAsError=true", f"-j{opt.jobs}")
    if opt.packages is not None:
        pkgs = opt.packages.resolve()
        packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
        paths = [str(pkgs / p["name"] / ".lake/build/lib/lean") for p in packages]
        if not (pkgs / "mathlib/.lake/build/lib/lean").is_dir():
            parser.error("compiled mathlib missing under --packages")
    else:
        paths = run("lake", "env", "printenv", "LEAN_PATH").splitlines()[-1].split(os.pathsep)
        paths = [str(Path(p).resolve()) for p in paths if p]
    if opt.audit_only:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
        audit_axioms(run(*lean, "Axioms.lean", env=env), expected)
        if opt.export:
            export(opt.export, expected, env)
        return
    local = (ROOT / ".lake/build/lib/lean").resolve()
    with tempfile.TemporaryDirectory(prefix="pierce-lean-") as build:
        search = [build, *(p for p in paths if Path(p).resolve() != local)]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(search))
        for mod in MODULES:
            print(f"Checking {mod}", flush=True)
            output = run(*lean, "-o", f"{build}/{mod}.olean", f"{mod}.lean", env=env)
            if output:
                raise SystemExit(output)
        audit_axioms(run(*lean, "Axioms.lean", env=env), expected)
        if opt.export:
            export(opt.export, expected, env)
        if opt.replay:
            for mod in MODULES:
                print(run("leanchecker", "--verbose", mod, env=env), flush=True)
            print(f"Replayed {len(MODULES)} local proof modules.")


if __name__ == "__main__":
    verify()
