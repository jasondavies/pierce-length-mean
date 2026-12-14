#!/usr/bin/env python3
"""Fetch the transitive Mathlib dependencies of the root Lean project."""

import json
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
    # Mathlib's cache follows imports within its own packages. Give it the
    # direct Mathlib imports from every local module, including Challenge.
    sources = sorted(ROOT.glob("*.lean"))
    sources.extend(sorted((ROOT / "PierceLengthMean").rglob("*.lean")))
    deps = subprocess.check_output(["lean", "--deps-json", *sources], cwd=ROOT)
    modules = set()
    for source, entry in zip(sources, json.loads(deps)["imports"], strict=True):
        if entry["errors"]:
            raise SystemExit(f"{source}: {entry['errors']}")
        for item in entry["result"]["imports"]:
            name = item["module"]
            if name == "Mathlib":
                raise SystemExit(f"{source} imports all of Mathlib. Use specific imports.")
            if name.startswith("Mathlib."):
                modules.add(name)

    # With no module arguments, 'cache get' downloads all of Mathlib.
    if not modules:
        raise SystemExit("No Mathlib imports found in the root Lean project.")
    subprocess.run(
        ["lake", "exe", "cache", "get", *sorted(modules)],
        cwd=ROOT,
        env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"},
        check=True,
    )


if __name__ == "__main__":
    main()
