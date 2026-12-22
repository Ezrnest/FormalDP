#!/usr/bin/env python
"""Verify portable Git locks and the actual dependency checkouts used by Lake."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4.git"
REVISION = re.compile(r"[0-9a-f]{40}")


def git(path: Path, *args: str) -> str:
    result = subprocess.run(["git", "-C", str(path), *args], text=True,
                            capture_output=True, check=True)
    return result.stdout.strip()


def check_dependencies(root: Path = ROOT) -> int:
    root = root.resolve()
    config = tomllib.loads((root / "lakefile.toml").read_text())
    manifest = json.loads((root / "lake-manifest.json").read_text())
    requirements = config.get("require", [])
    mathlib = [p for p in requirements if p.get("name") == "mathlib"]
    if len(mathlib) != 1:
        raise ValueError("Expected exactly one Mathlib requirement")
    mathlib = mathlib[0]
    if (mathlib.get("git") != MATHLIB_URL or "path" in mathlib
            or not REVISION.fullmatch(mathlib.get("rev", ""))):
        raise ValueError("Mathlib must use the official Git URL and a full commit hash")
    packages = manifest["packages"]
    names = [p["name"] for p in packages]
    if len(names) != len(set(names)) or names.count("mathlib") != 1:
        raise ValueError("Duplicate package names or missing Mathlib lock")
    locked_mathlib = next(p for p in packages if p["name"] == "mathlib")
    if (locked_mathlib.get("rev") != mathlib["rev"]
            or locked_mathlib.get("inputRev") != mathlib["rev"]
            or locked_mathlib.get("url") != mathlib["git"]):
        raise ValueError("Mathlib configuration and manifest disagree")
    package_dir = root / manifest["packagesDir"]
    if Path(manifest["packagesDir"]).is_absolute():
        raise ValueError("The package directory must be relative")
    package_dir.resolve().relative_to(root)
    for package in packages:
        name = package["name"]
        if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise ValueError(f"Invalid package name: {name}")
        if (package.get("type") != "git"
                or not REVISION.fullmatch(package.get("rev", ""))
                or not package.get("url", "").startswith("https://")):
            raise ValueError(f"{name}: expected an HTTPS Git dependency with a full revision")
        checkout = package_dir / name
        checkout.resolve().relative_to(root)
        if not checkout.is_dir():
            raise ValueError(f"{name}: missing checkout; run lake update")
        if Path(git(checkout, "rev-parse", "--show-toplevel")).resolve() != checkout.resolve():
            raise ValueError(f"{name}: not a standalone dependency checkout")
        if git(checkout, "rev-parse", "HEAD") != package["rev"]:
            raise ValueError(f"{name}: checkout revision differs from manifest")
        if git(checkout, "status", "--porcelain", "--untracked-files=no"):
            raise ValueError(f"{name}: tracked dependency files have local changes")
        # Ignored build caches are allowed; additional Lean sources are not.
        untracked = git(checkout, "ls-files", "--others", "--exclude-standard").splitlines()
        if any(Path(p).suffix == ".lean" for p in untracked):
            raise ValueError(f"{name}: untracked Lean sources can change the dependency")
    project_toolchain = (root / "lean-toolchain").read_text().strip()
    dependency_toolchain = (package_dir / "mathlib/lean-toolchain").read_text().strip()
    if project_toolchain != dependency_toolchain:
        raise ValueError("Project and Mathlib toolchains disagree")
    return len(packages)


if __name__ == "__main__":
    try:
        count = check_dependencies()
        print(f"Dependencies valid: {count} Git revisions, clean sources, matching Lean toolchain.")
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        print(f"Dependency verification failed: {error}", file=sys.stderr)
        sys.exit(1)
