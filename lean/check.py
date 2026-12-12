"""Rebuild the selected local Lean modules from source and replay their declarations."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NAMES = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_']*)*")
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def run(*args, env=None, echo=True):
    result = subprocess.run(args, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    if echo or result.returncode:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def dependencies():
    """Use Lake's locked dependencies but never a previous local proof build."""
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {version}," not in run("lean", "--version"):
        raise SystemExit("The compiler does not match lean-toolchain")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = ROOT / manifest["packagesDir"]
    paths = []
    for entry in manifest["packages"]:
        directory = packages / entry["name"]
        head = run("git", "-C", directory, "rev-parse", "HEAD", echo=False).strip()
        if head != entry["rev"]:
            raise SystemExit(f"Revision mismatch in {directory}")
        print(f'{entry["name"]} {head}', flush=True)
        paths.append(str((directory / ".lake/build/lib/lean").resolve()))
    return paths


def plan(registry, targets):
    if set(registry) != {p.stem for p in ROOT.glob("*.lean")}:
        raise SystemExit("Source files and proofs.json disagree")
    seen, visiting, order = set(), set(), []

    def visit(module):
        if module in seen:
            return
        if module in visiting:
            raise SystemExit(f"Local import cycle at {module}")
        if module not in registry or not NAMES.fullmatch(module):
            raise SystemExit(f"Unknown module {module}")
        if not registry[module] or not all(NAMES.fullmatch(t) for t in registry[module]):
            raise SystemExit(f"Invalid declaration list for {module}")
        visiting.add(module)
        source = (ROOT / f"{module}.lean").read_text()
        for dep in re.findall(r"^import\s+([A-Za-z0-9_.]+)", source, re.M):
            if dep in registry:
                visit(dep)
            elif not dep.startswith(("Mathlib.", "Std.", "Lean.", "Init.")) and dep not in {
                    "Mathlib", "Std", "Lean", "Init"}:
                raise SystemExit(f"Unregistered import {dep}")
        visiting.remove(module)
        seen.add(module)
        order.append(module)

    for name in targets or registry:
        visit(name)
    return order


def audit(text, expected=()):
    found = set()
    for match in AXIOMS.finditer(text):
        name, axioms = match.groups()
        found.add(name)
        extra = {a.strip() for a in (axioms or "").split(",") if a.strip()} - STANDARD
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
    missing = set(expected) - found
    if missing:
        raise SystemExit(f"Missing axiom reports for {sorted(missing)}")


def objects(directory, name):
    """Fingerprint every local object part, including any private declarations."""
    base = directory / f"{name}.olean"
    parts = [base, *sorted(directory.glob(f"{name}.olean.*"))]
    for path in parts:
        if path.is_symlink() or not path.is_file() or path.stat().st_size == 0:
            raise SystemExit(f"Missing or invalid compiler output: {path.name}")
    files = {p.name: hashlib.sha256(p.read_bytes()).digest() for p in parts}
    if (base.name + ".server" in files) != (base.name + ".private" in files):
        raise SystemExit(f"Incomplete object parts for {name}")
    return files


def replay(name, directory, env, compile_cmd):
    """Replay precisely the freshly compiled local module via pinned LeanChecker."""
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise SystemExit(f"Expected a single module name: {name}")
    source = directory / "KernelReplay.lean"
    source.write_text(
        "import LeanChecker\nopen Lean\n#eval do\n"
        "  initSearchPath (← findSysroot)\n"
        f'  let target := Name.mkSimple "{name}"\n'
        f'  unless (← findOLean target) == (System.FilePath.mk {json.dumps(str(directory / (name + ".olean")))}) do\n'
        '    throw <| IO.userError "Unexpected module path"\n'
        '  replayFromImports target\n'
        f'  IO.println "replaying {name}"\n'
    )
    output = run(*compile_cmd, "-R", directory, source, env=env)
    if output.splitlines() != [f"replaying {name}"]:
        raise SystemExit(f"No unambiguous kernel replay for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="Root modules, default all")
    args = parser.parse_args()
    os.chdir(ROOT)
    registry = json.loads((ROOT / "proofs.json").read_text())
    order = plan(registry, args.modules)
    paths = dependencies()
    with tempfile.TemporaryDirectory(prefix="lean-check-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]), LEAN_NUM_THREADS="1")
        compile_cmd = ["lean", "-j1", "-DwarningAsError=true"]
        built = {}
        directory = Path(tmp)
        for name in order:
            print(f"Compiling {name}", flush=True)
            obj = Path(tmp, f"{name}.olean")
            audit(run(*compile_cmd, "-o", obj, name + ".lean", env=env))
            built[name] = objects(directory, name)
        expected = [t for name in order for t in registry[name]]
        report = Path(tmp, "AxiomReport.lean")
        report.write_text("".join(f"import {m}\n" for m in order) +
                          "".join(f"#print axioms {t}\n" for t in expected))
        audit(run(*compile_cmd, "-R", tmp, report, env=env), expected)
        for name in order:
            if built[name] != objects(directory, name):
                raise SystemExit(f"Object changed before replay: {name}")
            replay(name, directory, env, compile_cmd)
        for name in order:
            if built[name] != objects(directory, name):
                raise SystemExit(f"Object changed during replay: {name}")
    print(f"Checked {len(order)} modules and {len(expected)} named declarations.")


if __name__ == "__main__":
    main()
