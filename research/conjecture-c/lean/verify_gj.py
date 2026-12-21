"""Build a fresh copy of the named Lean modules and replay their declarations.

A prepared Lean 4.24.0 installation and a local mathlib v4.24.0 build
are required. This script invokes Lean directly and does not fetch packages.
Call from the project folder with --mathlib PATH_TO_BUILT_MATHLIB.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN_VERSION = "4.24.0"
MATH_COMMIT = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
RELATED = HERE.parent.parent
LOCAL_LEAN = RELATED / "formal" / "lean-4.24.0-windows" / "bin" / "lean.exe"
LOCAL_MATH = RELATED / "real-lean" / "mathlib"
IMPORT = re.compile(r"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+([\w.]+)")
SYSTEM = {"Mathlib", "Lean", "Std", "Init"}


def read(path):
    return path.read_text(encoding="utf-8-sig")


def put(path, text):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(text.encode("utf-8"))


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def project(roots):
    """Follow the one-module-per-import headers of the supplied sources."""
    ordered, active = {}, set()

    def visit(name):
        if name in ordered or name.split(".")[0] in SYSTEM:
            return
        if not re.fullmatch(r"[A-Za-z_]\w*", name) or name in active:
            raise ValueError(f"Unexpected or cyclic module {name!r}")
        active.add(name)
        text = read(HERE / (name + ".lean"))
        # Local development may use an isolated copy of some mathlib sources.
        # The clean verification always uses canonical module names.
        text = text.replace("import GJCopy.", "import Mathlib.")
        for parent in IMPORT.findall(text):
            visit(parent)
        active.remove(name)
        ordered[name] = text

    for root in roots:
        visit(root)
    if not ordered:
        raise ValueError("No project sources selected")
    return ordered


def stock_imports(math, cache, sources):
    """Return the exact stock mathlib sources missing from a partial cache."""
    ordered = {}

    def visit(name):
        if name in ordered or not name.startswith("Mathlib."):
            return
        relative = Path(*name.split("."))
        if (cache / relative).with_suffix(".olean").is_file():
            return
        source = read((math / relative).with_suffix(".lean"))
        for parent in IMPORT.findall(source):
            visit(parent)
        ordered[name] = source

    for source in sources.values():
        for name in IMPORT.findall(source):
            visit(name)
    return ordered


def package_paths(math):
    data = json.loads(read(math / "lake-manifest.json"))
    packages = math / data.get("packagesDir", ".lake/packages")
    if not packages.is_dir() and math.parent.name == "packages":
        packages = math.parent
    paths = [packages / item["name"] / ".lake/build/lib/lean"
             for item in reversed(data["packages"])]
    return [path for path in paths if path.is_dir()]


def clean_check(math, lean, sources, audit, work):
    cache = math / ".lake/build/lib/lean"
    if not (cache / "Mathlib").is_dir():
        raise ValueError(f"No built mathlib in {cache}")
    version = subprocess.check_output([lean, "--short-version"], cwd=HERE, text=True).strip()
    if version != LEAN_VERSION:
        raise ValueError(f"Lean {LEAN_VERSION} required, found {version}")
    expected = "leanprover/lean4:v" + LEAN_VERSION
    if read(math / "lean-toolchain").strip() != expected:
        raise ValueError("The mathlib checkout uses a different Lean toolchain")
    extra = stock_imports(math, cache, sources)
    live = work / "check"
    live.mkdir()
    if extra:
        # Lean picks the first directory containing Mathlib for every import.
        # Use a private copy so a partial build can be extended without writing
        # anything to the original project or its caches.
        print(f"Preparing a temporary mathlib copy for {len(extra)} missing modules", flush=True)
        local = work / "stock"
        for p in (cache / "Mathlib").rglob("*"):
            if p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir")):
                target = local / p.relative_to(cache)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(p, target)
        cache = local
    libdir = subprocess.check_output([lean, "--print-libdir"], cwd=HERE, text=True).strip()
    paths = [str(live), libdir, str(cache), *map(str, package_paths(math))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
    cmd = [lean, "-j1", "-s65536", "-M1150", "-t0"]
    transcript = []

    def run(cwd, args):
        result = subprocess.run(cmd + args, cwd=cwd, env=env, text=True,
                                encoding="utf-8", stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        transcript.append(result.stdout)
        result.check_returncode()

    def build(cwd, modules):
        for name, source in modules.items():
            path = Path(*name.split("."))
            put((cwd / path).with_suffix(".lean"), source)
            title = f"Building {name}  sha256 {digest(source)}"
            print(title, flush=True)
            transcript.append(title + "\n")
            run(cwd, ["-o", str(path.with_suffix(".olean")), str(path.with_suffix(".lean"))])

    build(cache, extra)
    cmd.append("-DwarningAsError=true")
    build(live, sources)
    put(live / "AuditGJ.lean", audit)
    run(live, ["--run", "AuditGJ.lean", *sources])
    if f"PASS {len(sources)} modules," not in transcript[-1]:
        raise ValueError("Missing replay confirmation")
    return "".join(transcript)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", nargs="*", help="root module names, omitting .lean")
    parser.add_argument("--mathlib", type=Path, help="path to a prepared mathlib checkout")
    parser.add_argument("--lean", type=Path, help="path to the Lean 4.24.0 executable")
    parser.add_argument("--export", type=Path, help="new directory for a source-only release")
    opts = parser.parse_args()
    if opts.export and opts.export.exists():
        parser.error("Please choose a new --export directory")
    manifest_path = HERE / "GJ-manifest.json"
    manifest = json.loads(read(manifest_path)) if manifest_path.is_file() else {}
    if manifest and not opts.mathlib:
        parser.error("Provide --mathlib PATH_TO_BUILT_MATHLIB")
    math = (opts.mathlib or LOCAL_MATH).resolve()
    if not math.is_dir():
        parser.error("Provide --mathlib PATH_TO_BUILT_MATHLIB")
    lean = opts.lean or (LOCAL_LEAN if not manifest and LOCAL_LEAN.is_file() else shutil.which("lean"))
    if not lean:
        parser.error("Provide --lean PATH_TO_LEAN")
    lean = str(Path(lean).absolute())
    roots = opts.roots or manifest.get("roots") or [
        "GJDensityIntervals", "GJDensityAmbient", "GJProjectionBridge"]
    sources = project(roots)
    audit = read(HERE / "AuditGJ.lean")
    files = {k + ".lean": v for k, v in sources.items()}
    files["AuditGJ.lean"] = audit
    files["verify_gj.py"] = read(Path(__file__))
    files["lean-toolchain"] = (read(HERE / "lean-toolchain") if manifest else
                               f"leanprover/lean4:v{LEAN_VERSION}\n")
    hashes = {key: digest(value) for key, value in files.items()}
    if manifest:
        for key, value in hashes.items():
            if manifest["sha256"].get(key) != value:
                raise ValueError(f"Source digest mismatch for {key}")
    print("Lean", LEAN_VERSION, "roots", ", ".join(roots), flush=True)
    with tempfile.TemporaryDirectory(dir=HERE, prefix=".gj-check-") as temp:
        work = Path(temp).resolve()
        if work.parent != HERE:
            raise ValueError("Unexpected temporary location")
        log = clean_check(math, lean, sources, audit, work)
    if opts.export:
        out = opts.export.resolve()
        out.mkdir(parents=True)
        for path, text in files.items():
            put(out / path, text)
        report = {"roots": roots, "lean": LEAN_VERSION,
                  "recommended_mathlib_revision": MATH_COMMIT, "sha256": hashes}
        put(out / "GJ-manifest.json", json.dumps(report, indent=2) + "\n")
        put(out / "replay.log", log)
        if (HERE / "VERIFY.md").is_file():
            put(out / "VERIFY.md", read(HERE / "VERIFY.md"))
        print("Exported", out)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Verification failed. {error}")
