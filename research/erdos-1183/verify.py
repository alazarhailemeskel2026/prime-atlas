"""Check the package, recompile every listed proof and replay the declarations.

Run "lake env python -I -B verify.py" in this directory.
Use "python -I -B verify.py --hash-only" for the file checks alone.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def digest(path):
    h = sha256()
    with path.open("rb") as data:
        for chunk in iter(lambda: data.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def validate():
    sums = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf8").splitlines()
    files = set()
    for row in sums:
        expected, name = row.split("  ", 1)
        path = (ROOT / name).resolve()
        if (name in files or ROOT not in path.parents or not path.is_file()
                or digest(path) != expected):
            raise ValueError("Check failed for " + name)
        files.add(name)
    required = {"verify.py", "modules.txt", "ReplayBundle.lean", "lean-toolchain",
                "lakefile.toml", "lake-manifest.json", "README.md", "checks.txt", "compare_statement.py",
                "Erdos1183Linear.pdf", "Guide.md", "Reader.html",
                "comparison/Question1183.lean", "comparison/Check1183.lean", "comparison/external.py",
                "navigation/ProofIndex.lean",
                "navigation/proof_nav.py", "navigation/links.tsv"}
    if not required <= files:
        raise ValueError("Incomplete manifest")
    lines = (ROOT / "modules.txt").read_text(encoding="ascii").splitlines()
    modules = [s for s in lines if not s.startswith("+")]
    targets = [s[1:] for s in lines if s.startswith("+")]
    # Keep the whole reviewed statement list and its import order bound together.
    expected_manifest = "ab542de277b09ef5bf23d16fdf29bb61b7c162cd97a9ed28e5f203034e302557"
    if (digest(ROOT / "modules.txt") != expected_manifest
            or len(modules) != 719 or len(targets) != 13
            or len(set(modules)) != len(modules)
            or len(set(targets)) != len(targets)
            or "Erdos1183.part_I" not in targets or "Erdos1183.sublattices" not in targets
            or set(name + ".lean" for name in modules) !=
               {f for f in files if f.endswith(".lean") and "/" not in f and f != "ReplayBundle.lean"}):
        raise ValueError("Malformed module manifest")
    for name in modules:
        if (re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",name) is None
                or name + ".lean" not in files):
            raise ValueError("Missing or invalid module " + name)
    paper = "paper-source/Erdos1183Linear.tex"
    if paper not in files:
        raise ValueError("Missing main TeX file")
    tex = (ROOT / paper).read_text(encoding="utf8")
    inputs = {paper} | {"paper-source/" + name + ".tex"
                        for name in re.findall(r"\\input\{([^}]+)\}", tex)}
    if len(inputs) != 21 or {f for f in files if f.startswith("paper-source/")} != inputs:
        raise ValueError("Incomplete TeX source manifest")
    print("PASS.", len(files), "files match the supplied hashes.", flush=True)
    return modules


def lean_environment(exe, path):
    env = os.environ.copy()
    prefix = subprocess.check_output([exe, "--print-prefix"], cwd=path, text=True).strip()
    paths = [Path(prefix) / "lib" / "lean", path]
    # Keep Lake's external dependencies. Ignore any project build at the root.
    for p in env.get("LEAN_PATH", "").split(os.pathsep):
        if p:
            entry = Path(p).resolve()
            if entry not in (ROOT, ROOT / ".lake" / "build" / "lib" / "lean") and entry not in paths:
                paths.append(entry)
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["LEAN_NUM_THREADS"] = "1"
    return env


def compile_all(modules, compare=None, trace=False, external=None):
    test = None
    if compare is not None:
        import importlib.util
        spec = importlib.util.spec_from_file_location("formal", ROOT / "compare_statement.py")
        formal = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(formal)
        test = formal.comparison(compare)
        print("Checking the original definitions and goal of Part I at", formal.REVISION, flush=True)
    exe = shutil.which("lean")
    if not exe:
        raise RuntimeError("Set up Lean 4.24.0 and use lake env.")
    with tempfile.TemporaryDirectory(dir=ROOT) as wd:
        path = Path(wd)
        for name in modules + ["ReplayBundle"]:
            shutil.copy2(ROOT / (name + ".lean"), path)
        shutil.copy2(ROOT / "modules.txt", path)
        env = lean_environment(exe, path)

        def run(*args):
            subprocess.run([exe, "-j1", "-s65536", *args], env=env, cwd=path, check=True)

        version = subprocess.check_output([exe, "--version"], cwd=path, env=env, text=True).strip()
        print(version, flush=True)
        if not re.search(r"\bversion 4\.24\.0(?:,|\s|\))", version):
            raise RuntimeError("This release requires Lean 4.24.0")
        for filename in ("Question1183.lean","Check1183.lean"):
            shutil.copy2(ROOT / "comparison" / filename, path)
        run("-o", "Question1183.olean", "Question1183.lean")
        for i, name in enumerate(modules, 1):
            print(f"Building {i}/{len(modules)} {name}", flush=True)
            run("-o", name + ".olean", name + ".lean")
        run("--run", "ReplayBundle.lean", "modules.txt")
        run("--run", "Check1183.lean", "Erdos1183PartI.olean", "Erdos1183Linear.olean")
        if test is not None:
            (path / "ComparePartI.lean").write_bytes(test.encode("utf8"))
            run("ComparePartI.lean")
            print("PASS. The project theorem supplies the selected Part I statement.", flush=True)
        if trace:
            import sys
            shutil.copy2(ROOT / "navigation" / "ProofIndex.lean", path)
            run("--run", "ProofIndex.lean", "modules.txt", "fresh.tsv")
            # The index is a navigation aid. Project theorem checks do not depend on it.
            for label, source in [("Supplied", ROOT / "navigation" / "links.tsv"),
                                  ("Rebuilt", path / "fresh.tsv")]:
                normalized = source.read_bytes().replace(b"\r\n", b"\n")
                print(label + " proof index SHA256", sha256(normalized).hexdigest(), flush=True)
            subprocess.run([sys.executable, "-I", "-B", str(ROOT / "navigation" / "proof_nav.py"),
                            str(path / "fresh.tsv")], check=True)
        if external:
            import importlib.util
            spec = importlib.util.spec_from_file_location("checker", ROOT / "comparison" / "external.py")
            checker = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(checker)
            checker.check(path, env, *external)
        print("PASS. The requested proof checks are complete.", flush=True)

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hash-only", action="store_true")
    p.add_argument("--compare", type=Path, metavar="1183.lean",
                   help="also check Part I extracted from the pinned Formal Conjectures file")
    p.add_argument("--trace", action="store_true",
                   help="trace the two main inputs using a new proof reference index")
    p.add_argument("--external", nargs=2, type=Path, metavar=("LEAN4EXPORT", "NANODA"),
                   help="also check the named theorems with a separate exporter and type checker")
    args = p.parse_args()
    if args.external:
        args.external = [tool.resolve() for tool in args.external]
        if not all(tool.is_file() and os.access(tool, os.X_OK) for tool in args.external):
            p.error("provide both external executable paths")
    if args.hash_only and (args.compare or args.trace or args.external):
        p.error("optional proof checks require a full build")
    names = validate()
    if not args.hash_only:
        compile_all(names, compare=args.compare, trace=args.trace, external=args.external)

