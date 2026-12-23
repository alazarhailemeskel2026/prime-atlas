"""Optional additional type check of the thirteen named results using Nanoda.

Both executables are provided by the reviewer. The file passed to the checker
is produced by the Lean 4.24.0 exporter, not by a different Lean toolchain.
"""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import re

def digest(file):
    h = sha256()
    with file.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()

def check(path, env, exporter, checker):
    goals = [s[1:] for s in (path / "modules.txt").read_text(encoding="ascii").splitlines()
             if s.startswith("+")]
    print("Checking the dependency closure of", len(goals), "targets with Nanoda.", flush=True)
    print("Exporter SHA256", digest(exporter), flush=True)
    print("Checker SHA256", digest(checker), flush=True)
    data = path / "goals.ndjson"
    with data.open("xb") as f:
        subprocess.run([str(exporter), "Erdos1183PartI", "Erdos1183Paired", "--", *goals],
                       stdout=f, env=env, cwd=path, check=True)
    with data.open("rb") as f:
        metadata = json.loads(f.readline())["meta"]
    if (metadata["lean"]["version"] != "4.24.0"
            or metadata["lean"]["githash"] != "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
            or metadata["format"]["version"] != "3.1.0"):
        raise ValueError("Unexpected exporter or Lean version")
    print("Export SHA256", digest(data), flush=True)
    pretty = path / "listed.txt"
    pretty.touch(exist_ok=False)
    settings = {
        "export_file_path": data.name, "num_threads": 1,
        "nat_extension": True, "string_extension": True,
        "print_success_message": True, "print_axioms": True,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "unpermitted_axiom_hard_error": True,
        "unknown_pp_declar_hard_error": True,
        "pp_declars": goals, "pp_output_path": pretty.name,
        "pp_options": {"proofs": False},
    }
    cfg = path / "nanoda.json"
    cfg.write_text(json.dumps(settings, indent=2), encoding="utf8")
    run = subprocess.run([str(checker), cfg.name], cwd=path, env=env, check=True,
                         stdout=subprocess.PIPE, text=True, encoding="utf8")
    print(run.stdout, end="", flush=True)
    if (not re.search(r"Checked \d+ declarations with no errors", run.stdout)
            or "skipping" in run.stdout.lower()):
        raise RuntimeError("The external checker did not confirm an unskipped check")
    reported = pretty.read_text(encoding="utf8")
    for name in goals:
        if not re.search(r"(?m)^theorem\s+" + re.escape(name) + r"\s", reported):
            raise RuntimeError("Missing target in Nanoda output: " + name)
        print("External theorem", name, flush=True)
    print("PASS. Nanoda checked all named targets and their exported dependencies.", flush=True)
