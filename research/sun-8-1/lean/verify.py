"""Compile and replay the two Sun 8.1 modules with a built local mathlib."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

folder = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean",type=Path,required=True,help="Path to the Lean 4.24.0 executable")
parser.add_argument("--mathlib",type=Path,required=True,help="Path to a built mathlib4 checkout")
parser.add_argument("--single",action="store_true",help="Check only Sun128 and its audit")
args = parser.parse_args()
lean = args.lean.resolve()
ml = args.mathlib.resolve()
if not lean.is_file() or not (ml / ".lake/build/lib/lean").is_dir():
    parser.error("Supply a Lean executable and a mathlib checkout with built libraries.")
paths = [ml / ".lake/build/lib/lean"]
paths += sorted(x for x in (ml/".lake/packages").glob("*/.lake/build/lib/lean") if x.is_dir())
env = os.environ.copy()
env.update(LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(lean.parents[1]))

def run(cmd):
    p=subprocess.run([str(lean),*cmd],cwd=dst,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
    print(p.stdout,flush=True,end="")
    if p.returncode:raise SystemExit(p.returncode)
    return p.stdout
with tempfile.TemporaryDirectory() as name:
    dst=Path(name)
    env["LEAN_PATH"]=os.pathsep.join(map(str,[dst,*paths]))
    modules=["Sun128"] if args.single else ["Sun128","SunFamily"]
    for file in [*(m+".lean" for m in modules),"Audit.lean"]:
        shutil.copyfile(folder/file,dst/file)
        print(hashlib.sha256((dst/file).read_bytes()).hexdigest(),file,flush=True)
    if "version 4.24.0" not in run(["--version"]):
        raise SystemExit("This proof uses Lean 4.24.0.")
    for mod in modules:
        run(["-j1","-DwarningAsError=true","-o",mod+".olean",mod+".lean"])
    result=run(["-j1","--run","Audit.lean",*modules])
    if f"PASS {len(modules)} modules," not in result:raise SystemExit("No replay confirmation.")

