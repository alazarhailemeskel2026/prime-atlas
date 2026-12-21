"""Rebuild the proof of the bipartite graph bound and run the Lean kernel on each declaration.
Python 3.10+; no network use. See README.md for the pinned mathlib revision.
"""
from pathlib import Path
import argparse, os, sys, hashlib, shutil, re, subprocess, tempfile, json
src = Path(__file__).resolve().parent
arg=argparse.ArgumentParser()
arg.add_argument('--lean',default='lean')
arg.add_argument('--mathlib',type=Path,required=True)
args=arg.parse_args()
exe = shutil.which(args.lean)
if exe is None:raise SystemExit('Lean was not found. Supply --lean.')
exe=Path(exe).resolve()
ml=args.mathlib.resolve()
cache=ml/'.lake/build/lib/lean'
manifest=json.loads((ml/'lake-manifest.json').read_text(encoding='utf8'))
packages=ml/manifest.get('packagesDir','.lake/packages')
if not packages.is_dir() and ml.parent.name=='packages':packages=ml.parent
deps=[packages/p['name']/'.lake/build/lib/lean' for p in reversed(manifest['packages'])]
if not (cache/'Mathlib').is_dir(): raise SystemExit('Supply a built checkout of mathlib 4.24.0.')
modules=[]
active=set()
def collect(name):
 if name in modules:return
 if name in active:raise ValueError('Cyclic import')
 if not re.fullmatch(r'DC\w+',name):raise ValueError(name)
 active.add(name)
 body=(src/(name+'.lean')).read_text(encoding='utf8')
 for parent in re.findall(r'(?m)^import\s+([\w.]+)',body):
  if parent.split('.')[0] not in {'Lean','Mathlib','Std','Init'}:collect(parent)
 active.remove(name)
 modules.append(name)
collect('DCLimit')
def report(cmd):
 proc=subprocess.run(cmd,cwd=dst,env=e,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
   encoding='utf8',errors='replace')
 if proc.stdout.strip():print(proc.stdout.rstrip(),flush=True)
 if proc.returncode:raise SystemExit('Failed: '+Path(cmd[0]).name+' ('+str(proc.returncode)+')')
 return proc.stdout
if os.name=='nt':
 import ctypes
 ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x4000)
elif hasattr(os,'nice'):
 os.nice(5)
with tempfile.TemporaryDirectory() as tmp:
 dst=Path(tmp)
 e=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[dst,cache,*[d for d in deps if d.is_dir()]])))
 if 'version 4.24.0' not in report([exe,'--version']):raise SystemExit('Use Lean 4.24.0.')
 for f in [*(m+'.lean' for m in modules),'Audit.lean']:
  shutil.copyfile(src/f,dst/f)
  print(hashlib.sha256((dst/f).read_bytes()).hexdigest(),f,flush=True)
 cmd=[exe,'-j1','-s65536','-M1750','-t0','-DwarningAsError=true']
 for i,m in enumerate(modules):
  print('Compiling',i+1,'of',len(modules),m,flush=True)
  report([*cmd,'-o',m+'.olean',m+'.lean'])
 print('Rechecking all modules with Lean.Replay',flush=True)
 log=report([*cmd,'--run','Audit.lean',*modules])
 if 'PASS '+str(len(modules))+' modules,' not in log:raise SystemExit('No replay confirmation.')

