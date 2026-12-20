"""Clean replay of the arithmetic proof of Conjecture 4.9.
Run from the extracted folder in the Lean 4.24.0 / Mathlib 4.24.0 environment.
Example: lake env python path/to/replay_49.py
No downloads, global setup or caller-supplied Lean flags are used here.
"""
import pathlib, os, re, shutil, subprocess, sys, tempfile, hashlib
P=pathlib.Path
sources="NormFactor JacobiTools Numerators JacobiSwitch Diagonal NormWitness Membership Conjecture49 Printed49 RationalSign Axis Transfer FactorTransfer Universal49 ParityWitness SignCriterion Sharp49 Class49".split()
def check(src,utility):
    exe=shutil.which('lean')
    if not exe:raise SystemExit("Put Lean 4.24.0 on PATH and the matching Mathlib build on LEAN_PATH.")
    version=subprocess.run([exe,'--version'],check=True,text=True,capture_output=True).stdout
    if not re.search(r'\b4\.24\.0\b',version):raise SystemExit("Use Lean 4.24.0.")
    print(version.strip(),flush=True)
    env=os.environ.copy()
    paths=[str(P(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix='evans49-') as name:
        d=P(name)
        # Search fresh local modules first. Precompiled user modules from the source
        # directory are not copied into the new directory.
        env['LEAN_PATH']=os.pathsep.join([str(d)]+[p for p in paths if P(p)!=src.resolve()])
        shutil.copyfile(utility,d/'ReplayProofs.lean')
        print('ReplayProofs.lean',hashlib.sha256(utility.read_bytes()).hexdigest(),flush=True)
        def run(*args):
            r=subprocess.run([exe,'-j1','-M1600','-s65536',*args],cwd=d,env=env,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
            s=r.stdout.strip()
            if s:print(s,flush=True)
            if r.returncode or re.search(r'sorryAx|warning:|error:',s):
                raise RuntimeError("Lean diagnostics require review")
            return s
        n=0
        for m in sources:
            filename=m+'.lean'
            origin=src/filename
            data=origin.read_bytes()
            if re.search(rb'\b(sorry|admit|native_decide|axiom)\b',data):
                raise ValueError("Unexpected proof keyword in "+filename)
            (d/filename).write_bytes(data)
            print(filename,hashlib.sha256(data).hexdigest(),flush=True)
            report=run('-o',m+'.olean',filename)
            main={'Printed49':['printedWitness','printedConclusion'],
                  'Universal49':['every_odd','every_input','universal49'],
                  'ParityWitness':['parity_input'],'SignCriterion':['opposite_sign','sign_criterion'],
                  'Sharp49':['local_iff','sharp49'],
                  'Class49':['Forms49.class49','Forms49.conjecture49']}
            if m in main:
                for th in main[m]:
                    if "'NormFactor."+th+"' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report:
                        raise RuntimeError("Check the dependencies of "+th)
            result=run('--run','ReplayProofs.lean',m)
            match=re.fullmatch(r'PASS '+m+r'\s+replayed (\d+), skipped 0 unsafe or partial declarations #\[\]',result)
            if not match:raise RuntimeError("Replay did not pass for "+m)
            n+=int(match[1])
        print("PASS",len(sources),"modules,",n,"declarations, zero skipped.",flush=True)
if __name__=='__main__':
    folder=P(__file__).resolve().parent
    check(folder,folder/'ReplayProofs.lean')
