"""Check the formal proofs from source. Python 3.10+, Lean 4.24.0, Std only."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FILES = "Cube Sums Dist InterTriple Inter Extend HoleDefs ExtendHoles ExtendRandom ExtendSimplex Exception OptTail OptHistogram Average OptMean OptMeanCoins OptDefs OptTables OptInter OptPay OptCases OptWeights OptCoeffs OptPartition OptProof OptFast OptPoly OptProfile OptCheck OptSym OptCancel OptPSD OptGram OptGramExpand OptRead OptCharge OptPayBound OptRowT OptPrice OptRadial OptCount OptPadding OptMain Minimax S17Sums S17Defs S17Charge S17Sym S17Cancel S17Count S17PayBound S17RowT S17Price S17Gram S17GramExpand S17Read S17Radial S17Bridge S17CertData S17CertProfile S17CertTables S17Cert ExtendUpper ExtendList S17PadInput S17Pad S17Main S128Guard S128F S128Defs S128PriceDefs S128Overlap S128Six S128RowF S128Price S128Gram S128GramExpand S128Read S128Extra S128Radial S128Roots S128Eight S128Energy S128EnergyRead S128Bridge S128CertData S128CertTables S128CertProfile S128CertPoly S128Cert S128Main S128Random AuditRules AuditFair AuditMixed AuditBalance AuditRigid M5UpperList".split()
CHECK = set("""
Cube.Optimal.lower14 Cube.Optimal.equality14 Cube.Optimal.characterize14
Cube.Optimal.best_pair Cube.Optimal.example_pair Cube.Optimal.optimal_random
Cube.Optimal.minimax_misses Cube.Optimal.minimax_mean Cube.Optimal.translation_weighted
Cube.S17.holes57 Cube.S17.uncovered14 Cube.S17.covering14
Cube.S17.Adv.holes128 Cube.S17.Adv.uncovered14 Cube.S17.Adv.covering14
Cube.S17.Adv.weightedMiss Cube.S17.Adv.equalized Cube.Audit.fair_necessary Cube.Audit.fair_sufficient
Cube.Audit.unique_receiver Cube.Audit.private_invariance Cube.Audit.mean_saturation Cube.UpperList.upper28
Cube.Audit.threshold_unique Cube.Audit.threshold_private
Cube.Audit.Balance.centers Cube.Audit.Balance.weight_bound Cube.Audit.Balance.joint_histogram
Cube.Audit.list_bound Cube.Audit.mean_iff Cube.Audit.misses_iff Cube.Audit.uniform_hist
""".split())


def main():
    lean = Path(sys.argv[1]).resolve() if len(sys.argv)>1 and sys.argv[1] != "--replay" else "lean"
    version = subprocess.check_output([lean, "--version"], cwd=HERE, text=True).strip()
    print(version, flush=True)
    if "version 4.24.0," not in version:
        print("Tested with Lean 4.24.0. Other versions may need adjustments.")
    with TemporaryDirectory(prefix="fourteen-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        shutil.copy2(HERE / "lean-toolchain", tmp)
        for name in FILES:
            src = name+".lean"
            shutil.copyfile(HERE / "lean" / src, Path(tmp) / src)
            print("Checking", src, flush=True)
            result = subprocess.run([lean, "-j1", "-T4000000", "-o", name+".olean", src],
                cwd=tmp, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT)
            if result.returncode or "declaration uses 'sorry'" in result.stdout:
                raise SystemExit(result.stdout)
            for item in re.finditer(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", result.stdout):
                if set(a.strip() for a in item[2].split(',')) - {'propext','Quot.sound'}:
                    raise SystemExit("Unexpected axiom in "+item[0])
                if item[1] in CHECK:
                    print(item[0], flush=True)
                    CHECK.remove(item[1])
        if CHECK:
            raise SystemExit(f"Missing #print axioms results for {sorted(CHECK)}")
        if "--replay" in sys.argv[1:]:
            print("Replaying the declarations of each project module over its imports", flush=True)
            shutil.copyfile(HERE/"ReplayProofs.lean", Path(tmp)/"ReplayProofs.lean")
            for name in FILES:
                replay = subprocess.run([lean, "-j1", "-s65536", "--run", "ReplayProofs.lean", name],
                            cwd=tmp, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
                print(replay.stdout, end="", flush=True)
                if replay.returncode or not replay.stdout.strip().startswith("PASS " + name + " ") or "PANIC" in replay.stdout:
                    raise SystemExit("Replay failed.")
    print("PASS. All modules were rebuilt in an empty temporary folder.")


if __name__ == "__main__":
    main()
