"""Generate exact observationally equivalent but method-misaligned heating programs."""
import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DATA = ROOT / "experiments/heating/results/certified/packet.json"


def rows_for(fits, bound, ratio=None):
    x = [r["delayUs"] for r in fits]
    y = [r["occupation"] for r in fits]
    pairs = list(combinations(range(4), 2))
    cross = {(i,j): (x[i]-x[j])*(y[i]-y[j]) for i,j in pairs}
    spread = {(i,j): (x[i]-x[j])**2 for i,j in pairs}
    slope = sum(cross.values())/sum(spread.values())
    residual = {pair: cross[pair] - slope*spread[pair] for pair in pairs}
    triples = [(1,1,ratio)] if ratio is not None else product(range(1, bound+1), repeat=3)
    for weights in triples:
        if gcd(*weights) != 1:
            continue
        a = sum(weights[i]*weights[j]*residual[i,j] for i,j in combinations(range(3),2))
        b = sum(weights[i]*residual[i,3] for i in range(3))
        if not b or -a/b <= 0:
            continue
        fourth = -a/b
        ws = [k*fourth.denominator for k in weights] + [fourth.numerator]
        if len(set(ws)) == 1:
            continue
        assert gcd(*ws) == 1
        assert sum(ws[i]*ws[j]*cross[i,j] for i,j in pairs) == slope*sum(ws[i]*ws[j]*spread[i,j] for i,j in pairs)
        yield ws


def rat(n):
    return f"({n.numerator}/{n.denominator} : Rat)"


def generate(bound, ratio=None):
    fits = json.loads(DATA.read_bytes(), parse_float=Fraction)["fits"]
    rows = list(rows_for(fits, bound, ratio))
    if not rows or len(set(map(tuple,rows))) != len(rows):
        raise ValueError("Expected distinct non-uniform weighting programs")
    code = ["import SciIR.HeatingIntent", "open SciIR SciIR.Heating SciIR.HeatingIntent",
            "namespace HeatingCollisions", "-- Input SHA-256: " + hashlib.sha256(DATA.read_bytes()).hexdigest(),
            "def measured : List Fit := [" + ",\n  ".join(
                f"⟨{f['delayUs']}, {rat(f['occupation'])}, {rat(f['standardError'])}⟩" for f in fits) + "]",
            "theorem equal_weight_control : Aligned (intent measured) [3,3,3,3] := by",
            "  apply aligned_of_uniform; exact ⟨rfl, rfl, by decide +kernel⟩"]
    groups = []
    for begin in range(0, len(rows), 8):
        name = f"batch{begin//8}"
        groups.append(name)
        code += [f"def {name} : List (List Nat) := [\n  " + ",\n  ".join(map(str, rows[begin:begin+8])) + "]",
                 f"theorem {name}_checked : {name}.all (collision measured) = true := by decide +kernel"]
    rewrites = ["candidates"] + (["List.all_append"] if len(groups)>1 else []) + [g+"_checked" for g in groups]
    code += ["def candidates := " + " ++ ".join(groups),
             "theorem every_candidate (ws : List Nat) (member : ws ∈ candidates) :",
             "    run measured ws = (moments measured).rate ∧ ¬ Aligned (intent measured) ws := by",
             "  apply collision_spec", "  apply List.all_eq_true.mp _ ws member",
             "  simp only [" + ", ".join(rewrites) + "] <;> rfl",
             "#print axioms every_candidate", "#print axioms equal_weight_control", "end HeatingCollisions"]
    return "\n".join(code) + "\n", len(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=8)
    parser.add_argument("--ratio", type=int, help="check the single relative weighting (1, 1, K, d) for K >= 2")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.ratio is not None and args.ratio < 2:
        parser.error("--ratio must be at least 2")
    code, count = generate(args.bound, args.ratio)
    with TemporaryDirectory() as scratch:
        path = Path(scratch)/"HeatingCollisions.lean"
        path.write_bytes(code.encode())
        subprocess.run(["lake","env","lean",str(path)], cwd=ROOT, check=True)
        if args.out:
            args.out.write_bytes(path.read_bytes())
    print(f"Checked {count} distinct weighting programs on the measured ion fits.")
