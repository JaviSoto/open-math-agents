"""Replay the fifty remaining (11,101) exponent lines for OEIS A245212.

Usage on the formal-conjectures pin, with RankThreePowerCert245212 and
RankThreeNineTight245212 compiled to /private/tmp:
    python3 rank_three_nine_final_rows_245212.py --jobs 4
Each ordinary Lean check uses the kernel's decision procedure. The final
module uses the proved 34/16 bound, without assuming a finite range for r.
"""
import argparse
from pathlib import Path

from rank_three_eight_join_245212 import check_nodes
from rank_three_middle_blocks_245212 import joins
from rank_three_power_source_245212 import atom


def graph():
    cases = ((11, 101, 34), (101, 11, 16))
    nodes = {}
    roots = []
    for s, p, bound in cases:
        names = []
        for first in range(1, bound + 1, 3):
            last = min(first + 2, bound)
            name = f"NineFinalRows{s}From{first}"
            code = ["import RankThreePowerCert245212",
                    f"/-! Fixed exponent rows {first} through {last} at base {s}. -/",
                    "namespace OMA.NineFinal245212",
                    "open OMA.RankThreePowerCert245212 OMA.RankThreePowerPrefix245212",
                    "open OMA.CofactorEulerPair245212 (every)", "open OMA.RankThreeMiddle245212 (joinEvery)",
                    "set_option maxRecDepth 65536","set_option maxHeartbeats 4000000"]
            for e in range(first, last + 1):
                code.append(atom(s, e, p, 12, False, k=9))
            proof = joins([f"(single (f:=atom 9 {s} {p}) e{s}_{e}_{p})" for e in range(first, last + 1)])
            code.append(f"theorem rows{s}_{first} : every {first} {last} (atom 9 {s} {p})=true := {proof}")
            code.append("end OMA.NineFinal245212")
            nodes[name] = (("RankThreePowerCert245212",), "\n".join(code) + "\n")
            names.append(name)
        roots.extend(names)
    deps = (*roots, "RankThreeNineTight245212")
    text = [*("import "+d for d in deps), "/-! Join the fifty fixed-exponent certificates. -/",
            "namespace OMA.NineFinal245212",
            "open OMA.RankThreePowerPrefix245212 OMA.RankThreeMiddle245212",
            "open OMA.CofactorEulerPair245212 (every)", "open scoped ArithmeticFunction.sigma",
            "open private OMA.CofactorEulerPair245212.checked from CofactorEulerDecision245212"]
    for s, p, end in cases:
        proof = joins([f"rows{s}_{first}" for first in range(1, end + 1, 3)])
        text.append(f"theorem bounded{s} : every 1 {end} (atom 9 {s} {p})=true := {proof}")
    text += ["theorem exclude {r a b c : ℕ} (rp : r.Prime) (qr : 101<r) (ap : 0<a) (bp : 0<b) (cp : 0<c) :",
             "    OeisA245212.a (512*11^a*101^b*r^c)≠(σ 1 (512*11^a*101^b*r^c):ℤ) := by",
             "  intro hit",
             "  have p : 11<r := by omega",
             "  rcases OMA.RankThreeNineTight245212.tight rp qr ap bp cp hit with aa|bb",
             "  · exact atom_sound (s:=11) (p:=101) (by decide) (by decide) rp (by decide) (by decide) (by decide) p qr bp cp",
             "      (OMA.CofactorEulerPair245212.checked bounded11 ap aa) hit",
             "  · exact atom_sound (s:=101) (p:=11) (by decide) (by decide) rp (by decide) (by decide) (by decide) qr p ap cp",
             "      (OMA.CofactorEulerPair245212.checked bounded101 bp bb) (by simpa only [show (2:ℕ)^9=512 by decide,mul_right_comm 512 (101^b) (11^a)] using hit)",
             "#print axioms exclude", "end OMA.NineFinal245212"]
    nodes["NineFinalBothRows"] = (deps, "\n".join(text) + "\n")
    return nodes


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=Path("/private/tmp"))
    cli.add_argument("--jobs", type=int, default=0)
    cli.add_argument("--cap", type=int, default=3200)
    cli.add_argument("--only", default="")
    args = cli.parse_args()
    if not args.out.is_dir() or args.jobs < 0:
        cli.error("choose an existing output directory and a nonnegative worker count")
    check_nodes(graph(), args.out, args.jobs, args.cap, args.only,
                external={"RankThreePowerCert245212","RankThreeNineTight245212"})
