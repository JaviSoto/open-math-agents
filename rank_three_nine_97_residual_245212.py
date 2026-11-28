"""Extract the unconditional (11,97) restriction before the 16 longer rows.

The 506 ordinary exponent lines are used directly. The other 16 lines
become explicit alternatives, never assumed true or false.
"""
import argparse
from pathlib import Path
import re

from rank_three_order_nine_eleven_245212 import graph


def source():
    checked = {11:{},97:{}}
    dependencies = set()
    for name,(deps,txt) in graph(True).items():
        if not name.startswith("NineElevenFiveTwelveMoving11P97At") or any("NineFlex" in d for d in deps):
            continue
        for s,e,p in re.findall(r"^theorem e(\d+)_(\d+)_(\d+)",txt,re.M):
            checked[int(s)][int(e)]=f"e{s}_{e}_{p}"
            dependencies.add(name)
    assert set(range(1,262))-set(checked[11])==set(range(237,244))
    assert set(range(1,262))-set(checked[97])==set(range(24,33))
    out=[*("import "+n for n in sorted(dependencies)),
         "\n/-! Sixteen remaining initial-exponent rows of the (11,97) support. -/",
         "namespace OMA.RankThreeNine97Residual245212",
         "open OMA.NineNative245212.FiveTwelveMoving11P97",
         "open OMA.NineNative245212.Smooth245212 OMA.NineNative245212.RankThreePowerPrefix245212",
         "open scoped ArithmeticFunction.sigma","set_option maxRecDepth 65536",
         "set_option maxHeartbeats 4000000","set_option exponentiation.threshold 1024",
         "theorem original {r a b c : ℕ} (rp : r.Prime) (qr : 97<r) (ap : 0<a) (bp : 0<b) (cp : 0<c)",
         "    (hit : OeisA245212.a (512*11^a*97^b*r^c)=(σ 1 (512*11^a*97^b*r^c):ℤ)) :",
         "    (237≤a ∧ a≤243) ∨ (24≤b ∧ b≤32) := by",
         "  have pr : 11<r:=by omega",
         "  have swap : OeisA245212.a (512*97^b*11^a*r^c)=(σ 1 (512*97^b*11^a*r^c):ℤ) := by",
         "    simpa only [mul_right_comm 512 (97^b) (11^a)] using hit"]
    for s,var,args,side in [(11,"a","rp pr qr bp cp hit","left"),(97,"b","rp qr pr ap cp swap","right")]:
        out.extend([f"  by_cases cut{var} : {var}<262",f"  · interval_cases {var}"])
        for e in range(1,262):
            out.append("    · "+(f"exact ({checked[s][e]} {args}).elim" if e in checked[s] else side+"; decide"))
    out.extend(["  have above : 2*(T2 9:ℚ)≤(W2 9:ℚ)*(X 11 (some 262)*X 97 (some 262)) := by decide +kernel",
                "  have rise {z i j : ℕ} (zp : Nat.Prime z) (le : i≤j) : X z (some i)≤X z (some j) :=",
                "    add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_left (y_anti zp.one_lt le) 1)",
                "      (sub_nonneg.mpr (by exact_mod_cast zp.one_le))) 1",
                "  have strict:=(necessary (k:=9) (by decide : Nat.Prime 11) (by decide : Nat.Prime 97) rp (by decide) (by decide) qr ap hit).2",
                "  have cmp:=mul_le_mul (rise (by decide : Nat.Prime 11) (Nat.le_of_not_gt cuta))",
                "    (rise (by decide : Nat.Prime 97) (Nat.le_of_not_gt cutb)) (x_nonneg (by decide) _) (x_nonneg (by decide) _)",
                "  have mulinc:=mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (W2 9) : (0:ℚ)≤W2 9)",
                "  exfalso;linarith only [strict,mulinc,above]",
                "#print axioms original","end OMA.RankThreeNine97Residual245212",""])
    return "\n".join(out)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path)
    args=cli.parse_args()
    args.output.write_text(source())
