"""Check the order-nine sector with least odd prime 11, apart from q=97,101.

First produce NineSharedCore.olean using the order-nine modular runner.
Use --only Middle11P13 to try one moving-prime case, --jobs 0 to write the
ordinary Lean inputs, or --jobs 4 to replay the graph. Python suggests the
prime and exponent partitions; the pinned kernel proves their coverage.
"""
import argparse
import re
from pathlib import Path

from rank_three_eight_join_245212 import check_nodes, units
from rank_three_flexible_rows_245212 import flexible
from rank_three_power_fixed_245212 import candidates
from rank_three_power_source_245212 import moving
from rank_three_power_support_245212 import cover, support
from rank_three_shifted_families_245212 import prepare


def section(code):
    # The underlying dependency partitioner expects a section around each
    # group of declarations, as in the original-import standalone.
    lines=[line for line in code.splitlines() if not line.startswith("import ")]
    return "\n".join(lines).strip()+"\n\nend\n"


def graph(include97=False):
    cfg=cover(9,11)
    pending={101} if include97 else {97,101}
    choices=sorted(q for p,q in set(cfg.moving)|set(cfg.bounded) if p==11)
    groups=[]
    auxiliary={}
    branches=[]
    for q in choices:
        if q in pending:
            branches.append("  · rfl" if include97 else "  · "+("left" if q==97 else "right")+"; rfl")
        elif (11,q) in cfg.moving:
            text,helpers=flexible(9,11,q,cfg.moving[11,q],cfg.tag)
            auxiliary.update(helpers)
            groups.append(text or moving(q,16,True,k=9,least=11,end=cfg.moving[11,q],tag=cfg.tag))
            branches.append(f"  · exact (OMA.{cfg.tag}Moving11P{q}.exclude rp qr ap bp cp eqn).elim")
        elif candidates(11,q,9):
            groups.append(prepare(11,q,k=9,count=8)[1])
            branches.append(f"  · exact (OMA.{cfg.tag}Family11x{q}.original rp qr ap bp cp eqn).elim")
        else:
            branches.extend([
                f"  · have bound:=integer_cap (by decide : Nat.Prime 11) (by decide : Nat.Prime {q}) rp ec",
                f"    have small : r≤{cfg.bounded[11,q]} := by omega",
                "    interval_cases r <;> norm_num at rp"])
    master="\n".join([
        f"namespace OMA.RankThree{cfg.tag}Large245212",
        f"open OMA.RankThree{cfg.tag}Support245212","open scoped ArithmeticFunction.sigma",
        "set_option maxRecDepth 65536","set_option maxHeartbeats 3200000",
        "theorem middle {q r a b c : ℕ} (qp : q.Prime) (rp : r.Prime) (pq : 11<q) (qr : q<r)",
        "    (ap : 0<a) (bp : 0<b) (cp : 0<c)",
        "    (eqn : OeisA245212.a (512*11^a*q^b*r^c)=(σ 1 (512*11^a*q^b*r^c):ℤ)) :",
        "    q=101 := by" if include97 else "    q=97 ∨ q=101 := by",
        "  have ec:=cap (by decide : Nat.Prime 11) qp rp le_rfl pq qr ap eqn",
        "  have mem:=cover (by decide : Nat.Prime 11) qp rp le_rfl pq qr ec",
        "  let pick (x : ℕ×ℕ) : Option ℕ := if x.1=11 then some x.2 else none",
        "  have val : q∈pairs.filterMap pick:=List.mem_filterMap.mpr ⟨(11,q),mem,by simp [pick]⟩",
        "  rw [show pairs.filterMap pick=["+",".join(map(str,choices))+"] by decide +kernel] at val",
        "  simp only [List.mem_cons,List.not_mem_nil,or_false] at val",
        "  rcases val with "+"|".join("rfl" for _ in choices),*branches,
        "#print axioms middle",f"end OMA.RankThree{cfg.tag}Large245212"])
    data=units("\n\nsection\n\n".join([support(cfg),*[section(s) for s in groups],section(master)]),9)
    def adapt(s):
        return (s.replace("Order9Checked","NineEleven")
                .replace("OMA.","OMA.NineNative245212.")
                .replace("RankThreeFiveTwelveSupport245212","RankThreeNineElevenSupport245212")
                .replace("RankThreeFiveTwelveLarge245212","RankThreeNineEleven245212"))
    result=dict(auxiliary)
    for name,(deps,src) in data.items():
        if not deps:
            src=src.replace("import RankThreeCapArray245212","import NineSharedCore")
            deps=("NineSharedCore",)
        deps=list(map(adapt,deps))
        src=adapt(src)
        extras=sorted(set(re.findall(r"PUBLIC\.(\w+)\.",src)))
        src="".join("import "+d+"\n" for d in extras)+src.replace("PUBLIC.","OMA.")
        deps.extend(extras)
        if name=="Order9CheckedResult" and include97:
            src=src.replace("RankThreeNineEleven245212","RankThreeNineLast101_245212")
            name="NineLast101Result"
        result[adapt(name)]=(tuple(deps),src)
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,default=Path("/private/tmp"))
    ap.add_argument("--jobs",type=int,default=0)
    ap.add_argument("--cap",type=int,default=3500)
    ap.add_argument("--only",default="")
    ap.add_argument("--include97",action="store_true",help="also check the 522 anchored cases of the (11,97) moving pair")
    args=ap.parse_args()
    if args.jobs<0 or not args.out.is_dir():
        ap.error("choose a nonnegative job count and an existing output directory")
    check_nodes(graph(args.include97),args.out,args.jobs,args.cap,args.only,
                external={"NineSharedCore","RankThreeFlexibleRows245212","RankThreePowerCert245212"})
