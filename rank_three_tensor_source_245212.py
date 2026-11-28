"""Construct the direct one-import Lean proof for dyadic order seven.

The ordinary branch covers all but two anchored exponents. A compact
certificate covers those two using tensor windows and modular powers.
The full theorem mentions only the original OEIS equality.
"""
import argparse
from pathlib import Path
import re
from rank_three_middle_blocks_245212 import joins
from rank_three_power_source_245212 import moving,split_decide
from rank_three_tensor_hard_245212 import blocks


def short_tables(mirror=False, *, k=7):
    ns="TensorMirror7" if mirror else "TensorHard7"
    top=5752 if mirror else 41952
    index="7 13 73 19" if mirror else "7 19 48 13"
    if k==8:
        ns="TensorMirror8" if mirror else "TensorHard8"
        top=2089 if mirror else 10786
        index="8 43 18 11" if mirror else "8 11 76 43"
    out=["import RankThreeTensorJoin245212",f"namespace OMA.{ns}",
         "open OMA.RankThreeTensorDigit245212 (verify)","open OMA.CofactorEulerPair245212 (every)",
         "open OMA.RankThreeMiddle245212 (joinEvery)","set_option maxRecDepth 65536","set_option maxHeartbeats 16000000"]
    names=[]
    for lo,hi,step in (blocks(mirror) if k==7 else oct_blocks(top)):
        s=f"j{lo}"
        out.append(f"private theorem {s} : every {lo} {hi} (verify {index})=true := by")
        out.append(split_decide(hi-lo+1,step))
        names.append(s)
    out.extend([f"theorem table : every 1 {top} (verify {index})=true := {joins(names)}",f"end OMA.{ns}"])
    return "\n".join(out)+"\n"


def oct_blocks(top):
    lo=1
    while lo<=top:
        remaining=top-lo+1
        width,step=(400,12) if remaining>800 else (64,6) if remaining>140 else (15,2)
        hi=min(top,lo+width-1)
        yield lo,hi,step
        lo=hi+1


def special(tag="OneTwentyEight",*,with_tables=True,k=7):
    if k==7:
        p0,q0,end=13,19,122
        cases=[(13,19,73,5752,"TensorMirror7"),(19,13,48,41952,"TensorHard7")]
    elif k==8:
        p0,q0,end=11,43,95
        cases=[(11,43,76,10786,"TensorHard8"),(43,11,18,2089,"TensorMirror8")]
    else:
        raise ValueError("no exceptional pair for this dyadic order")
    original=moving(q0,16,True,k=k,least=p0,end=end,tag=tag)
    begin=original[:original.index(f'private theorem e{p0}_1_{q0}')]
    body=begin.replace("import RankThreePowerCert245212","import RankThreePowerCert245212\nimport RankThreeTensorJoin245212"+
         (f"\nimport TensorMirror{k}Join\nimport TensorHard{k}Join" if with_tables else ""))
    for (s,p,e0,cap,ns) in cases:
        lo=original.index(f"private theorem e{s}_1_{p}")
        hi=original.index(f"private theorem row{s}_{p}",lo)
        data=original[lo:hi]
        # This row is proved by the tensor verifier, so it plays no
        # part in the list of ordinary numerical atoms.
        data=re.sub(rf"^private theorem e{s}_{e0}_{p} .*?(?=^private theorem|\Z)","",data,flags=re.M|re.S)
        body+=data
        atom=f"(fun e=>decide (e={e0}) || atom {k} {s} {p} e)"
        body+=f"private theorem skip{s} {{j : ℕ}} (h : atom {k} {s} {p} j=true) : {atom} j=true := by simp [h]\n"
        pieces=[f"(single (f:={atom}) "+("(by rfl)" if e==e0 else f"(skip{s} e{s}_{e}_{p})")+")" for e in range(1,end)]
        # singleton e0 needs its explicit input index to determine 'rfl'.
        pieces[e0-1]=f"(single (e:={e0}) (f:={atom}) (by rfl))"
        body+=f"private theorem row{s}_{p} : every 1 {end-1} {atom}=true := {joins(pieces)}\n"
    (_,_,e1,B1,ns1),(_,_,e2,B2,ns2)=cases
    body+=f"""theorem exclude {{r a b c : ℕ}} (pr:r.Prime) (large:{q0}<r) (ap:0<a) (bp:0<b) (cp:0<c) :
    OeisA245212.a ({2**k}*{p0}^a*{q0}^b*r^c)≠(σ 1 ({2**k}*{p0}^a*{q0}^b*r^c):ℤ) := by
  apply OMA.RankThreeTensorJoin245212.close_except (k:={k}) (l:={end}) (u:={end}) (except1:={e1}) (except:={e2})
    (by decide) (by decide) pr (by decide) (by decide) large ap bp cp (by decide +kernel) row{p0}_{q0} row{q0}_{p0}
  · exact OMA.RankThreeTensorJoin245212.high (s:={p0}) (p:={q0}) (B:={B1}) (by decide) (by decide) pr
      (by decide) (by decide) (by decide) (by omega) large (by omega) bp cp (by decide +kernel) OMA.{ns1}.table
  · exact OMA.RankThreeTensorJoin245212.high (s:={q0}) (p:={p0}) (B:={B2}) (by decide) (by decide) pr
      (by decide) (by decide) (by decide) large (by omega) (by omega) ap cp (by decide +kernel) OMA.{ns2}.table
end OMA.{tag}Moving{p0}P{q0}
"""
    return body


def add(sources, *, k=7):
    far=Path("RankThreeFourSmallFar245212.lean").read_text().split("def little ")[0]
    sources["RankThreeFourSmallFar245212"]=far+"\nend OMA.RankThreeFourSmallFar245212\n"
    affine=Path("AffinePrimePair245212.lean").read_text().split("private theorem round")[0]
    sources["AffinePrimePair245212"]=affine.replace("import FixedLeastPoleWindows245212","import RankThreeFourSmallFar245212\nimport ComplementaryLocal245212")+"\nend OMA.AffinePrimePair245212\n"
    sources[f"TensorMirror{k}Join"]=short_tables(True,k=k)
    sources[f"TensorHard{k}Join"]=short_tables(False,k=k)
    if k==7:
        sources["OneTwentyEightPair13To19"]=special()
    else:
        sources["TwoFiftySixPair11To43"]=special("TwoFiftySix",k=k)
        from rank_three_shifted_families_245212 import add_families
        add_families(sources,k)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path)
    args=cli.parse_args()
    from rank_three_power_source_245212 import build
    args.output.write_text(build(fast=True,k=7,tensor=True))
