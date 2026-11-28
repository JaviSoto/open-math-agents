"""Write the reproducible least-prime-eleven certificate for dyadic order nine.

The output keeps every ordinary proof from the checked graph. It imports
the canonical tensor arithmetic, the canonical bisection lemma, and the
isolated generic code of the order-nine certificate, with no imports of
numeric certificates or claims about a Python computation.
"""
import argparse
from pathlib import Path
import re
from rank_three_order_nine_eleven_245212 import graph


def bundle(stronger=False, *, row97=False):
    nodes=graph(stronger or row97)
    root=("NineElevenFiveTwelveMoving11P97" if row97 else
          "NineLast101Result" if stronger else "NineElevenResult")
    modules=[]
    seen=set()
    external=set()
    def visit(n):
        if n in seen:
            return
        seen.add(n)
        if n not in nodes or (row97 and n=="NineElevenCore"):
            external.add(n)
            return
        deps,text=nodes[n]
        for dep in deps:
            visit(dep)
        text=re.sub(r"^import [^\n]*\n","",text,flags=re.M)
        text=re.sub(r"^#print axioms [^\n]*\n","",text,flags=re.M)
        modules.append(text.strip())
    visit(root)
    ns=("FiveTwelveMoving11P97.exclude" if row97 else
        "RankThreeNineLast101_245212.middle" if stronger else "RankThreeNineEleven245212.middle")
    return "\n".join("import "+m for m in sorted(external))+(
        "\n\n/-! The possible middle primes of a dyadic-order-nine solution beginning with 11. -/\n\n"
        +"\n\n".join(modules)+"\n\n#print axioms OMA.NineNative245212."+ns+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path)
    cli.add_argument("--include97",action="store_true")
    cli.add_argument("--row97",action="store_true",help="bundle only the (11,97) exclusion")
    args=cli.parse_args()
    args.output.write_text(bundle(args.include97,row97=args.row97))
