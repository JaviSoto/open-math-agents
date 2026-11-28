"""Bundle both (11,101) pole theorems into one original-import Lean source.

Usage: python3 rank_three_nine_pole_source_245212.py RankThreeNinePoleResearch245212.lean
"""
import argparse
from pathlib import Path

from standalone_odd_support_245212 import assemble


def read(module):
    return Path(module + ".lean").read_text()


def excerpt(module, start, end):
    source = read(module)
    return source[source.index(start):source.index(end, source.index(start))]


def bundle():
    bounded = "CofactorEulerDecision245212"
    middle = "RankThreeMiddleBlocks245212"
    split = "RankThreePowerCert245212"
    trimmed = {
        bounded: ("import FormalConjectures.OEIS.«245212»\nnamespace OMA.CofactorEulerPair245212\n"
                  + excerpt(bounded, "def every ", "def movingRow ") + "end OMA.CofactorEulerPair245212\n"),
        middle: ("import " + bounded + "\nnamespace OMA.RankThreeMiddle245212\nopen OMA.CofactorEulerPair245212\n"
                 + excerpt(middle, "theorem joinEvery ", "theorem range_from_every ") + "end OMA.RankThreeMiddle245212\n"),
        split: ("import " + middle + "\nnamespace OMA.RankThreePowerCert245212\nopen OMA.CofactorEulerPair245212 (every)\n"
                "open OMA.RankThreeMiddle245212 (joinEvery)\n" + excerpt(split, "theorem half ", "def h ")
                + "end OMA.RankThreePowerCert245212\n"),
        "HeightLocal245212": read("HeightLocal245212").replace("import PrimePowerDiv245212", "import Abundance245212"),
        "RankThreeNinePoleError245212": read("RankThreeNinePoleError245212").replace("import RankThreePowerPrefix245212\n","")
             .replace(" OMA.OddFaces245212",""),
        "PositiveBilinearGap245212": read("PositiveBilinearGap245212").replace("import Mathlib","import FormalConjectures.OEIS.«245212»"),
        "NinePolePair": "import RankThreeNinePrimeHeight245212\nimport RankThreeNinePoleEscape245212\n",
    }
    return assemble("NinePolePair", "Polynomial prime heights at the dyadic-order-nine (11,101) prefix.", sources=trimmed)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path)
    args=cli.parse_args()
    args.output.write_text(bundle())
