"""Bundle the general polynomial last-prime bound for A245212.

Usage: python3 last_prime_moment_source_245212.py LastPrimeMomentResearch245212.lean
"""
import argparse
from pathlib import Path

from standalone_odd_support_245212 import assemble


def build():
    pair="CofactorEulerPair245212"
    source=Path(pair+".lean").read_text()
    norm=source[source.index("theorem normalized "):source.index("theorem cap ")]
    sources={
        pair:("import Abundance245212\nnamespace OMA.CofactorEulerPair245212\n"
              "open Nat Finset ArithmeticFunction OMA.Smooth245212\nopen scoped ArithmeticFunction.sigma\n"
              +norm+"end OMA.CofactorEulerPair245212\n"),
        "HeightLocal245212":Path("HeightLocal245212.lean").read_text().replace("import PrimePowerDiv245212",
                                                                                "import Abundance245212"),
        "PositiveBilinearGap245212":Path("PositiveBilinearGap245212.lean").read_text().replace("import Mathlib",
                                                                 "import FormalConjectures.OEIS.«245212»"),
    }
    return assemble("LastPrimeOriginal245212","Polynomial last-prime height with two exact, sufficiently long powers.",sources=sources)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path)
    args=cli.parse_args()
    args.output.write_text(build())
