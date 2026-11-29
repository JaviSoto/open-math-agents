"""Exclude all powers of a prime q below a bound in the support {6263,q}.

Usage: python3 power_cofactor_mestrovic.py /tmp/quartic_progression
The previously verified segmented sieve uses GMP. The exact B_6260 numerator
is recomputed unless --numerator points to a cached decimal value; its
SHA-256 is always checked. The default upper bound on q is 2^40.
"""
from argparse import ArgumentParser
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys

from quartic_composite_bound import progression
from quartic_single_cofactor import bernoulli_numerator

M = 163_577_857


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("sieve", type=Path)
    args.add_argument("--last", type=int, default=2**40)
    args.add_argument("--workers", type=int, default=2)
    args.add_argument("--numerator", type=Path)
    ns = args.parse_args()
    if not M <= ns.last <= 2**52:
        args.error("upper bound outside the certified sieve range")
    sys.set_int_max_str_digits(50000)
    num = int(ns.numerator.read_text()) if ns.numerator else bernoulli_numerator(6260)
    if sha256(num.to_bytes((num.bit_length()+7)//8, "big")).hexdigest() != \
            "1ccd42894dd638f18f56f083afeb0984886b2d1b279c9d483f09835920336c40":
        raise ValueError("incorrect Bernoulli numerator")
    classes = sorted({pow(3289,j,6262) for j in range(1,61) if gcd(j,60)==1})
    # An independent exhaustive calculation in the finite unit group. Start
    # with q, then multiply until its orbit closes, checking every exponent.
    directly = []
    for q in range(6262):
        if gcd(q,6262) != 1:
            continue
        r = q
        while r != 1:
            if r == 3289:
                directly.append(q)
                break
            r = r*q % 6262
    if classes != directly or len(classes) != 16:
        raise ValueError("cyclic subgroup classified incorrectly")
    totals = [0,0]
    hits = []
    for r in classes:
        entries, primes, divisors = progression(ns.sieve,M,ns.last,6262,r,num,ns.workers)
        print(f"{r}: {entries} entries, {primes} primes, divisors {divisors}", flush=True)
        totals[0] += entries
        totals[1] += primes
        hits.extend(divisors)
    print(f"q in [{M},{ns.last}]: {totals[0]} progression entries, {totals[1]} primes; divisors {sorted(hits)}")


if __name__ == "__main__":
    main()
