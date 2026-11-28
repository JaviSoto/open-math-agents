"""Verify the finite inputs to the composite C13 exclusion through M*2^31.

Usage: python3 quartic_composite_bound.py PATH_TO_PROGRESSION PATH_TO_JOIN --archive twobillion.tar.bz2
The article quartic-composite-hho.md gives build commands and the mathematical reduction.
"""
import argparse
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import subprocess
import sys

from hho_product_join import primary, search
from quartic_single_cofactor import FIRST_GAP, MODULUS, P, RESIDUE, bernoulli_numerator


def progression(binary, first, last, modulus, residue, number, workers):
    output = subprocess.check_output(
        [str(binary.resolve()), *map(str, (first, last, modulus, residue, workers))],
        input=str(number), text=True,
    ).splitlines()
    head = output[0].replace(";", "").split()
    if head[:2] != ["progression", "positions"] or head[3:5] != ["prime", "positions"]:
        raise ValueError("Unrecognized search output")
    divisors = [int(line.removeprefix("divisor ")) for line in output[1:-1]]
    if output[-1] != f"divisors {len(divisors)}":
        raise ValueError("Truncated divisor list")
    return int(head[2]), int(head[5]), divisors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("progression", type=Path)
    parser.add_argument("join", type=Path)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    bound = FIRST_GAP * 2**31
    top = (bound-1)//P
    sys.set_int_max_str_digits(50000)
    for lo, hi, m, r in [(2,99991,2,1), (2,500000,6262,3289), (65399,153345,18,17),
                         (90000,90213,101,97), (top-495158,top,6262,3289)]:
        seq = range(lo+(r-lo)%m, hi+1, m)
        primes = [q for q in seq if all(q%d for d in range(2,isqrt(q)+1))]
        number = prod(primes[:3]+primes[-2:])*23**3
        if progression(args.progression, lo, hi, m, r, number, 2) != (
            len(seq),len(primes),[q for q in primes if number%q==0]
        ):
            raise ValueError("The progression sieve disagreed with trial division")
    numerator = bernoulli_numerator(6260)
    digest = sha256(numerator.to_bytes((numerator.bit_length()+7)//8,"big")).hexdigest()
    if digest != "1ccd42894dd638f18f56f083afeb0984886b2d1b279c9d483f09835920336c40":
        raise ValueError("Unexpected numerator")
    result = progression(args.progression, FIRST_GAP, top, MODULUS, RESIDUE, numerator, args.workers)
    if result != (3499875851,246127936,[]):
        raise ValueError(f"Unexpected cofactor result: {result}")
    print(f"Up to {top:,}: {result[1]:,} primes in the progression, no divisors",flush=True)
    pairs = search(args.join, 1, [12,16], primary(args.archive))
    print("All HHO two-prime candidates:",sorted((c,q,r) for c,_,q,r in pairs),flush=True)
    if any(not (c in (12,16) and small==1 and q<FIRST_GAP) for c,small,q,r in pairs):
        raise ValueError("Unresolved large pair")
    print(f"No composite C13 solution below {bound:,}.")


if __name__ == "__main__":
    main()
