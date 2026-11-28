"""Exact reciprocal-cube interval sums using products and polynomial derivatives.

Run: uv run --no-project --with python-flint==0.9.0 python wolstenholme_interval.py
The default checks the first prime after 10^11; --cross also evaluates an
independent Bernoulli-polynomial identity on a different interval.
"""
from argparse import ArgumentParser
from math import isqrt

from flint import fmpz, fmpz_mod_poly_ctx


def block_polynomial(ctx, lo, hi):
    """Product of X+j, lo <= j < hi, by balanced multiplication."""
    if hi - lo <= 8:
        result = ctx.one()
        for j in range(lo, hi):
            result *= ctx([j, 1])
        return result
    mid = (lo + hi) // 2
    return block_polynomial(ctx, lo, mid) * block_polynomial(ctx, mid, hi)


def inverse_cubes(p, lo, hi):
    """Sum of j^(-3) in F_p over lo < j <= hi, for 0 <= lo <= hi < p."""
    if not 0 <= lo <= hi < p:
        raise ValueError("interval must contain only positive residues below p")
    if hi == lo:
        return 0
    width = isqrt(hi - lo)
    count = (hi - lo) // width
    poly = block_polynomial(fmpz_mod_poly_ctx(p), 1, width + 1)
    starts = [lo + i * width for i in range(count)]
    rows = []
    for order in range(4):
        rows.append(poly.multipoint_evaluate(starts))
        if order != 3:
            poly = poly.derivative()
    total = 0
    for v, d, dd, ddd in zip(*rows, strict=True):
        # Half the second derivative of F'/F, at this block's start.
        v, d, dd, ddd = map(int, (v, d, dd, ddd))
        total += (ddd*v*v - 3*dd*d*v + 2*d**3) * pow(v, -3, p) % p
    total = total * pow(2, -1, p) % p
    return (total + sum(pow(j, -3, p) for j in range(lo + count*width + 1, hi + 1))) % p


def bernoulli(p, cross):
    if p <= 7 or not fmpz(p).is_prime():
        raise ValueError("expected a proven prime greater than 7")
    short = inverse_cubes(p, p // 6, p // 4)
    answer = short * pow(21, -1, p) % p
    if cross:
        half = inverse_cubes(p, 0, p // 2)
        if (half + 2*answer) % p:
            raise ArithmeticError(f"half-interval identity disagrees at {p}: {half}, {answer}")
        print(f"p={p} short={short} half={half} Bmodp={answer}", flush=True)
    else:
        print(f"p={p} short={short} Bmodp={answer}", flush=True)
    return answer


def control():
    for p in (11, 13, 37, 59, 101, 379, 6263, 16_843, 2_124_679):
        expected = sum(pow(j, -3, p) for j in range(p // 6 + 1, p // 4 + 1)) % p
        if expected != inverse_cubes(p, p // 6, p // 4):
            raise ArithmeticError(f"interval disagrees with direct summation at {p}")
        b = bernoulli(p, True)
        if p <= 101:
            from flint import fmpq
            rational = fmpq.bernoulli(p - 3)
            if b != int(rational.p) * pow(int(rational.q), -1, p) % p:
                raise ArithmeticError(f"exact Bernoulli control disagrees at {p}")
        if (p in (16_843, 2_124_679)) != (b == 0):
            raise ArithmeticError(f"known Wolstenholme comparison disagrees at {p}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("primes", nargs="*", type=int, default=[100_000_000_003])
    parser.add_argument("--cross", action="store_true")
    parser.add_argument("--control", action="store_true")
    args = parser.parse_args()
    if args.control:
        control()
    for prime in args.primes:
        bernoulli(prime, args.cross)
