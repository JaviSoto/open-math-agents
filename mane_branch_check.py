"""Count exterior roots at the sharper branch radius via exact Schur reductions."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import reduce
from math import gcd

from mane_negative_root_check import polynomials


def outside(coefficients, radius):
    """Schur recursion, with a reciprocal switch for a dominant constant term."""
    a, b = radius.as_integer_ratio()
    d = len(coefficients) - 1
    row = [v * a**i * b**(d - i) for i, v in enumerate(coefficients)]
    direction, count = 1, 0
    while len(row) > 1:
        if abs(row[-1]) == abs(row[0]):
            raise ArithmeticError("singular Schur row at the requested radius")
        if abs(row[-1]) < abs(row[0]):
            count += direction * (len(row) - 1)
            direction = -direction
            row.reverse()
        first, last = row[0], row[-1]
        reduced = [last * v - first * w for v, w in zip(row[1:], row[-2::-1])]
        content = reduce(gcd, reduced)
        row = [v // content for v in reduced]
    return count


def check(k, last_q):
    checked = 0
    for t, f in polynomials(k, k * (last_q + 1) - 1):
        q, r = divmod(t, k)
        if not r or q < k + r + 1 or (k, r) == (3, 2):
            continue
        degrees = range(min(f), max(f) + 1, k)
        row = [f.get(i, 0) for i in degrees]
        assert outside(row, Fraction(q, r + 1)) == 1, (k, q, r)
        checked += 1
    return checked


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=10)
    parser.add_argument("--max-q", type=int, default=34)
    args = parser.parse_args()
    if args.max_order < 3 or args.max_q < 3:
        parser.error("choose an order and a quotient of at least 3")
    count = sum(check(k, args.max_q) for k in range(3, args.max_order + 1))
    print(f"Exactly one exterior root in each of {count} branch tests.")
