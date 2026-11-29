"""Independent integer Schur checks from Mane's original backwards recurrence."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import reduce
from math import gcd


def polynomials(k, limit):
    """Yield (t, F_(1-t)) as exponent/coefficient dictionaries in x."""
    terms = [{0: 1}] + [{} for _ in range(k - 1)]
    for t in range(limit + 1):
        if t >= k:
            polynomial = terms[t - k].copy()
            for j in range(1, k):
                for degree, value in terms[t - j].items():
                    target = degree + j
                    polynomial[target] = polynomial.get(target, 0) - value
            terms.append({i: a for i, a in polynomial.items() if a})
        yield t, terms[t]


def inside(coefficients, radius):
    """Strict Schur disk test over the rationals, with exact gcd normalization."""
    a, b = radius.as_integer_ratio()
    degree = len(coefficients) - 1
    row = [v * a**i * b**(degree - i) for i, v in enumerate(coefficients)]
    while len(row) > 1:
        first, last = row[0], row[-1]
        if abs(first) >= abs(last):
            return False
        reduced = [last * v - first * w for v, w in zip(row[1:], row[-2::-1])]
        content = reduce(gcd, reduced)
        row = [v // content for v in reduced]
    return True


def check(k, last_q):
    checked = 0
    for t, polynomial in polynomials(k, k * (last_q + 1) - 1):
        q, r = divmod(t, k)
        strict = q >= (k + r + 1 if r else 3)
        if not strict:
            continue
        assert polynomial, (k, t)
        assert all(i % k == r for i in polynomial), (k, t, "congruence")
        degrees = range(min(polynomial), max(polynomial) + 1, k)
        coefficients = [polynomial.get(i, 0) for i in degrees]
        radius = Fraction(q, r) if r else Fraction(q - 1)
        assert inside(coefficients, radius), (k, 1 - t, radius)
        checked += 1
    return checked


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=10)
    parser.add_argument("--max-q", type=int, default=34)
    args = parser.parse_args()
    if args.max_order < 3 or args.max_q < 3:
        parser.error("choose an order and a quotient of at least 3")
    total = sum(check(k, args.max_q) for k in range(3, args.max_order + 1))
    print(f"{total} polynomials passed exact integer disk tests "
          f"(orders 3..{args.max_order}, quotients through {args.max_q}).")
