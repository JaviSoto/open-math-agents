"""Exact counts of open-disk roots of Bernoulli polynomials, using integers."""
from fractions import Fraction
from math import comb, gcd, lcm


def bernoulli_numbers(limit):
    values = [Fraction(1)]
    for n in range(1, limit + 1):
        values.append(-sum(comb(n+1, j) * values[j] for j in range(n)) / (n+1))
    return values


def primitive(coefficients):
    divisor = gcd(*coefficients)
    return [a // divisor for a in coefficients]


def count_disk(coefficients):
    """Integer Schur steps; a strict step also proves absence of unit roots."""
    degree = len(coefficients) - 1
    if not degree:
        assert coefficients[0]
        return 0
    forward = abs(coefficients[-1]) > abs(coefficients[0])
    if not forward:
        coefficients = coefficients[::-1]
    lead, const = coefficients[-1], coefficients[0]
    assert abs(lead) > abs(const), "singular Schur step"
    reduced = [lead*a-const*b for a,b in zip(coefficients, coefficients[::-1])]
    assert reduced[0] == 0 and reduced[-1] != 0
    count = 1 + count_disk(primitive(reduced[1:]))
    return count if forward else degree - count


def bernoulli_count(n, bernoulli):
    coefficients = [comb(n, j) * bernoulli[n-j] for j in range(n+1)]
    denominator = lcm(*(a.denominator for a in coefficients))
    integers = [int(a * denominator) for a in coefficients]
    boundary = 0
    while sum(integers) == 0:
        # Exact division by z-1, with increasing coefficient order.
        quot = [-integers[0]]
        for term in integers[1:-1]:
            quot.append(quot[-1] - term)
        assert quot[-1] == integers[-1]
        integers = quot
        boundary += 1
    return count_disk(integers), boundary


def main():
    # The analytic proof starts at 42; include degrees up through 63 as a cross-check.
    bs = bernoulli_numbers(63)
    results = [bernoulli_count(n, bs) for n in range(64)]
    counts = [inside for inside, _ in results]
    assert [n for n, (_, on) in enumerate(results) if on] == list(range(3, 64, 2))
    assert all(on <= 1 for _, on in results)
    assert counts[:18] == [0,1,2,2,3,3,4,4,5,5,6,6,7,5,6,6,5,5]
    assert all(counts[n] == (3 if n % 4 == 1 else 4) for n in range(18, 64))
    numerator = [counts[n] - (counts[n-4] if n >= 4 else 0) for n in range(64)]
    assert numerator[22:] == [0] * 42
    print("a(0)..a(21):", counts[:22])
    print("coefficients of (1-x^4) times the series:", numerator[:22])
    print("n=18..63: 3 on residue 1 mod 4, 4 otherwise")


if __name__ == "__main__":
    main()
