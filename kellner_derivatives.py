#!/usr/bin/env python3
"""Reproduce the two bounded checks in kellner-higher-derivatives.md.

Python 3 standard library only. All decisions use integers or exact fractions.
"""

from bisect import bisect_right
from fractions import Fraction
from math import comb, factorial, isqrt, lcm, prod


START = 2_000
END = 4_000_000


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = b"\x00" * ((limit - p * p) // p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def digit_witness(t, p):
    """Use k=3: p must miss each of t,t+1,t+2."""
    r = t % p
    if r == 0 or r >= p - 2:
        return False
    value = t // p
    while value and r < p:
        value, digit = divmod(value, p)
        r += digit
    return r >= p


def small(primes):
    survivors = [1, 2]  # The derivative vanishes in these degrees.
    for t in range(1, START**2):
        # For p > t the digit sum is t < p.
        for p in primes:
            if p > t:
                survivors.append(t + 2)
                break
            if p > 3 and digit_witness(t, p):
                break
        else:
            raise AssertionError("prime sieve does not exceed the small range")
    return survivors


def large_factor_exceptions(primes):
    """For p > sqrt(t) the two-digit test is t//p + t%p >= p."""
    exceptions = []
    for t in range(1, START**2):
        index = bisect_right(primes, isqrt(t))
        while primes[index] <= t:
            p = primes[index]
            if t // p + t % p >= p:
                # For the original 2017 companion inequality (t+1)/P < sqrt(t),
                # a witness slightly farther from the square can be necessary.
                if t > 192 and p * p * t <= (t + 1) ** 2:
                    index += 1
                    continue
                break
            index += 1
        else:
            exceptions.append(t)
    return exceptions


def cover(primes, start=START, end=END, order=3):
    """Cover disjoint contiguous [a,b] using primes in (b+2,a+L].

    Allow up to order primes to divide the consecutive numerator factors.
    """
    a, blocks = start, []
    while a < end:
        chosen = None
        widths = {max(8, a * i // (8 * a.bit_length())) for i in range(2, 15)}
        # Irregular small gaps may require a width not on this grid.
        if a < 4_000:
            widths.update(range(5, a // 3))
        for width in widths:
            last = bisect_right(primes, a + width)
            need = width * width // a + order + 4
            if last < need:
                continue
            b = min(end - 1, primes[last - need] - 3)
            if b >= a and (chosen is None or (b, -width) > chosen):
                chosen = (b, -width)
        assert chosen is not None, (a, "no interval")
        b, neg_width = chosen
        width = -neg_width
        count = bisect_right(primes, a + width) - bisect_right(primes, b + 2)
        assert a <= b and count > width * width // a + order + 3
        blocks.append((a, b, width, count))
        a = b + 1
    return blocks


def bernoulli_numbers(largest):
    b = [Fraction(1)]
    for j in range(1, largest + 1):
        b.append(-sum(comb(j + 1, i) * b[i] for i in range(j)) / (j + 1))
    return b


def coefficients(degrees, order, b):
    """Independent final membership check via actual rational coefficients."""
    integral = []
    for n in degrees:
        if all((factorial(j) // factorial(j-order) * comb(n, j) * b[n-j]).denominator == 1
               for j in range(order, n + 1)):
            integral.append(n)
    return integral


def radical_solutions(third, b, primes):
    solutions = []
    for n in third:
        t = n - 2
        if t <= 0:
            continue
        denominator = lcm(*[(comb(t, j) * b[t - j]).denominator for j in range(1, t+1)])
        radical = prod(p for p in primes[:bisect_right(primes, t+1)] if (t+1) % p == 0)
        if denominator == radical:
            solutions.append(t)
    return solutions


def main():
    primes = primes_through(END + END // 8)
    blocks = cover(primes)
    print(f"{len(blocks)} prime blocks: first={blocks[0]} last={blocks[-1]}", flush=True)
    exceptions = large_factor_exceptions(primes)
    assert exceptions[-1] == 192
    print(f"No prime above sqrt(t) ({len(exceptions)}):", *exceptions)
    third = small(primes)
    b = bernoulli_numbers(max(third))
    assert third == coefficients(third, 3, b)
    second = coefficients(third, 2, b)
    first = coefficients(second, 1, b)
    print("D_t = rad(t+1):", *radical_solutions(third, b, primes))
    print(f"S1 ({len(first)}):", *first)
    print(f"S2 ({len(second)}):", *second)
    print(f"S3 ({len(third)}):", *third)


if __name__ == "__main__":
    main()
