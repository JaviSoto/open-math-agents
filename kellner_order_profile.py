#!/usr/bin/env python3
"""Exact threshold and prime counts alongside the limiting derivative-order profile."""

from bisect import bisect_left
from math import isqrt, log, sqrt

from kellner_derivatives import primes_through


def digit_gap(t, p):
    """Return the obstructing distance, or 0 for a prime that never obstructs."""
    value, r = divmod(t, p)
    if not r:
        return 0
    digit_sum = r
    while value and digit_sum < p:
        value, digit = divmod(value, p)
        digit_sum += digit
    return p - r if digit_sum >= p else 0


def profile(lam):
    """Integrate the positive part on its constant-floor intervals."""
    total = 0.0
    for a in range(int(1 / lam**2) + 1):
        left = max(lam, 1 / sqrt(a + 1))
        right = min(1 / lam, 2 / (lam + sqrt(lam**2 + 4 * a)))
        if left < right:
            total += 1/left - 1/right - a*(right-left) - lam*log(right/left)
    return total


def main():
    for t in (10**8, 10**10, 10**12):
        m = isqrt(t)
        assert m*m == t
        primes = primes_through(4*m)
        start = bisect_left(primes, m//4)
        gaps = [(p, digit_gap(t, p)) for p in primes[start:]]
        big_gap = max(d for _, d in gaps)
        # At p < m/4, gap < m/4; above 4m any positive gap ≤ t/p < m/4.
        assert big_gap > m//4
        print(f"t={t}: exact K(t)={big_gap+1}, sqrt(t)={m}")
        for k in (m//4, m//2, 3*m//4):
            factors = [p for p, d in gaps if d >= k]
            print(f"  k/sqrt(t)={k/m:g}: factors={len(factors)}, "
                  f"log denominator/sqrt(t)={sum(log(p) for p in factors)/m:.6f}, "
                  f"limiting F={profile(k/m):.6f}")


if __name__ == "__main__":
    main()
