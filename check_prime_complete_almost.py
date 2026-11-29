"""Check the full residual range independently of the Lean primorial/gap certificate.

Run: python3 check_prime_complete_almost.py
Only Python's standard library is required.  The 53**3 cutoff is proved in Lean.
"""

from math import isqrt


def factor_rows(limit):
    smallest = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if smallest[p] == p:
            for n in range(p * p, limit + 1, p):
                if smallest[n] == n:
                    smallest[n] = p
    support = [frozenset(), frozenset()]
    omega = [0, 0]
    prime_index = {}
    for n in range(2, limit + 1):
        p = smallest[n]
        if n == p:
            prime_index[p] = len(prime_index) + 1
        support.append(support[n // p] | {p})
        omega.append(omega[n // p] + 1)
    return support, omega, prime_index


def main():
    end = 53**3
    support, omega, prime_index = factor_rows(end + 3)
    predicted = {3: [1, 2, 3, 4, 5, 8, 14, 20, 48, 54, 98, 350, 440],
                 4: [1, 2, 3, 4, 5, 7, 63]}
    for width, expected in predicted.items():
        rows = []
        for start in range(1, end + 1):
            factors = frozenset.union(*support[start:start + width])
            if len(factors) == prime_index[max(factors)]:
                rows.append(start)
        assert rows == expected
        easy = [n for n in rows if min(omega[n:n + width]) <= 3]
        print(f"width {width}, all qualifying starts through {end}: {rows}")
        print(f"with at most three prime factors in at least one entry: {easy}")


if __name__ == "__main__":
    main()
