"""Exact finite parts of the dyadic-window proof: python3 check_prime_complete_dyadic.py."""

from math import isqrt, lcm, prod

PRIMES = [n for n in range(2, 500) if all(n % d for d in range(2, isqrt(n)+1))]
ANALYTIC = 8_000_000_000


def complete(value):
    # A prime not dividing value must be found before using the residual test.
    for p in PRIMES:
        if value % p:
            return value == 1
        while value % p == 0:
            value //= p
    raise ValueError("Extend the prime list: no missing prime was found")


def orbit(p):
    residues = [1]
    n = 2 % p
    while n != 1:
        residues.append(n)
        n = 2*n % p
    return residues


def refine(k, i, primes):
    period, allowed = 1, [0]
    for p in primes:
        if p == 2:
            continue
        powers = orbit(p)
        good = {a for a, z in enumerate(powers)
                if any((z-i+j) % p == 0 for j in range(k))}
        new_period = lcm(period, len(powers))
        allowed = [s for r in allowed for s in range(r, new_period, period)
                   if s % len(powers) in good]
        period = new_period
    return period, sorted(allowed)


def verify():
    for k in (3, 4):
        all_hits = set()
        for i in range(k):
            hits = []
            for a in range(100):
                m = 2**a-i
                if m >= 1 and complete(prod(range(m, m+k))):
                    hits.append((a, m))
                    all_hits.add(m)
            bound, rows = refine(k, i, [p for p in PRIMES if p <= 103])
            assert bound > ANALYTIC and not any(100 <= r <= ANALYTIC for r in rows)
            print(f"width={k} position={i} small (exponent,start)={hits}; "
                  f"103-sieve: {len(rows)} rows / {bound}")
            if k == 4:
                period, narrow = refine(k, i, [p for p in PRIMES if p <= 23])
                assert period % 24 == 0
                print(f"  23-sieve projection mod 24: {sorted({r % 24 for r in narrow})}")
        print("all starts:", sorted(all_hits))


if __name__ == "__main__":
    verify()
