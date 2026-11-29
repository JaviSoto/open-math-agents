"""Check all coprime parameters in A261878(ii) through a specified endpoint.

Run: python3 positive_progression_finite_261878.py 64 --workers 4
The proved parameter bounds are in PositiveHarmonic261878.lean. Power one
uses exact fractional numerators; higher powers use rational reductions
modulo a prime, then exact fractions for any matching residues.

--length-prune uses the Lean-checked length difference. --power-caps
also uses PositiveExponentCap261878, with the published prime-factor
theorem of Shorey and Tijdeman for step greater than one.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import accumulate
from math import gcd, lcm


PRIME = 2**61 - 1


def rows(n, all_exact=False, length_prune=False, power_caps=False):
    for u in range(2, n):
        yield n, u, 1, all_exact, length_prune
    for m in range(2, n):
        # For m≥2, a collision would have m≤j<s≤n-u.
        for u in range(1, n - m):
            if power_caps and m*m >= 4*u*n:
                continue
            if power_caps and m % 2 == 0 and (u*u >= 2*n or m*m >= 18*n or m**3 >= 54*u*n):
                continue
            yield n, u, m, all_exact, length_prune


def direct(u, v, m, interval):
    j, k = interval
    return sum((Fraction(1, (u*i-v)**m) for i in range(j, k+1)), Fraction()) % 1


def interval_ranges(n, u, v, m, length_prune):
    first, last_start = (1, n) if m == 1 else (m, n-u)
    for j in range(first, last_start+1):
        if not length_prune or m == 1:
            end = j if j == 1 and u-v == 1 else n
            yield j, j, end
            continue
        # If this is the earlier block, the later one needs at least u
        # more terms. If it is later, it already needs at least u+1 terms.
        earlier_end = n-u-1
        if j <= earlier_end:
            yield j, j, earlier_end
        if j > first:
            yield j, max(j+u, earlier_end+1), n


def check(n, u, v, m, all_exact=False, length_prune=False):
    if m == 1 or all_exact:
        denominators = [u*i-v for i in range(1, n+1)]
        common = lcm(*denominators)
        modulus = common**m
        prefix = list(accumulate(((common//a)**m for a in denominators), initial=0))
    else:
        modulus = PRIME
        prefix = list(accumulate((pow(u*i-v, -m, modulus) for i in range(1, n+1)), initial=0))
    seen = {}
    hits = []
    checks = 0
    count = 0
    for j, start_end, end in interval_ranges(n, u, v, m, length_prune):
        start = prefix[j-1]
        for k in range(start_end, end+1):
            count += 1
            key = (prefix[k]-start) % modulus
            prior = seen.get(key)
            if prior is None:
                seen[key] = (j, k)
                continue
            interval = (j, k)
            previous = prior if isinstance(prior, list) else [prior]
            for old in previous:
                checks += 1
                if m == 1 or all_exact or direct(u, v, m, old) == direct(u, v, m, interval):
                    hits.append((old, interval))
            seen[key] = [*previous, interval]
    return count, checks, hits


def row(args):
    n, u, m, all_exact, length_prune = args
    parameters = blocks = checks = 0
    hits = []
    for v in range(u):
        if gcd(u, v) != 1:
            continue
        parameters += 1
        count, tests, pairs = check(n, u, v, m, all_exact, length_prune)
        blocks += count
        checks += tests
        hits.extend((u, v, m, *pair) for pair in pairs)
    return parameters, blocks, checks, hits


def test():
    # The ordinary case excluded from (ii) has exactly the four predicted
    # nontrivial collisions through 20 when admissibility is imposed.
    _, _, baseline = check(20, 1, 0, 1)
    assert set(baseline) == {((2, 6), (4, 5)), ((2, 4), (12, 12)),
                             ((2, 11), (5, 12)), ((3, 20), (7, 19))}
    for u, v, m in [(2, 1, 1), (3, 0, 1), (1, 0, 2), (3, 1, 3), (4, 3, 2)]:
        n = 8
        intervals = [(j, k) for j in range(1, n+1) for k in range(j, n+1)
                     if not (j == 1 and k > 1 and u-v == 1)]
        actual = {}
        matches = set()
        for interval in intervals:
            value = direct(u, v, m, interval)
            matches.update((old, interval) for old in actual.get(value, []))
            actual.setdefault(value, []).append(interval)
        assert matches == set(check(n, u, v, m)[2])
        assert matches == set(check(n, u, v, m, length_prune=True)[2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('height', type=int)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--all-exact', action='store_true', help='use integer common denominators at every power; slower, useful for cross-checks')
    parser.add_argument('--length-prune', action='store_true', help='drop lengths that cannot have a partner on either side')
    parser.add_argument('--power-caps', action='store_true', help='also use the published prime-factor theorem for the sharp exponent and step bounds')
    args = parser.parse_args()
    if args.height < 2 or args.height**2 >= PRIME or args.workers < 1:
        parser.error('use N≥2, N² below the prime modulus, and at least one worker')
    test()
    params = blocks = checks = 0
    hits = []
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for p, b, c, hs in pool.map(row, rows(args.height, args.all_exact,
                                             args.length_prune, args.power_caps), chunksize=4):
            params += p
            blocks += b
            checks += c
            hits.extend(hs)
    print(f'N={args.height} parameter triples={params:,}; blocks={blocks:,}; '
          f'matching keys={checks:,}; fractional collisions={len(hits):,}')
    for hit in hits:
        print(hit)
    return bool(hits)


if __name__ == '__main__':
    raise SystemExit(main())
