"""Exact local valuation costs for prescribed progression residues.

Run 'python3 bacher_rank_cost.py' for exhaustive small tests and the exact
minimum total ranks over a full period of every nonempty {1,37} profile.
"""
from fractions import Fraction
from math import gcd


def valuation(n, p, cap=None):
    if n == 0 and cap is None:
        raise ValueError("zero needs a valuation cap")
    v = 0
    while (cap is None or v < cap) and n % p == 0:
        n //= p
        v += 1
    return v


def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def residue_count(k, c, period):
    return (k + period - 1 - c % period) // period


def local_cost(p, exponent, a, b, k):
    alpha, beta = valuation(a, p, exponent), valuation(b, p, exponent)
    if alpha < beta or alpha == beta == exponent:
        return alpha * k
    period = p ** (exponent - beta)
    root = (-a // p**beta * pow(b // p**beta, -1, period)) % period
    fixed = sum(residue_count(k, root, p**s) for s in range(1, exponent - beta + 1))
    last = residue_count(k, root, period)
    return beta * k + fixed + factorial_valuation(last, p)


def word_37(e, phase, k):
    if 666 % e or k < 666:
        raise ValueError("the full period must be visible")
    threes = min(local_cost(3, 2, (31-phase*b) % 9, b, k)
                 for b in range(9) if 9 // gcd(b, 9) == gcd(e, 9))
    thirty_sevens = local_cost(37, 1, -phase % 37, 1, k) if e % 37 == 0 else k
    mean = 1 + Fraction(e % 9 == 0, 2) + (Fraction(1, 36) if e % 37 == 0 else 1)
    return k + threes + thirty_sevens, mean


def verify():
    # Direct minimization one prime at a time, independent of the root formula.
    for p, exponent in [(2, 1), (2, 2), (3, 1), (3, 2), (5, 1)]:
        mod = p**exponent
        for k in range(1, 8):
            best = {}
            for x in range(1, mod*(k+2)+1):
                for y in range(1, mod*p+1):
                    key = x % mod, y % mod
                    cost = sum(valuation(x + j*y, p) for j in range(k))
                    best[key] = min(best.get(key, cost), cost)
            assert all(local_cost(p, exponent, a, b, k) == cost
                       for (a, b), cost in best.items())
    full = {}
    for e in range(1, 667):
        if 666 % e:
            continue
        costs = {word_37(e, phase, 666) for phase in range(e)}
        assert len(costs) == 1
        cost, mean = costs.pop()
        full.setdefault((cost, mean), []).append(e)
    for (cost, mean), periods in sorted(full.items()):
        print(f"periods {periods}: rank sum {cost} at length 666; limiting mean {mean}")


if __name__ == "__main__":
    verify()
