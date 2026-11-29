"""Exclude every unknown width-3/4 start with an entry of odd part <= 10^6."""

from math import gcd, isqrt, lcm


def primes(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def filters(period, top):
    """One bit per exponent mod period. The projection is necessary, not sufficient."""
    everything = (1 << period) - 1
    result = []
    for q in primes(top):
        if q < 5:
            continue
        d = gcd(period, q - 1)
        h = (q - 1) // d
        targets = {pow(j % q, h, q) for j in (-3, -2, -1, 1, 2, 3)}
        advance = pow(2, h, q)
        row = [everything]  # q|A, so q divides the entry regardless of its exponent
        for a in range(1, q):
            value = pow(a, h, q)
            mask = 0
            for e in range(d):
                if value in targets:
                    mask |= 1 << e
                value = value * advance % q
            row.append(mask * (everything // ((1 << d) - 1)))
        result.append((q, row))
    return result


def survivors(inputs, tables, period):
    everything = (1 << period) - 1
    for a in inputs:
        mask = everything
        for q, row in tables:
            mask &= row[a % q]
            if not mask:
                break
        if mask:
            yield a


def exact_classes(a, k, i, top):
    """Exact simultaneous exponent classes; ignore primes dividing the entry."""
    period, allowed = 1, [0]
    for q in primes(top):
        if 2 * a % q == 0:
            continue
        orbit = [a % q]
        value = 2 * orbit[0] % q
        while value != orbit[0]:
            orbit.append(value)
            value = 2 * value % q
        good = {e for e, v in enumerate(orbit)
                if any((v - i + j) % q == 0 for j in range(k))}
        new_period = lcm(period, len(orbit))
        allowed = [s for r in allowed for s in range(r, new_period, period)
                   if s % len(orbit) in good]
        period = new_period
        if not allowed:
            break
    return period, allowed


def main():
    maximum = 1_000_000
    period = 120
    small = list(survivors(range(1, maximum + 1, 2), filters(period, 101), period))
    print("After the 101 cutoff (period 120):", small)
    assert small == [1, 3, 9851, 894179]
    for a in small[2:]:
        assert all(not exact_classes(a, k, i, 101)[1]
                   for k in (3, 4) for i in range(k))
    remaining = list(survivors(small, filters(period, 127), period))
    print("After the 127 cutoff (period 120):", remaining)
    assert remaining == [1, 3]
    for k in (3, 4):
        for i in range(k):
            mod, rows = exact_classes(3, k, i, 101)
            if rows:
                assert (k, i) == (4, 3)
                assert min(r for r in rows if r) == 4_284_680_400
                assert mod > 4_284_680_400
                mod, rows = exact_classes(3, k, i, 103)
                assert mod > 8_000_000_000 and all(r == 0 or r > 8_000_000_000 for r in rows)
                # Enough divisibility to remove the 3- and 5-parts of the order.
                assert mod % 225 == 0 and all(r % 225 == 0 for r in rows)
            print(f"A=3 k={k} position={i}: period={mod}, classes={len(rows)}")


if __name__ == "__main__":
    main()
