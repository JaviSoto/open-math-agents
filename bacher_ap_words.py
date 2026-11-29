"""Check the local heights, finite AP languages and original short examples.

Run with: uv run --with python-flint python bacher_ap_words.py
"""
from math import gcd

from flint import fmpq


def heights(p):
    """Compute the first two digits in Z_p of every nonexceptional branch."""
    nonunits = {}
    for k in range(2, p - 1, 2):
        total = sum(u * pow(u, (k - 1) * p**2, p**3) for u in range(1, p))
        assert total % p == 0
        value = total // p % p**2
        if value % p == 0:
            assert value != 0, (p, k, "square branch needs another digit")
            nonunits[k] = value
        assert (int(fmpq.bernoulli(k).numerator) % p == 0) == (value % p == 0)
    return nonunits


def check_language(modulus, residue):
    # Enumerate the local marker directly for *every* offset and step.
    # Group all offsets for a given step by scanning j once; bit j is its mark.
    observed = set()
    for step in range(modulus):
        words = [0] * modulus
        offset = residue
        for j in range(modulus):
            words[offset] |= 1 << j
            offset = (offset - step) % modulus
        observed.update(words)

    predicted = {0}
    for h in range(1, modulus + 1):
        if modulus % h == 0:
            for c in range(h):
                predicted.add(sum(1 << j for j in range(c, modulus, h)))
    assert observed == predicted
    # At length one below the bound at least one whole-cycle word is lost.
    assert len({word % (1 << (modulus - 1)) for word in observed}) < len(observed)
    return len(observed)


def quotient(j):
    n = 2 * j
    return gcd(n - 1, int((fmpq.bernoulli(n) / n).numerator))


def main():
    assert [heights(p) for p in (3, 7, 29, 37, 59)] == [{}, {}, {}, {32: 851}, {44: 1180}]
    for p, k, marker, period in [(37, 32, 574, 666), (59, 44, 1269, 1711)]:
        assert [j for j in range(period) if
                (2*j - 1) % p == 0 and 2*j % (p - 1) == k] == [marker]
    counts = [check_language(666, 574), check_language(1711, 1269)]
    assert counts == [1483, 1801] and gcd(666, 1711) == 1
    expected = {
        (1, 1): (1, 1, 1),
        (574, 1): (37, 1, 1),
        (573, 1): (1, 37, 1),
        (572, 1): (1, 1, 37),
        (574, 333): (37, 1, 37),
        (574, 666): (37, 37, 37),
    }
    for (start, step), word in expected.items():
        assert tuple(quotient(start + j*step) for j in range(len(word))) == word
    print("Local heights: 37 only at 32 (851 mod 1369); 59 only at 44 (1180 mod 3481).")
    print("Every offset and step checked. Stabilized counts:", *counts, counts[0]*counts[1])
    print("Six length-three binary words checked at original Bernoulli indices.")


if __name__ == "__main__":
    main()
