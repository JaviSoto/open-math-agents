"""Find Kellner's first four-factor index from the Buhler–Harvey irregular pairs."""
import argparse
from array import array
from bisect import bisect_left
from collections import Counter
import gzip
from hashlib import md5
from math import gcd, isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

BH_HASH = "a9b0eb7c97a5e9d2163936ea145d70a6"
INITIAL_N = 5_642_288_296_782
MINIMUM = 2_044_551_197_868
FIRST_THREE = 37 * 59 * 67
SHIFT = 28


def read_table(path):
    """Retain only the initial, strictly ordered part needed by the proof."""
    fourth_limit = (INITIAL_N - 1) // FIRST_THREE
    third_limit = isqrt((INITIAL_N - 1) // (37 * 59))
    keys = array("Q")
    small = []
    digest = md5(usedforsecurity=False)
    with gzip.open(path, "rb") as src:
        for line in src:
            digest.update(line)
            data = line.partition(b";")[0].split()
            p = int(data[0])
            if p > fourth_limit:
                break
            for token in data[1:]:
                k = int(token.partition(b":")[0])
                key = p << SHIFT | k
                if keys and key <= keys[-1]:
                    raise ValueError("unexpected duplicate or unsorted prefix")
                keys.append(key)
                if p <= third_limit:
                    small.append((p, k))
        while chunk := src.read(4 << 20):
            digest.update(chunk)
    if digest.hexdigest() != BH_HASH:
        raise ValueError("Buhler–Harvey source checksum mismatch")
    if sorted({p for p, _ in small})[:3] != [37, 59, 67]:
        raise ValueError("unexpected first three irregular primes")
    return small, keys


def combine(a, m, b, n):
    """Intersect two possibly noncoprime congruences."""
    g = gcd(m, n)
    if (b - a) % g:
        return None
    v = n // g
    t = ((b - a) // g) * pow(m // g, -1, v) % v
    return a + m*t, m*v


def prime_sieve(limit):
    a = bytearray([1]) * (limit+1)
    a[:2] = b"\0\0"
    for i in range(2, isqrt(limit)+1):
        if a[i]:
            a[i*i::i] = bytes((limit-i*i)//i+1)
    return [i for i, flag in enumerate(a) if flag]


def distinct_factors(n, sieve):
    for p in sieve:
        if p*p > n:
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n != 1:
        yield n


def search(small, keys, initial, rank=4):
    """Enumerate the smallest rank−1 selected primes, factor the cofactor."""
    def present(p, k):
        key = p << SHIFT | k
        i = bisect_left(keys, key)
        return i != len(keys) and keys[i] == key

    # Every residual below is at most INITIAL_N/(37*59*67) at rank four.
    # For ranks two and three the controls use their own much smaller initial.
    prod_lower = (1, 37, 37*59, FIRST_THREE)[rank-1]
    sieve = prime_sieve(isqrt(initial // prod_lower)+1)
    best = initial
    witness = None
    counts = Counter()

    def descend(first, primes, product, a, m):
        nonlocal best, witness
        remaining = rank - len(primes)
        if remaining == 1:
            for d in range(a if a else m, best, m):
                if d < product*(primes[-1]+1):
                    continue
                counts["cofactors"] += 1
                for q in distinct_factors(d//product, sieve):
                    if q > primes[-1] and present(q, (d+1) % (q-1)):
                        if d+1 <= best:
                            best, witness = d+1, primes+(q,)
                # range() above retains the earlier bound after a new witness.
                if d+1 >= best:
                    break
            return
        for i in range(first, len(small)):
            p, k = small[i]
            if product*p**remaining >= best:
                break
            if primes and p <= primes[-1]:
                continue
            counts[remaining] += 1
            result = combine(a, m, p*(k-1), p*(p-1))
            if result and result[0] < best:
                descend(i+1, primes+(p,), product*p, *result)

    descend(0, (), 1, 0, 1)
    if witness is None:
        raise ArithmeticError("seed upper bound not attained")
    return best, witness, dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes=parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("search").add_argument("table", type=Path)
    replay=modes.add_parser("independent")
    replay.add_argument("archive", type=Path)
    replay.add_argument("binary", type=Path)
    args = parser.parse_args()
    for n, expected in [(INITIAL_N, (103,401,409,587)),
                        (MINIMUM, (101,353,547,2557))]:
        for p in expected:
            k=n%(p-1)
            if (n-1)%p or not k or sum(pow(a,k,p*p) for a in range(1,p))%(p*p):
                raise ArithmeticError(f"initial or final witness failed at {(n,p,k)}")
    if (MINIMUM-1)!=41*101*353*547*2557:
        raise ArithmeticError("incorrect factorization")
    if args.mode == "independent":
        from missing_squareclasses import primary
        with TemporaryFile() as prefix:
            copying = True
            for chunk in primary(args.archive):
                if copying:
                    prefix.write(chunk)
                    lines=chunk.rsplit(b"\n",2)
                    if len(lines)==3 and int(lines[-2].split()[0]) > MINIMUM // FIRST_THREE:
                        copying=False
            prefix.seek(0)
            subprocess.run([args.binary.resolve()],stdin=prefix,check=True)
        return
    small, keys = read_table(args.table)
    for rank, upper in [(2, 107_430), (3, 3_754_314_782), (4, INITIAL_N)]:
        n, primes, counts = search(small, keys, upper, rank)
        print(f"M{rank}={n}: {[(p,n%(p-1)) for p in primes]}; counts {counts}", flush=True)


if __name__ == "__main__":
    main()
