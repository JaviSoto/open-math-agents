"""Find missing second-digit rows relevant to a small squarefree part.

Usage: python missing_squareclasses.py To163.gz twobillion.tar.bz2 --rows rows.txt
The optional output lists (p,k,C13,C16), with a 1 where the square congruence
permits that irregular index. Both complete input digests must match.
"""
import argparse
from array import array
import gzip
import hashlib
from heapq import merge
from itertools import groupby
import tarfile
from pathlib import Path

BH_MD5 = "a9b0eb7c97a5e9d2163936ea145d70a6"
HHO_MD5 = "1058f8add5f70c71d578c7cd87e00a7e"
GAPS = [(63_917_459, 64_984_571), (153_567_563, 153_660_863)]


def primary(path):
    digest = hashlib.md5(usedforsecurity=False)
    with tarfile.open(path, mode="r|bz2") as archive:
        for entry in archive:
            if entry.name != "twobillion/indices.txt" or not entry.isfile():
                continue
            with archive.extractfile(entry) as rows:
                while chunk := rows.read(1 << 20):
                    digest.update(chunk)
                    yield chunk
            if digest.hexdigest() != HHO_MD5:
                raise ValueError("Hart-Harvey-Ong checksum mismatch")
            return
    raise ValueError("missing indices.txt")


def prime_powers(n):
    q = 2
    while q*q <= n:
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        if e:
            yield q, e
        q = 3 if q == 2 else q + 2
    if n != 1:
        yield n, 1


def odd_square(a, factors):
    for q, e in factors:
        b = a % (q**e)
        if q == 2:
            if b % (2**min(e, 3)) != 1:
                return False
        elif b:
            v = 0
            while b % q == 0:
                b //= q
                v += 1
            if v % 2 or pow(b, (q-1)//2, q) != 1:
                return False
    return True


def reciprocal_table(gz, archive):
    cap = 39 * 2**22
    seen = bytearray((cap + 1)//2)
    digest = hashlib.md5(usedforsecurity=False)
    runs = [array("Q")]
    hits13, hits16 = set(), set()
    with gzip.open(gz, "rb") as records:
        for row in records:
            digest.update(row)
            fields = row.partition(b";")[0].split()
            p = int(fields[0])
            seen[p//2] = 1
            for field in fields[1:]:
                key, data = field.split(b":")
                k = int(key)
                _, s, t = map(int, data.split(b","))
                code = p<<28 | k
                if runs[-1] and code < runs[-1][-1]:
                    runs.append(array("Q"))
                runs[-1].append(code)
                if not (s+(k+3)*(t-s)) % p:
                    hits13.add((p,k))
                if not (2*s+(2*k+1)*(t-s)) % p:
                    hits16.add((p,k))
    if digest.hexdigest() != BH_MD5:
        raise ValueError("Buhler-Harvey table checksum mismatch")
    degenerate = {(130811,52324), (599479,359568), (2010401,1234960)}
    if hits13 != degenerate | {(6263,3286)} or hits16 != degenerate | {(59,44),(379,174)}:
        raise ValueError(f"unexpected recorded half-sum hits: {hits13}, {hits16}")
    # The published file contains backwards jumps. Merge its increasing runs
    # and remove duplicates, then compare every covered pair with HHO in order.
    covered_pairs = (key for key, _ in groupby(merge(*runs)))

    gap_counts = [0, 0]
    pairs = 0
    irregular = []
    tail = b""
    passed_cap = False
    for chunk in primary(archive):
        if passed_cap:
            continue  # still read the entire later stream for its checksum
        parts = (tail + chunk).split(b"\n")
        tail = parts.pop()
        for row in parts:
            data = row.split()
            p = int(data[0])
            if p > cap:
                passed_cap = True
                break
            gap = next((i for i, (lo,hi) in enumerate(GAPS) if lo<p<hi), None)
            if bool(seen[p//2]) != (gap is None):
                raise ValueError(f"unexpected table coverage at {p}")
            if gap is None:
                for word in data[1:]:
                    if next(covered_pairs, None) != (p<<28 | int(word)):
                        raise ValueError(f"irregular-index tables disagree at {p}")
                continue
            gap_counts[gap] += 1
            if len(data) == 1:
                continue
            factors = list(prime_powers(p-1))
            half = [(q, e + (q == 2)) for q, e in factors]
            for word in data[1:]:
                k = int(word)
                pairs += 1
                quartic = odd_square(k+3, factors)
                sixteen = p%4 == 1 and odd_square(p*(2*k+1), half)
                irregular.append((p, k, int(quartic), int(sixteen)))
    if not passed_cap or next(covered_pairs, None) is not None or gap_counts != [59_200, 5_000]:
        raise ValueError(f"unexpected coverage: {gap_counts} missing primes")
    return sum(gap_counts), pairs, irregular


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bh", type=Path)
    parser.add_argument("hho", type=Path)
    parser.add_argument("--rows", type=Path)
    parser.add_argument("--other-rows", type=Path,
                        help="write the complementary irregular pairs, for a full table repair")
    args = parser.parse_args()
    for mod in range(2, 250, 2):
        factors = list(prime_powers(mod))
        squares = {t*t % mod for t in range(1, mod, 2)}
        if any(odd_square(a, factors) != (a in squares) for a in range(mod)):
            raise ArithmeticError(f"square predicate disagrees at modulus {mod}")
    missing, pairs, irregular = reciprocal_table(args.bh, args.hho)
    selected = [r for r in irregular if r[2] or r[3]]
    print(f"{missing} missing primes; {pairs} irregular pairs", flush=True)
    for j, name in [(2, "C13"), (3, "C16")]:
        hits = [r for r in selected if r[j]]
        print(f"{name}: {len(hits)} rows on {len({r[0] for r in hits})} primes; first {hits[:2]}", flush=True)
    if args.rows:
        args.rows.write_text("".join("%d %d %d %d\n" % r for r in selected))
    if args.other_rows:
        args.other_rows.write_text("".join("%d %d %d %d\n" % r for r in irregular if not (r[2] or r[3])))


if __name__ == "__main__":
    main()
