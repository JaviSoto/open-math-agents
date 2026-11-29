"""Find every possible repeated-prime Bacher branch up to a given input.

Requires python-flint and the published A326727 b-file; multiply and certify
the listed factors, then sieve the remaining candidate primes in segments.
"""
import argparse
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import subprocess

from flint import fmpq, fmpz


def table_rows(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != "2e26d72f1cf997532922c891f03966f5549f1b0cfd0b8bd719a28d3cbbb4f5c0":
        raise ValueError("unexpected A326727 factor file")
    rows = []
    for line in raw.splitlines():
        if not line or line.startswith(b"#"):
            continue
        n = int(line.split()[1])
        if n < 0:
            rows.append([])
        rows[-1].append(abs(n))
    for i, row in enumerate(rows):
        assert prod(row) == abs(fmpq.bernoulli(2*i).p)
        assert all(p == 1 or fmpz(p).is_prime() for p in row)
    return rows


def sieve(limit):
    flags = bytearray([1]) * (limit+1)
    flags[:2] = b"\0\0"
    for q in range(2,isqrt(limit)+1):
        if flags[q]:
            flags[q*q::q] = bytes((limit-q*q)//q+1)
    return [q for q,flag in enumerate(flags) if flag]


def prime_count(n):
    """Independent Legendre sieve on the distinct floor quotients of n."""
    if n < 2:
        return 0
    root = isqrt(n)
    values = sorted(set(range(1,root+1)) | {n//i for i in range(1,root+1)},reverse=True)
    counts = {v:v-1 for v in values}
    for q in range(2,root+1):
        previous = counts[q-1]
        if counts[q] == previous:
            continue
        for v in values:
            if v<q*q:
                break
            counts[v] -= counts[v//q]-previous
    return counts[n]


def prime_blocks(lower, upper):
    """Ascending lists of odd primes in (lower, upper]."""
    small = sieve(isqrt(upper))[1:]
    start = (lower+1)|1
    width = 1<<19
    while start <= upper:
        length = min(width,(upper-start)//2+1)
        flags = bytearray([1])*length
        for q in small:
            first = max(q*q,((start+q-1)//q)*q)
            if first%2 == 0:
                first += q
            i = (first-start)//2
            if i<length:
                flags[i::q] = bytes((length-1-i)//q+1)
        indices = []
        i = flags.find(1)
        while i >= 0:
            indices.append(start+2*i)
            i = flags.find(1,i+1)
        if indices:
            yield indices
        start += 2*length


def fast_product(primes):
    # Keep intermediates balanced and use FLINT for the larger products.
    layer = [fmpz(prod(primes[i:i+48])) for i in range(0,len(primes),48)]
    while len(layer)>1:
        layer = [layer[i]*layer[i+1] for i in range(0,len(layer)-1,2)] + (
            [layer[-1]] if len(layer)%2 else [])
    return layer[0]


def scan(limit, low, rows):
    hits = set()
    tested = 0
    first = 2*len(rows)
    for j, row in enumerate(rows):
        for p in row:
            d = (2*j-1)*p*p+1
            if p>low and d<=limit and 2<=2*j<=p-3:
                hits.add((d,2*j,p))
    last = (limit-1)//(low+1)**2 + 1
    if first>last:
        return hits,tested
    # Rows with already tabulated exact factors have been treated above.
    numerators = {k:abs(fmpq.bernoulli(k).p) for k in range(first,last+1,2)}
    upper = isqrt((limit-1)//(first-1))
    active = -1
    for block in prime_blocks(low,upper):
        high = min(last,(limit-1)//block[0]**2+1)
        if high!=active:
            modulus = prod(n for k,n in numerators.items() if k<=high)
            active = high
        shared = fast_product(block).gcd(modulus)
        tested += len(block)
        if shared==1:
            continue
        # shared is a product of distinct *primes from this block*, so
        # dividing them out does not rely on any probable-prime testing.
        for p in block:
            if shared%p:
                continue
            for k,n in numerators.items():
                d = (k-1)*p*p+1
                if d<=limit and k<=p-3 and not n%p:
                    hits.add((d,k,p))
            shared //= p
            if shared==1:
                break
        assert shared==1
    assert tested == prime_count(upper)-prime_count(low)
    return hits,tested


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("factor_table",type=Path)
    parser.add_argument("limit",type=int)
    parser.add_argument("--prime-lower",type=int,default=2**31)
    parser.add_argument("--check",type=Path,
                        help="compare the entire result to an expected k, p, second-digit table")
    parser.add_argument("--digits",type=Path,action="append",default=[],
                        help="also verify every recorded digit with this compiled program")
    args = parser.parse_args()
    if args.prime_lower < 3 or args.limit<2:
        parser.error("require prime lower bound >=3 and limit >=2")
    results, checked = scan(args.limit,args.prime_lower,table_rows(args.factor_table))
    for d,k,p in sorted(results):
        print(f"{d} k={k} p={p}")
    print(f"{len(results)} pairs up to {args.limit}; {checked} primes in extra sieve")
    if args.digits and args.check is None:
        parser.error("--digits requires --check")
    if args.check:
        expected = [tuple(map(int,line.split())) for line in args.check.read_text().splitlines()
                    if line and not line.startswith("#")]
        assert [(k,p) for _,k,p in sorted(results)] == [(k,p) for k,p,_ in expected]
        for exe in args.digits:
            for k,p,digit in expected:
                assert 0 < digit < p
                actual = subprocess.check_output([exe.resolve(),str(p),str(k),"4"],text=True)
                assert list(map(int,actual.split())) == [0,digit], (exe,k,p,actual,digit)
            print(f"{exe}: {len(expected)} second digits verified")
