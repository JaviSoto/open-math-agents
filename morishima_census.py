"""Check Morishima's second-order condition on the complete repaired BH table.

Run: python3 morishima_census.py census To163.gz buhler-harvey-missing-half-sums.tsv.gz /tmp/teich_moments
The three blind rows are handled with independent full-sum moments. Repeated
historical records are checked too and counted once in the coverage digest.
"""
from argparse import ArgumentParser
from array import array
import gzip
from hashlib import md5, sha256
from heapq import merge
from itertools import groupby
from pathlib import Path

from teich_moments_mestrovic import EXCEPTIONAL, moments


M = 163_577_857
BH = "a9b0eb7c97a5e9d2163936ea145d70a6"
SUPPLEMENT = "8e78adb171674294764beeaf3ee679eb1914aca00215454a68de79b990c63443"
UID = "0512f16bb3bfc4ac4b550772a1020de6e050cf3b3333e3fc77f9725f637940ad"


def control(binary):
    """Compare actual divided Bernoulli fractions with both numerical formulas."""
    from flint import fmpq

    count = 0
    for p, k in [(37, 32), (59, 44), (67, 58), (157, 62), (157, 110),
                 (130811, 52324)]:
        _, (c0, c1, d) = moments(binary, p, k)
        if c0:
            raise ArithmeticError(f"nonzero first moment at irregular pair {(p,k)}")
        unit = (pow(2, 1-k, p) - 2) % p
        indices = [0, 1]
        if p < 200:
            indices += [k, k-1, k+p]
            if p == 37:
                indices.append(k*(p+1))  # e = k*p².
        for j in indices:
            e = k + j*(p-1)
            divided = fmpq.bernoulli(e) / e
            a, b = int(divided.p), int(divided.q)
            if a % p or b % p == 0:
                raise ArithmeticError(f"unexpected first-order valuation at {(p,k,j)}")
            observed = a//p * pow(b,-1,p) % p
            expected = (-c1+(e-1)*d*pow(2,-1,p)) % p
            if observed != expected:
                raise ArithmeticError(f"Bernoulli and moments differ at {(p,k,j)}")
            if unit:
                half = sum(pow(x, e-1, p*p) for x in range(1,(p+1)//2)) % (p*p)
                if half != p*(observed*unit % p):
                    raise ArithmeticError(f"Bernoulli and half sum differ at {(p,k,j)}")
            count += 1
    print(f"{count} exact rational Bernoulli calibration checks passed")


def audit(table, supplement, binary):
    blind = set()
    hits = set()
    runs = [array("Q")]
    records = 0

    def record(p,k,s,t):
        nonlocal records
        if not (4<=k<p-1 and k%2==0 and p<M and 0<=s<p and 0<=t<p):
            raise ValueError(f"invalid row {(p,k,s,t)}")
        records += 1
        code=p<<28|k
        if runs[-1] and code<runs[-1][-1]:
            runs.append(array("Q"))
        runs[-1].append(code)
        if s==t==0:
            blind.add((p,k))
        elif not (s+k*(t-s))%p:
            hits.add((p,k))

    digest=md5(usedforsecurity=False)
    with gzip.open(table,"rb") as src:
        for line in src:
            digest.update(line)
            cols=line.partition(b";")[0].split()
            p=int(cols[0])
            for token in cols[1:]:
                k,vals=token.split(b":")
                _,s,t=map(int,vals.split(b","))
                record(p,int(k),s,t)
    if digest.hexdigest()!=BH:
        raise ValueError("published BH checksum mismatch")

    checksum=sha256()
    with gzip.open(supplement,"rb") as src:
        for line in src:
            checksum.update(line)
            record(*map(int,line.split()))
    if checksum.hexdigest()!=SUPPLEMENT:
        raise ValueError("published gap supplement mismatch")

    covered={pair for pair in EXCEPTIONAL if pair[0]<M}
    if blind!=covered:
        raise ArithmeticError(f"unexpected exceptional rows: {blind ^ covered}")
    for p,k in sorted(EXCEPTIONAL):
        _,(c0,c1,d)=moments(binary,p,k)
        if c0 or pow(2,k,p)!=1:
            raise ArithmeticError(f"unexpected Teichmüller row: {p,k}")
        value=(-c1-d*pow(2,-1,p))%p
        one=(-c1)%p
        original=(-c1+(k-1)*d*pow(2,-1,p))%p
        print(f"exceptional {p} {k}: digits at e=0,1,k mod p: {value}, {one}, {original}")
        if not one or not original:
            raise ArithmeticError("exception in the two-billion companion result")
        if p<M and not value:
            hits.add((p,k))
    canonical=sha256();unique=0
    for code,_ in groupby(merge(*runs)):
        canonical.update(code.to_bytes(8,"big"));unique+=1
    print(f"{records} rows including repeats; {unique} distinct irregular pairs below {M}")
    print(f"sorted uid SHA-256: {canonical.hexdigest()}")
    print("Morishima hits:",sorted(hits))
    if unique!=4_578_571 or canonical.hexdigest()!=UID:
        raise ArithmeticError("coverage digest mismatch")


def main():
    cli=ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest="mode",required=True)
    scan=sub.add_parser("census")
    for name in ("table","supplement","binary"):
        scan.add_argument(name,type=Path)
    sub.add_parser("control").add_argument("binary",type=Path)
    args=cli.parse_args()
    if args.mode=="control":
        control(args.binary.resolve())
    else:
        audit(args.table,args.supplement,args.binary.resolve())


if __name__=="__main__":
    main()
