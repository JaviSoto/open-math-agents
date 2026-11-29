"""Supply the complete irregular rows for the trillion-input Bacher census.

With --controls only, compare the native counting algorithm with directly
factoring small increments; no external file is needed.
"""
import argparse
import hashlib
from collections import Counter, defaultdict
from math import gcd, isqrt
from pathlib import Path
from subprocess import PIPE, Popen, check_output

from flint import fmpq, fmpz

from bacher_square_candidates import table_rows
from missing_squareclasses import primary


def large_rows(X, factors, square):
    """All p>2^31 dividing B_k with 1+p(k-1)<=X<=10^12."""
    if X > 10**12:
        raise ValueError("the imported square-branch range is too short")
    pairs = defaultdict(set)
    cutoff = 2**31
    for j, fs in enumerate(table_rows(factors)):
        k = 2*j
        for p in fs:
            if p > cutoff and 2 <= k < p-1 and 1+p*(k-1) <= X:
                pairs[p].add(k)
    data = square.read_bytes()
    if hashlib.sha256(data).hexdigest() != "d24d2128c5c936fde0696cfb044fa7fe6dccb0e45fe7e27f7ea9b9b8c3023fa6":
        raise ValueError("wrong post-survey irregular-branch table")
    for line in data.decode().splitlines():
        if not line or line.startswith("#"):
            continue
        k, p, _ = map(int, line.split())
        if k>206 and 1+p*(k-1)<=X:
            if fmpq.bernoulli(k).p%p or not fmpz(p).is_prime():
                raise ValueError("invalid late factor")
            pairs[p].add(k)
    return pairs


def run_native(program, X, split, archive, factors, square):
    tail=large_rows(X,factors,square)
    with Popen([str(program.resolve()),str(X),str(split)],stdin=PIPE) as proc:
        for chunk in primary(archive):
            proc.stdin.write(chunk)
        for p, ks in sorted(tail.items()):
            proc.stdin.write((" ".join(map(str,[p,*sorted(ks)]))+"\n").encode())
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("native counting program failed")
    print("post-survey contributing pairs:",sum(map(len,tail.values())))


def controls(program):
    # Recompute the mathematical table exactly in the small range. If p|N-1
    # and k=N%(p-1), k<=sqrt(X)+1, even when p itself is very large.
    X = 2_000_000
    nums={k:int(fmpq.bernoulli(k).p) for k in range(2,isqrt(X)+3,2)}
    rows = defaultdict(list)
    for k,num in nums.items():
        for p in range(k+3,(X-1)//(k-1)+1,2):
            if num%p==0 and fmpz(p).is_prime():
                rows[p].append(k)
    stream="".join(" ".join(map(str,[p,*ks]))+"\n" for p,ks in sorted(rows.items())).encode()
    small=[0]*(X//2)
    for q in range(3,isqrt(X)+1,2):
        if small[q//2]==0:
            for i in range(q*q//2,X//2,q):
                if small[i]==0: small[i]=q
    expected=Counter()
    for n in range(2,X+1,2):
        d=n-1; h=0
        while d>1:
            q=small[d//2] or d
            k=n%(q-1)
            if k and nums[k]%q==0: h+=1
            while d%q==0:d//=q
        expected[h]+=1
        if n<=5000:
            val=gcd(n-1,int((fmpq.bernoulli(n)/n).p))
            if len(fmpz(val).factor())!=h: raise ValueError(f"original quotient at {n}")
    for split in (3, 101, 997):
        lines=check_output([str(program.resolve()),str(X),str(split)],input=stream).decode().splitlines()
        got={int(fs[1]):int(fs[3]) for line in lines if (fs:=line.split())[0]=="omega"}
        if got!=expected:raise ValueError((got,expected))
    print("direct factor counts:",sorted(expected.items()),
          "; 2,500 original Bernoulli quotients and three split choices matched")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("program",type=Path)
    ap.add_argument("--controls",action="store_true")
    ap.add_argument("--archive",type=Path)
    ap.add_argument("--factors",type=Path)
    ap.add_argument("--square-table",type=Path,default=Path("bacher_square_rows.txt"))
    ap.add_argument("--limit",type=int,default=10**12)
    ap.add_argument("--split",type=int,default=25000)
    args=ap.parse_args()
    if bool(args.archive) != bool(args.factors):
        ap.error("--archive and --factors are both needed for the survey")
    if not args.controls and not args.archive:
        ap.error("pass --controls or supply the two survey files")
    if args.controls: controls(args.program)
    if args.archive and args.factors:
        run_native(args.program,args.limit,args.split,args.archive,args.factors,args.square_table)
