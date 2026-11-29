"""Check n=m*p*q with marked small primes, via HHO's original index census.

Build marked_semiprimes_mestrovic.cpp (C++17). Run this driver with --control,
then --archive twobillion.tar.bz2. No decompressed copy is required.
"""
import argparse
from contextlib import closing
from math import gcd, isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from missing_squareclasses import primary

MARKS = {6263:(6262,3289),59:(116,31),379:(756,727),22361:(21924,17285)}


def exponent(m,p,q):
    n=m*p*q
    return n-3 if m==6263 else (n-1)//2


def run(binary,first,chunks,full):
    with TemporaryFile() as out, TemporaryFile() as diag:
        with subprocess.Popen([binary,str(first)],stdin=subprocess.PIPE,stdout=out,stderr=diag) as proc:
            with closing(proc.stdin):
                for chunk in chunks:
                    proc.stdin.write(chunk)
            if proc.wait():
                raise RuntimeError("compiled marked-prime search failed")
        out.seek(0);diag.seek(0)
        lines=diag.read().decode().splitlines()
        if full and lines[0]!="input 105097564 primes 52531027 pairs last 2147483647":
            raise ValueError("HHO census was incomplete: "+lines[0])
        print(*lines,sep="\n")
        rows = [tuple(map(int,line.split())) for line in out]
    if len(rows)!=len(set(rows)):
        raise ValueError("duplicate pair")
    for m,p,q,kp,kq in rows:
        mod,res=MARKS[m]
        e=exponent(m,p,q)
        if not first<=p<q or p*q%mod!=res or (e%(p-1),e%(q-1))!=(kp,kq):
            raise ValueError("reported pair does not fit original exponent")
    return set(rows)


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def controls(binary):
    ps={p for p in range(5,500) if prime(p)}
    # Exercise the 32-bit endpoint and its nearly 2^32 half-index modulus.
    ps.add(2**31-1)
    for ell,target in MARKS.values():
        q=2**31-1
        if gcd(q,ell)==1:
            a=target*pow(q,-1,ell)%ell
            ps.add(next(p for p in range(a,q,ell) if p>=5 and prime(p)))
    # Force noninvertible m modulo q-1, at all four m, with a known qualifying p.
    for m,(ell,target) in MARKS.items():
        for j in range(2,2_000,2):
            q=m*j+1
            if not prime(q) or gcd(q,ell)!=1:
                continue
            a=target*pow(q,-1,ell)%ell
            p=next((p for p in range(a,q,ell) if p>=5 and prime(p)),None)
            if p is not None:
                ps.update((p,q))
                break
        else:
            raise ArithmeticError("missing nonunit control")
    rows={p:set() for p in ps}
    correct=set()
    for p in ps:
        for q in ps:
            if p>=q:
                continue
            for m,(ell,t) in MARKS.items():
                e=exponent(m,p,q)
                kp,kq=e%(p-1),e%(q-1)
                rows[p].add(kp);rows[q].add(kq)
                if p*q%ell==t:
                    correct.add((m,p,q,kp,kq))
    source=(" ".join(map(str,(p,*sorted(rows[p]))))+"\n" for p in sorted(rows))
    actual=run(binary,5,(line.encode() for line in source),False)
    if correct!=actual or {m for m,*_ in correct}!=MARKS.keys():
        raise ArithmeticError(f"direct exponent/control mismatch: {correct^actual}")
    print(f"Direct exponents matched all {len(correct)} synthetic records.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--archive",type=Path)
    group.add_argument("--control",action="store_true")
    parser.add_argument("--first",type=int,default=5)
    ns=parser.parse_args(); binary=ns.binary.resolve()
    if ns.control:
        controls(binary)
    else:
        for row in sorted(run(binary,ns.first,primary(ns.archive),True)):
            print(*row)


if __name__=="__main__":
    main()
