"""Certify occurrence at every irregular prime below the first missing prime.

Run with an original To163.gz or twobillion.tar.bz2. Only a short prefix of
either table is retained, but its full published checksum is verified.
"""
import argparse
from gzip import open as gzopen
from hashlib import md5
from pathlib import Path

from missing_squareclasses import BH_MD5,primary,prime_powers

MISSING=2_096_569
LIMIT=10_000_000


def bh_rows(path):
    digest=md5(usedforsecurity=False)
    with gzopen(path,"rb") as data:
        for line in data:
            digest.update(line)
            items=line.partition(b";")[0].split()
            p=int(items[0])
            if p>LIMIT:
                break
            yield p,tuple(int(i.partition(b":")[0]) for i in items[1:])
        while chunk:=data.read(1<<20):
            digest.update(chunk)
    if digest.hexdigest()!=BH_MD5:
        raise ValueError("incorrect uncompressed Buhler–Harvey data")


def hho_rows(path):
    carry=b""
    complete=False
    for chunk in primary(path):
        if complete:
            continue
        *lines,carry=(carry+chunk).split(b"\n")
        for line in lines:
            p,*indices=map(int,line.split())
            if p>LIMIT:
                complete=True
                break
            yield p,tuple(indices)
    if not complete:
        raise ValueError("incomplete Hart–Harvey–Ong data")


def certify(rows):
    previous=0
    irregular={}
    for p,indices in rows:
        if p<=previous:
            raise ValueError("unordered prime row")
        previous=p
        if indices:
            irregular[p]=indices
    if previous!=9999991 or irregular[MISSING]!=(1205276,) or irregular[37]!=(32,):
        raise ValueError("unexpected table controls")
    tested=0
    moved=0
    maximum_j=0
    for p,indices in irregular.items():
        if p>=MISSING:
            break
        for j in range(64):
            for k in indices:
                c=k-1+j*(p-1)
                if c>LIMIT or c%p==0:
                    continue
                n=1+p*c
                if all(n%(q-1) not in irregular.get(q,()) for q,_ in prime_powers(c)):
                    break
            else:
                continue
            break
        else:
            raise ArithmeticError(f"no certified witness at p={p}")
        tested+=1
        moved+=bool(j)
        maximum_j=max(maximum_j,j)
    print(f"all {tested} preceding irregular primes occur; first missing index {tested+1}")
    print(f"{moved} needed a translated class; largest j {maximum_j}")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data",type=Path)
    args=parser.parse_args()
    certify(hho_rows(args.data) if args.data.name.endswith(".tar.bz2") else bh_rows(args.data))
