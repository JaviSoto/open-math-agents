"""Independently verify the missing-prime certificates in the spectrum output.

This reauthenticates the published HHO archive and retains only the named
primes and their blockers. No cofactor search or ray-class code is used.
"""
from argparse import ArgumentParser
from pathlib import Path
from missing_squareclasses import primary


def verify(table,archive):
    rows={}
    needed=set()
    for line in table.read_text().splitlines():
        if line.startswith("last "):
            continue
        kind,i,p,*pairs=line.split()
        p=int(p)
        if kind!="missing" or p in rows or not pairs:
            raise ValueError("invalid or unresolved certificate")
        blockers=dict(tuple(map(int,pair.split(":"))) for pair in pairs)
        if len(blockers)!=len(pairs):
            raise ValueError("duplicate index")
        rows[p]=(int(i),blockers)
        needed.update(blockers.values())
        needed.add(p)
    records={}
    rank=0
    carry=b""
    for chunk in primary(archive):
        *lines,carry=(carry+chunk).split(b"\n")
        for line in lines:
            ps,space,rest=line.partition(b" ")
            if not space:
                continue
            rank+=1
            p=int(ps)
            if p in needed:
                records[p]=(rank,set(map(int,rest.split())))
    if carry:
        raise ValueError("incomplete last line")
    for p,(i,blockers) in rows.items():
        actual,indices=records[p]
        if actual!=i or indices!=blockers.keys():
            raise ValueError(("incomplete candidate row",p))
        for k,q in blockers.items():
            # Both implications hold for EVERY N on p's branch.
            if q==p or (p-1)%(q*(q-1)) or (k-1)%q or k%(q-1) not in records[q][1]:
                raise ArithmeticError((p,k,q))
    print(f"verified {len(rows)} omitted prime values among {rank} irregular primes")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("table",type=Path)
    parser.add_argument("archive",type=Path)
    args=parser.parse_args()
    verify(args.table,args.archive)
