"""Verify the 28 exceptional class numbers directly, by exact character norms.

Usage: python cyclotomic_class_census.py cyclotomic-small-orders.txt /tmp/cyclotomic_cosets
Requires python-flint; the native helper only adds ordinary integer residues.
"""
import argparse
from math import lcm
from pathlib import Path
from subprocess import check_output
from flint import fmpz, fmpz_poly


def class_number(p,d,sums):
    # Sums from a common refinement of the degree-d residue classes.
    grouped=[sum(sums[j::d]) for j in range(d)]
    numerator=(-1)**(d//2)*2*(p if d==p-1 else 1)  # one minus sign per odd character
    denominator=2**(d//2)
    for b in range(2,d+1,2):
        if d%b or (d//b)%2==0: continue
        poly=fmpz_poly([sum(grouped[j::b]) for j in range(b)])
        phi=fmpz_poly.cyclotomic(b)
        numerator*=int(phi.resultant(poly))
        denominator*=p**phi.degree()
    h,remainder=divmod(numerator,denominator)
    if remainder or h<=0: raise ArithmeticError(f"nonintegral class number at {(p,d)}")
    return h


def verify(table,helper):
    rows=[tuple(map(int,line.split())) for line in table.read_text().splitlines()
          if line and line[0].isdigit()]
    if len(rows)!=23 or len({p for p,_,_ in rows})!=23:
        raise ValueError("unexpected number of exceptional conductor rows")
    count=0
    for p,k,b in rows:
        if not fmpz(p).is_prime():raise ValueError("invalid prime")
        degrees=[d for d in range(b,65,b) if (p-1)%d==0]
        joint=lcm(*degrees)
        primes=[int(q) for q,_ in fmpz(p-1).factor()]
        g=next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in primes))
        sums=list(map(int,check_output([str(helper.resolve()),str(p),str(joint),str(g)]).split()))
        if len(sums)!=joint or sum(sums)!=p*(p-1)//2:raise ArithmeticError("bad cosets")
        # Match the one p-adic embedding directly. The full-order case has
        # its one exceptional nonintegral Bernoulli character, so work in p^2.
        modulus=p*p
        root=pow(g,p*(p-1)//joint,modulus)
        zeros=[]
        for j in range(1,joint,2):
            if (j*(p-1)//joint+1)==p-1: continue
            z=pow(root,j,modulus)
            if sum(v*pow(z,i,modulus) for i,v in enumerate(sums))%modulus==0:
                zeros.append(j*(p-1)//joint+1)
        if zeros!=[k]:raise ArithmeticError(("unexpected character zero",p,zeros,k))
        for d in degrees:
            h=class_number(p,d,sums)
            if h%p or (h//p)%p==0:raise ArithmeticError(("incorrect p-part",p,d,h))
            if d==8 and h!=217718682833:raise ArithmeticError("octic norm mismatch")
            count+=1
            print(p,d,h,flush=True)
    if count!=28:raise ArithmeticError("unexpected field count")
    print("verified all 28 relative class numbers and the 23 marked embeddings")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table",type=Path)
    parser.add_argument("helper",type=Path)
    args=parser.parse_args()
    verify(args.table,args.helper)
