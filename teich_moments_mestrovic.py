"""Check the exceptional HHO rows for both power sums. Build the companion
C++17 program and give its path as the only argument (or add --control).
"""
import argparse
from pathlib import Path
import subprocess

EXCEPTIONAL={(130811,52324),(599479,359568),(2010401,1234960),
             (355011619,280274852),(358350581,232032460)}
ROWS={130811:(52324,88910),599479:(359568,471754),2010401:(1234960,),
      355011619:(280274852,),358350581:(20268884,232032460,238135062)}


def moments(binary,p,k,g=None):
    args=[binary,str(p),str(k)]
    if g is not None:
        args.append(str(g))
    row=tuple(map(int,subprocess.check_output(args,text=True).split()))
    if row[:2]!=(p,k) or len(row)!=6:
        raise ValueError("incorrect primitive-root orbit output")
    return row[2],row[3:]


def residual(p,e,terms):
    c0,c1,d=terms
    return (-e*p*(c0+p*c1)+e*(e-1)//2*p*p*d)%(p**3)


def controls(binary):
    checked=0
    for p in (5,7,17,37,59,67,101,157):
        for k in range(2,p-1,2):
            g,terms=moments(binary,p,k)
            if moments(binary,p,k,pow(g,-1,p))[1]!=terms:
                raise ArithmeticError("generator changed small moments")
            for t in (0,1,2,3,k+3,p+1,p*p+3):
                e=k+(p-1)*t
                direct=sum(pow(x,e,p**3) for x in range(1,p))%p**3
                if direct!=residual(p,e,terms):
                    raise ArithmeticError((p,k,e,direct,terms))
                checked+=1
    print(f"Exact moment formula agrees with {checked} direct complete sums.",flush=True)


def verify_rows(archive):
    from missing_squareclasses import primary
    wanted={str(p).encode() for p in ROWS}
    found={}
    tail=b""
    for chunk in primary(archive):
        lines=(tail+chunk).split(b"\n")
        tail=lines.pop()
        for line in lines:
            first,_,rest=line.partition(b" ")
            if first in wanted:
                p=int(first)
                if p in found:
                    raise ValueError("repeated marked prime")
                found[p]=tuple(map(int,rest.split()))
    if tail.strip() or found!=ROWS:
        raise ValueError(f"incomplete irregular-index records: {found}")
    print("Authenticated all nine indices at the five exceptional primes.",flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    parser.add_argument("--control",action="store_true")
    parser.add_argument("--archive",type=Path,help="authenticate all five prime records against HHO")
    ns=parser.parse_args()
    binary=ns.binary.resolve()
    if ns.control:
        controls(binary);return
    if ns.archive:
        verify_rows(ns.archive)
    for p,k in sorted((p,k) for p,ks in ROWS.items() for k in ks):
        g,terms=moments(binary,p,k)
        reverse=moments(binary,p,k,pow(g,-1,p))[1]
        if reverse!=terms or terms[0]!=0 or (pow(2,k,p)==1)!=((p,k) in EXCEPTIONAL):
            raise ArithmeticError((p,k,"unexpected moments or exceptional-pair list"))
        digits=[]
        for t in (k+3,(2*k+1)*pow(2,-1,p)%p):
            e=k+(p-1)*t
            s=residual(p,e,terms)
            if s%(p*p) or residual(p,e+p*(p-1),terms)!=s:
                raise ArithmeticError("lifting invariance failed")
            digits.append(s//(p*p))
        print(p,k,g,*terms,*digits,flush=True)


if __name__=="__main__":
    main()
