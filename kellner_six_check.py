"""Authenticate the complete HHO index member, then check requested rank minima.

Compile kellner_six_search.cpp first. Example:
python3 kellner_six_check.py twobillion.tar.bz2 /tmp/kellner_six_search 4 5 6
"""
from argparse import ArgumentParser
from gzip import open as gzopen
from hashlib import md5
from pathlib import Path
from subprocess import run
from tempfile import TemporaryFile
from time import monotonic

from missing_squareclasses import BH_MD5,primary

CUTOFF = (4015923067008911116-1)//14902666453


def witness():
    """Verify the exact quotient independently of both published tables."""
    n = 4015923067008911116
    factors = (59,67,353,379,389,587)
    quotient = 120761481491773
    from math import prod
    if n-1 != 3**2*5*739*prod(factors) or prod(factors)!=quotient:
        raise ArithmeticError("witness factorization")
    for p in (*factors,739):
        k = n%(p-1)
        residue = sum(pow(i,k,p*p) for i in range(1,p))%(p*p)
        if residue != (320726 if p==739 else 0):
            raise ArithmeticError((p,k,residue))
    if n%4!=0:
        raise ArithmeticError("regular branches at 3,5")


def independent(path,binary,voronoi):
    """Use the complete BH prefix, then compute each missing residue from scratch."""
    digest = md5(usedforsecurity=False)
    with TemporaryFile() as f,gzopen(path,"rb") as src:
        for line in src:
            digest.update(line)
            items = line.partition(b";")[0].split()
            if int(items[0])>63917460:
                break
            f.write(b" ".join(item.partition(b":")[0] for item in items)+b"\n")
        while chunk:=src.read(4<<20):
            digest.update(chunk)
        if digest.hexdigest()!=BH_MD5:
            raise ValueError("uncompressed BH checksum mismatch")
        f.seek(0)
        result = run([str(binary.resolve())],stdin=f,capture_output=True,text=True)
        if result.returncode:
            raise RuntimeError(f"cofactor check failed ({result.returncode}): {result.stderr}")
    print(result.stdout,end="",flush=True)
    hits = []
    outside = []
    for line in result.stdout.splitlines():
        kind,*fields = line.split()
        if kind=="verified":
            hits.append(int(fields[0]))
        elif kind=="outside":
            q,k,n = map(int,fields)
            value = int(run([str(voronoi.resolve()),str(q),str(k),"4"],capture_output=True,
                            text=True,check=True).stdout)
            print("Bernoulli residue",q,k,value,flush=True)
            outside.append((q,k))
            if not value:
                hits.append(n)
    if hits!=[4015923067008911116] or len(outside)!=8:
        raise ArithmeticError("unexpected independent rank-six result")


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("binary",type=Path)
    parser.add_argument("ranks",nargs="*",type=int)
    parser.add_argument("--bh-with",type=Path,help="independent BH mode: path to prime_bernoulli_voronoi")
    parser.add_argument("--threshold",type=int,default=4)
    args = parser.parse_args()
    witness()
    if args.bh_with:
        independent(args.archive,args.binary,args.bh_with)
        raise SystemExit
    if not args.ranks or any(r not in (4,5,6) for r in args.ranks):
        parser.error("supply ranks between four and six")
    with TemporaryFile() as f:
        writing = True
        for chunk in primary(args.archive):
            if writing:
                f.write(chunk)
                fields = chunk.rsplit(b"\n",2)
                if len(fields)==3 and int(fields[-2].split()[0])>CUTOFF:
                    writing = False
        print("Authenticated HHO source; starting checks",flush=True)
        for rank in args.ranks:
            f.seek(0)
            start = monotonic()
            run([str(args.binary.resolve()),str(rank),str(args.threshold)],stdin=f,check=True)
            print(f"rank {rank} elapsed {monotonic()-start:.2f} seconds",flush=True)
