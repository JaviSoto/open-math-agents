"""Check C13 and C16 on n=(pq)^2 by joining the local first-order conditions.

Build square_root_irregular_join.cpp and run:
  python3 square_root_irregular_scan.py /tmp/square_join --control To163.gz
  python3 square_root_irregular_scan.py /tmp/square_join --archive twobillion.tar.bz2
The full run uses HHO's authenticated indices via missing_squareclasses.py.
"""
from argparse import ArgumentParser
from contextlib import closing
import gzip
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from missing_squareclasses import primary


def run(binary, first, last, chunks):
    with TemporaryFile() as out:
        with subprocess.Popen([binary, str(first), str(last)],
                              stdin=subprocess.PIPE, stdout=out) as proc:
            with closing(proc.stdin):
                for data in chunks:
                    proc.stdin.write(data)
            if proc.wait():
                raise ArithmeticError("compiled search did not conclude")
        out.seek(0)
        actual = [tuple(map(int,line.split())) for line in out]
        if len(set(actual)) != len(actual):
            raise ArithmeticError("duplicate join output")
        for c,p,q,kp,kq in actual:
            e = (p*q)**2-3 if c==13 else ((p*q)**2-1)//2
            if c not in (13,16) or not first<=p<q<=last or (kp,kq)!=(e%(p-1),e%(q-1)):
                raise ArithmeticError("reported pair does not match its original exponent")
        return set(actual)


def truth(rows):
    hits = set()
    for p in rows:
        for q in rows:
            if p >= q:
                continue
            n = (p*q)**2
            for c, e in ((13,n-3), (16,(n-1)//2)):
                kp, kq = e%(p-1), e%(q-1)
                if kp in rows[p] and kq in rows[q]:
                    hits.add((c,p,q,kp,kq))
    return hits


def check(binary, rows):
    data = (" ".join(map(str,(p,*sorted(ks))))+"\n" for p,ks in sorted(rows.items()))
    result = run(binary,min(rows),max(rows),(line.encode() for line in data))
    expected = truth(rows)
    if result != expected:
        raise ArithmeticError(f"quadratic join disagrees with direct pairs: {list(result ^ expected)[:10]}")
    print(f"Direct control agreed on {len(result)} hits for {len(rows)} input rows", flush=True)


def controls(binary, archive):
    subprocess.run([binary, "--root-control"],check=True)
    primes = [p for p in range(5,300) if all(p%d for d in range(2,isqrt(p)+1))]
    check(binary, {p:set(range(0,p-1,2)) for p in primes})
    large = [257, 769, 1153, 12289, 65537, 786433, 998244353, 2013265921, 2147483647]
    generated = {q:{0,2,4} for q in primes[::9]+large}
    for p in generated:
        for q in generated:
            e = (p*q)**2
            generated[q].update(((e-3)%(q-1), ((e-1)//2)%(q-1)))
    check(binary, generated)
    real = {}
    with gzip.open(archive,"rb") as data:
        for line in data:
            cells = line.partition(b";")[0].split()
            q = int(cells[0])
            if q>30_000:
                break
            if q>=5 and len(cells)>1:
                real[q] = {int(w.partition(b":")[0]) for w in cells[1:]}
    check(binary, real)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--control", type=Path)
    group.add_argument("--archive", type=Path)
    parser.add_argument("--first", type=int, default=5)
    parser.add_argument("--last", type=int, default=2**31-1)
    args = parser.parse_args()
    binary = args.binary.resolve()
    if args.control:
        controls(binary,args.control)
    else:
        hits = run(binary,args.first,args.last,primary(args.archive))
        print("Authenticated full HHO digest; hits:", len(hits),flush=True)
        for h in sorted(hits):
            print(*h)


if __name__ == "__main__":
    main()
