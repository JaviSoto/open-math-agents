"""Find the first Bernoulli/Bacher quotient with five distinct prime divisors.

Usage: python3 kellner_five_minimum.py To163.gz
"""
from array import array
from bisect import bisect_left
from collections import Counter
from gzip import open as gzopen
from hashlib import md5
from math import isqrt,prod
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryFile

from kellner_four_minimum import BH_HASH, combine, distinct_factors,prime_sieve

BOUND = 835_170_625_766_122
SEED = (59,131,311,557,617)
SMALLEST = (37,59,67,101)


def table(path):
    keys = array("Q")
    small = []
    fourth = isqrt((BOUND-1)//prod(SMALLEST[:3]))
    fifth = (BOUND-1)//prod(SMALLEST)
    digest = md5(usedforsecurity=False)
    last = 0
    with gzopen(path,"rb") as src:
        for line in src:
            digest.update(line)
            fields = line.partition(b";")[0].split()
            p = int(fields[0])
            if p<=last:
                raise ValueError("unexpected duplicate or unordered BH prefix")
            last = p
            if p>fifth:
                break
            for item in fields[1:]:
                k = int(item.partition(b":")[0])
                key = (p<<28)|k
                if keys and key<=keys[-1]:
                    raise ValueError("unordered BH irregular indices")
                keys.append(key)
                if p<=fourth:
                    small.append((p,k))
        while chunk:=src.read(4<<20):
            digest.update(chunk)
    if digest.hexdigest()!=BH_HASH or last<=fifth:
        raise ValueError("incorrect or incomplete BH source")
    if tuple(dict.fromkeys(p for p,_ in small))[:4]!=SMALLEST:
        raise ValueError("incorrect smallest irregular primes")
    return keys,small


def search(keys,small):
    best = BOUND
    witness = None
    counts = Counter()
    trial = prime_sieve(isqrt((BOUND-1)//prod(SMALLEST))+1)
    def visit(start,selected,product,a,m):
        nonlocal best,witness
        need = 5-len(selected)
        if need==1:
            last = selected[-1]
            for d in range(a or m,best,m):
                if d+1>best:
                    break
                if d<=last*product:
                    continue
                counts["factored"]+=1
                for q in distinct_factors(d//product,trial):
                    if q<=last:
                        continue
                    key = (q<<28)|((d+1)%(q-1))
                    i = bisect_left(keys,key)
                    if i<len(keys) and keys[i]==key:
                        best,witness = d+1,selected+(q,)
                        print("upper",best,witness,flush=True)
            return
        for i in range(start,len(small)):
            p,k = small[i]
            if product*p**need>=best:
                break
            if selected and p==selected[-1]:
                continue
            z = combine(a,m,p*(k-1),p*(p-1))
            if z and z[0]<best:
                counts[5-need+1]+=1
                visit(i+1,selected+(p,),product*p,*z)
    visit(0,(),1,0,1)
    if witness is None:
        raise ArithmeticError("even the seed was not recovered")
    return best,witness,counts


def direct(n,primes):
    if len(set(primes))!=5:
        raise ValueError("not five distinct primes")
    for p in primes:
        k = n%(p-1)
        if (n-1)%p or not k or sum(pow(i,k,p*p) for i in range(1,p))%(p*p):
            raise ValueError(f"failed complete power sum: {(p,k)}")


def independent(archive,binary):
    from missing_squareclasses import primary
    cutoff = (BOUND-1)//prod(SMALLEST)
    with TemporaryFile() as f:
        writing = True
        for chunk in primary(archive):
            if writing:
                f.write(chunk)
                fields = chunk.rsplit(b"\n",2)
                if len(fields)==3 and int(fields[-2].split()[0])>cutoff:
                    writing = False
        f.seek(0)
        result = run([str(binary.resolve())],stdin=f,check=True,capture_output=True,text=True)
    print(result.stdout,end="")
    if result.stdout.splitlines()[-1]!="factored 1386459; witnesses 2; minimum 733869514261368":
        raise ArithmeticError("HHO census differs from the specified result")


if __name__=="__main__":
    if len(sys.argv)==4 and sys.argv[1]=="--independent":
        independent(Path(sys.argv[2]),Path(sys.argv[3]))
        sys.exit(0)
    direct(BOUND,SEED)
    minimum,primes,counts = search(*table(Path(sys.argv[1])))
    direct(minimum,primes)
    print("M5",minimum,[(p,minimum%(p-1)) for p in primes],counts)
