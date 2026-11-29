"""Find and verify two-prime Bernoulli seeds with prescribed power exponents.

The search accepts a sorted HHO irregular-index prefix on stdin; the selected
seeds can be verified separately without a table by ordinary modular sums.
"""
from argparse import ArgumentParser
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys


def factors(n):
    p = 2
    while p*p <= n:
        if n%p == 0:
            yield p
            while n%p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        yield n


def order(x, m):
    if gcd(x,m) != 1:
        return None
    phi = m
    for p in factors(m):
        phi = phi//p*(p-1)
    result = phi
    for p in factors(phi):
        while result%p == 0 and pow(x,result//p,m) == 1:
            result //= p
    return result


def logs(base, m, targets):
    """Discrete logs of the targets to base squared, without assuming a cyclic unit group."""
    if gcd(base,m) != 1:
        return
    b = pow(base,2,m)
    step = isqrt(m)+1
    baby = {}
    value = 1
    for i in range(step):
        baby.setdefault(value,i)
        value = value*b%m
    inverse = pow(value,-1,m)
    for target in targets:
        value = target
        for j in range(step):
            if value in baby:
                exponent = 2*(j*step+baby[value])
                if exponent == 0:
                    raise ValueError("an irregular index produced the identity")
                yield target,exponent
                break
            value = value*inverse%m


def prime_periods(rows,limit):
    groups = {}
    for line in rows:
        p,*irregular = map(int,line.split())
        if p>limit:
            break
        for k in irregular:
            target = 2*k+1
            o = order(target,2*(p-1))
            if not o or o%2 == 0:
                continue
            primes = list(factors(o))
            if len(primes)==1:
                groups.setdefault(primes[0],[]).append((p,target,o))
    best = {}
    for z,group in groups.items():
        for i,(p,u,first) in enumerate(group):
            for q,v,second in group[i+1:]:
                if p==q:
                    continue
                for _,b in logs(q,2*(p-1),[u]):
                    for _,a in logs(p,2*(q-1),[v]):
                        candidate = (lcm(first,second),p,q,a,b,(u-1)//2,(v-1)//2)
                        previous = best.get(z)
                        if previous is None or (p*q,a+b) < (previous[1]*previous[2],previous[3]+previous[4]):
                            best[z] = candidate
    return best


def verify(seed):
    period,p,q,a,b,k,j = seed
    if list(factors(p)) != [p] or list(factors(q)) != [q] or not (p<q and a%2==b%2==0):
        raise ValueError(f"invalid prime/exponent input: {seed}")
    for prime,idx in ((p,k),(q,j)):
        if not (2<=idx<prime-1 and idx%2==0):
            raise ValueError(f"invalid index: {idx}")
        if sum(pow(i,idx,prime**2) for i in range(1,prime))%prime**2:
            raise ValueError(f"Bernoulli row did not vanish: {(prime,idx)}")
        divisors = tuple(factors(prime-1))
        g = next(g for g in range(2,prime)
                 if all(pow(g,(prime-1)//ell,prime)!=1 for ell in divisors))
        x,y,cumulative = 1,1,0
        ratio = pow(g,idx-1,prime)
        for _ in range(prime-1):
            carry,x = divmod(g*x,prime)
            y = y*ratio%prime
            cumulative += carry*y
        if (x,y)!=(1,1) or cumulative%prime:
            raise ValueError(f"independent Voronoi carry sum failed: {(prime,idx)}")
        mod = 2*(prime-1)
        if pow(p,a,mod)*pow(q,b,mod)%mod != 2*idx+1:
            raise ValueError(f"input misses index: {seed}")
    if period != lcm(order(2*k+1,2*(p-1)),order(2*j+1,2*(q-1))):
        raise ValueError(f"incorrect period: {seed}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit",type=int,default=15000)
    parser.add_argument("--verify",nargs=7,type=int,
                        metavar=("ORDER","P","Q","A","B","K","J"))
    parser.add_argument("--certificates",type=Path,help="verify every seed in the supplied TSV")
    args = parser.parse_args()
    if args.verify:
        verify(args.verify)
        print("Verified by elementary modular powers:",*args.verify)
    elif args.certificates:
        primes = {2}
        with args.certificates.open() as f:
            next(f)
            for row in f:
                seed = list(map(int,row.split()))
                verify(seed)
                z, = factors(seed[0])
                if z in primes:
                    raise ValueError(f"duplicated period prime: {z}")
                primes.add(z)
        print("Verified",len(primes)-1,"two-prime seeds, exceptional divisor",prod(primes))
    else:
        best = prime_periods(sys.stdin,args.limit)
        for z,seed in sorted(best.items()):
            print(z,*seed)
