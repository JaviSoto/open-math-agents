"""Check fixed-smallest-prime Carmichael triples and individual Wolstenholme tests.

uv run --with python-flint cubic_carmichael_search.py 1149937349263 --threads 4
Also enumerates the small-prime triples, checks exact rational controls, and
checks the two known Wolstenholme primes before the large calculation.
"""
import argparse
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from time import monotonic
from flint import ctx, fmpz, fmpz_mod_poly_ctx


def triples(p, limit):
    """Carmichael triples p<q<r for which q exceeds the given bound."""
    candidates = []
    for d in range(1, (p-1)*(2*p-1)//limit+1):
        factors = fmpz(p*p+d).factor()
        for exponents in product(*(range(e+1) for _,e in factors)):
            k = prod(int(t)**a for (t,_),a in zip(factors,exponents))
            if k >= p:
                continue
            shift, rem = divmod((p-1)*(p+k),d)
            q = shift+1
            if rem or q <= max(limit,p):
                continue
            shift, rem = divmod(p*q-1,k)
            r = shift+1
            if rem or r <= q or (q*r-1)%(p-1):
                continue
            if fmpz(q).is_prime() and fmpz(r).is_prime():
                n=p*q*r
                assert all((n-1)%(v-1)==0 for v in (p,q,r))
                candidates.append((p,q,r))
    return sorted(candidates)


def bernoulli_residue(p, block=None, verbose=False, division=2):
    """B_(p-3) modulo p from the third logarithmic derivative on whole blocks."""
    if p < 5 or not fmpz(p).is_prime():
        raise ValueError('an odd prime at least 5 is required')
    if division not in (2,3):
        raise ValueError('use one of the two proven fraction identities')
    end = p//division
    size = block or isqrt(end)
    blocks, tail = divmod(end,size)
    ring = fmpz_mod_poly_ctx(p)
    start = monotonic()
    def factors(lo,hi):
        if hi-lo==1:
            return ring([lo,1])
        mid=(lo+hi)//2
        return factors(lo,mid)*factors(mid,hi)
    f=factors(1,size+1)
    points=list(range(0,size*blocks,size))
    values=[]
    for j in range(4):
        values.append([int(v) for v in f.multipoint_evaluate(points)])
        if verbose:
            print(f'derivative {j}/3 at {blocks:,} blocks in {monotonic()-start:.1f}s',flush=True)
        f=f.derivative()
    # (log F)''' = F'''/F - 3F''F'/F² + 2(F'/F)³
    #            = 2 sum 1/(x+i)^3.
    twice=0
    for v,a,b,c in zip(*values):
        inv=pow(v,-1,p)
        u=a*inv%p
        twice=(twice+c*inv-3*u*(b*inv%p)+2*u**3)%p
    twice=(twice+2*sum(pow(i,-3,p) for i in range(end-tail+1,end+1)))%p
    # Multiplication of even Bernoulli polynomials at 1/2 and 1/3 gives
    # H^(3) = -2 B_(p-3) on the half range and -4 B_(p-3) on the third.
    return -twice*pow(4 if division==2 else 8,-1,p)%p


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('prime',type=int,nargs='?')
    args.add_argument('--threads',type=int,default=4)
    params=args.parse_args()
    ctx.threads=params.threads
    for p,b in ((5,Fraction(1,6)),(7,Fraction(-1,30)),(11,Fraction(-1,30)),(13,Fraction(5,66))):
        assert bernoulli_residue(p)==bernoulli_residue(p,division=3)==b.numerator*pow(b.denominator,-1,p)%p
    for p in (37,97,1009,16843):
        direct=-sum(pow(j,-3,p) for j in range(1,(p+1)//2))*pow(2,-1,p)%p
        assert bernoulli_residue(p)==bernoulli_residue(p,7)==direct
    assert all(bernoulli_residue(p)==0 for p in (16843,2124679))
    assert triples(3,3)==[(3,11,17)]
    for p in (16843,2124679):
        print(p,triples(p,10**11),flush=True)
    if params.prime:
        half=bernoulli_residue(params.prime,verbose=True)
        third=bernoulli_residue(params.prime,verbose=True,division=3)
        assert half==third
        print('prime and B_(p-3) mod p, both ranges:',params.prime,half,flush=True)
