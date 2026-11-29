"""Exact fixed-count diagnostic for A245212 with h=2^k l^a.

Default: reproduce all 32-bit overflow cases at k=l=a=53. The pure
certify_count(order, least, exponent, count) also works for other prefixes.
It reports "proved" only when every ordered factorization is excluded.
See least53-overflow-245212.md for the proof and limitations.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, isqrt


def power_moments(p, e):
    power = p**e
    mass = (e+1)*power
    sigma = (p*power-1)//(p-1)
    return (p*mass-sigma)//(p-1), sigma, mass


def coefficients(order, least, exponent):
    A,S,T = (x*y for x,y in zip(power_moments(2,order),power_moments(least,exponent)))
    return A,S,2*T


@lru_cache(maxsize=32768)
def moments(x, e, modulus):
    """Evaluate W, sigma and divisor mass at a prime residue x (including 1)."""
    if x == 1:
        return ((e+1)*(e+2)//2 % modulus, (e+1) % modulus, (e+1) % modulus)
    den = x-1
    power = pow(x, e, modulus*den*den)
    return ((power*x*((e+1)*den-1)+1)//(den*den) % modulus,
            (power*x-1)//den % modulus, (e+1)*power % modulus)


def witness(coef, b, c, modulus):
    A,S,H = (x % modulus for x in coef)
    right = [(r,*moments(r,c,modulus)) for r in range(1,modulus) if gcd(r,modulus)==1]
    for p in range(1,modulus):
        if gcd(p,modulus)!=1:
            continue
        W,s,T = moments(p,b,modulus)
        a,v,h = A*W % modulus,S*s % modulus,H*T % modulus
        for r,U,z,V in right:
            if (a*U+v*z-h*V) % modulus == 0:
                return p,r
    return None


NATIVE = (2,3,4,5,7,8,9,16,25,27,32,49,64,81)
# Each candidate modulus has its sole prime divisor listed explicitly.
EXTRA = sorted((p**e,p) for p,top in ((2,12),(3,7),(5,5),(7,4),(11,2),(13,2),
               (17,2),(19,2),(23,2),(29,2),(31,2),(37,2),(41,2),(43,2),(47,2),(53,2))
               for e in range(1,top+1))


def exceeds(base, exponent, bound):
    return exponent >= 0 and ((base.bit_length()-1)*exponent >= bound.bit_length()
                              or base**exponent > bound)


def terminal_rejected(A,S,H,p,b,c):
    """Nonprime candidates need not be certified prime: reject only a necessary test."""
    if p.bit_length()*b > 1_000_000:
        return False
    w,s,t = power_moments(p,b)
    weight, sigma, mass = A*w, S*s, H*t
    den = (mass-weight)*(c+1)-sigma
    if den <= 0:
        return True
    q = (weight*c+sigma+den-1)//den
    if q <= p or (weight+sigma)%q:
        return True
    if q.bit_length()*c > 1_000_000:
        return False
    w,s,t = power_moments(q,c)
    return weight*w+sigma*s != mass*t


def exclusion(A,S,H,C,b,c,lo):
    if exceeds(lo,c-1-b,2*(A*(b+1)+S)):
        return 'height contradiction q>p'
    if not exceeds(lo,b-1-2*c,2*(A*(c+1)+S)):
        return None
    T = A*C+S
    D = H*C-T
    X = A*b*(c+1)+S
    u = max(lo, X//D+1)
    v = (X*u+3*T)//(D*u)
    reasons = []
    for p in range(u,v+1):
        factor = next((d for d in range(2,min(4096,isqrt(p))+1) if p%d==0),None)
        if factor:
            reasons.append(str(factor))
        elif terminal_rejected(A,S,H,p,b,c):
            reasons.append('terminal')
        else:
            return None
    return f'window {u}..{v} [ '+', '.join(reasons)+' ]'


def certify_count(order, least, exponent, count, *, survey=False):
    """Return status and one record per ordered pair; uncertified pairs remain explicit.

    The optional survey also tests higher prime powers; it is unnecessary
    for any of the ten overflowing 53-prefix counts.
    """
    if order < 1 or exponent < 1 or count < 4 or least < 7 or any(
            least%i==0 for i in range(2,isqrt(least)+1)):
        raise ValueError('need a prime least >= 7, positive exponents and count >= 4')
    A,S,H = coefficients(order,least,exponent)
    T = A*count+S
    D = H*count-T
    if D <= 0:
        return {'status':'proved','count':count,'upper':None,'reason':'nonpositive divisor gap','rows':[]}
    hi = 2*H*count//D
    g = gcd(gcd(A,S),H)
    primitive = (A//g,S//g,H//g)
    rows = []
    for i in range(2,isqrt(count)+1):
        if count%i:
            continue
        b,c = i-1,count//i-1
        native = next((m for m in NATIVE if witness((A,S,H),b,c,m) is None),None)
        mod = None
        if native is None and survey:
            mod = next((m for m,p in EXTRA if p<=least and witness(primitive,b,c,m) is None),None)
        for e,f in ((b,c),(c,b)) if b!=c else ((b,c),):
            lo = max(least+1,e*T//((e+1)*D)+1)
            if native is not None: reason = f'native modulus {native}'
            elif lo > hi: reason = 'empty prime interval'
            else: reason = exclusion(A,S,H,count,e,f,lo)
            if reason is None and mod is not None: reason = f'primitive modulus {mod}'
            rows.append({'b':e,'c':f,'lower':lo,'native':native,'primitive':mod,
                         'reason':reason if reason is not None else 'unproved'})
    return {'status':'unproved' if any(r['reason']=='unproved' for r in rows) else 'proved',
            'count':count,'upper':hi,'rows':rows}


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--count',type=int,help='verify just this product; exits 1 if unproved')
    opts = cli.parse_args()
    A,S,H = coefficients(53,53,53)
    G = H-A
    minimum = S//G+1
    maximum = (2**32*S)//(2**32*G-2*H)
    assert G > 0 and 2**32*G > 2*H and (minimum,maximum) == (2757,2766)
    if opts.count is not None:
        result=certify_count(53,53,53,opts.count,survey=True)
        print(result)
        return int(result['status'] != 'proved')
    print('overflow counts',minimum,maximum,'coefficient gcd',gcd(gcd(A,S),H))
    rejected = surviving = 0
    for C in range(minimum,maximum+1):
        result=certify_count(53,53,53,C,survey=True)
        assert result['status']=='proved' and result['upper']>=2**32
        print('count',C,'upper',result['upper'])
        for r in result['rows']:
            if r['native'] is not None:
                print('  native veto',r['b'],r['c'],r['native'])
                rejected += 1
            else:
                print('  native survivor',r['b'],r['c'],r['lower'],result['upper'],
                      'primitive veto',r['primitive'],r['reason'])
                surviving += 1
    assert (rejected,surviving)==(54,10)
    print(rejected,'ordered pairs vetoed by the native moduli;',surviving,
          'remaining ordered pairs excluded by height or compositeness.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
