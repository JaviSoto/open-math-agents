"""Recompute all irregular indices of the first missing Bacher prime, via FLINT.

Usage: uv run --no-project --with python-flint python bacher_missing_prime.py
The default run uses only the defining Bernoulli power series, no prime table.
"""
from math import isqrt
from flint import nmod_poly


def indices(p):
    """Read B_(2j) from x*coth(x)=cosh(x)/(sinh(x)/x), over F_p."""
    if p<5 or any(p%q==0 for q in range(2,isqrt(p)+1)):
        raise ValueError("expected a prime greater than 3")
    n=(p-1)//2
    cosine=[0]*n
    sine=[0]*n
    inverse_factorial=1  # Wilson: (p−2)! = 1 modulo p.
    for j in reversed(range(n)):
        sine[j]=inverse_factorial
        cosine[j]=inverse_factorial*(2*j+1)%p
        inverse_factorial=cosine[j]*(2*j)%p
    denominator=nmod_poly(sine,p)
    numerator=nmod_poly(cosine,p)
    coefficients=(numerator*denominator.inverse_series_trunc(n)).truncate(n)
    if (coefficients*denominator).truncate(n)!=numerator:
        raise ArithmeticError("power-series quotient did not reproduce the input")
    return [2*j for j in range(1,n) if not coefficients[j]]


if __name__=="__main__":
    for p,expected in [(37,[32]),(157,[62,110]),(2096569,[1205276])]:
        found=indices(p)
        if found!=expected:
            raise ArithmeticError((p,found))
        print(p,found,flush=True)
    p,k=2096569,1205276
    if (p-1)%(37*36) or (k-1)%37 or k%36!=32:
        raise ArithmeticError("blocking congruences")
