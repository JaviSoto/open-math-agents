"""Isolate one Bernoulli root at height about 0.2 sqrt(n) and compare its two predictions.

Uses python-flint's complex-ball Bernoulli polynomial evaluations. The accepted disk
passes a contraction test on the actual polynomial, independently of the asymptotic.
"""
import argparse
from math import factorial

from flint import acb, arb, ctx


def midpoint(z):
    return acb(z.real.mid(), z.imag.mid())


def example(n):
    ctx.prec=3*n+256
    pi=arb.pi()
    two=2*pi
    s=two*arb(1).exp()
    I=acb(0,1)
    d=s+I*two
    A=s/two.sqrt()/(s.exp()-1)
    u=(n+arb(n).log()/2)/s
    target=arb(n).sqrt()/5
    raw=(target*(s**2+two**2)+two*(s*u-A.log()))/(two*s)-arb(n)/4
    k=int((raw+arb(1)/2).floor().unique_fmpz())
    z0=(s*u-A.log()+I*(pi*n/2+two*k))/d
    z1=z0+s**2*(z0-u)**2/(2*n*d)
    z=midpoint(z1)
    for _ in range(4):
        lam=(n-1)/z
        f=(n-1)*z.log()+n*two.log()-arb(n).lgamma()-lam-(1-(-lam).exp()).log()+I*(two*z-pi*n/2-two*k)
        df=lam+lam/z/(1-(-lam).exp())+I*two
        z=midpoint(z-f/df)

    scale=two**n/factorial(n)
    radius=arb(2)**(-n)
    for _ in range(18):
        f=z.bernoulli_poly(n)*scale
        df=n*z.bernoulli_poly(n-1)*scale
        if 2*abs(f)<radius*abs(df):
            break
        z=midpoint(z-f/df)
    else:
        raise ArithmeticError(f"could not obtain a sufficiently precise center in degree {n}")
    # For all w, |T_n''(w)| <= 16*pi²*exp(2*pi*|w|) by the coefficient bound.
    # These inequalities make w -> w - T_n(w)/T_n'(z) a contraction of the disk.
    curvature=16*pi**2*(two*(abs(z)+radius)).exp()
    assert 2*radius*curvature < abs(df)
    assert 2*abs(f) < radius*abs(df)
    # Enclose root-to-prediction distances; each radius is 2^-n.
    error0=arb(0,radius)+abs(z-z0)
    error1=arb(0,radius)+abs(z-z1)
    assert error1<error0, (n,k)
    print(f"{n:5d} {k:6d} {float(z.imag):11.6f} {float(error0):11.6f} {float(error1):11.6f}",flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degrees",nargs="*",type=int,default=[256,512,1024])
    args=parser.parse_args()
    print("    n      k      height      linear    quadratic")
    for n in args.degrees:
        if n<256:
            parser.error("the demonstration uses n >= 256")
        example(n)


if __name__ == "__main__":
    main()
