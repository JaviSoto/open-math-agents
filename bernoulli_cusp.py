"""Certify Bernoulli zeros next to an erfc zero and compare the three cusp terms.

Run with python-flint: python bernoulli_cusp.py [degrees ...].
Errors printed below are upper bounds; each root is enclosed by a contraction.
"""
import argparse
from math import factorial

from flint import acb, arb, ctx


def midpoint(z):
    return acb(z.real.mid(), z.imag.mid())

def audit_rightmost():
    """Count zeros of erfc in [-11/8,0] x [-3,3] by interval-certified winding."""
    from fractions import Fraction
    ctx.prec = 128
    left = Fraction(-11,8)
    def enclose(lo,hi):
        def rational(f):
            return arb(f.numerator)/f.denominator
        return arb(rational((lo+hi)/2),rational((hi-lo)/2))
    def box(a,b):
        return acb(*(enclose(min(u,v),max(u,v)) for u,v in zip(a,b)))
    def quadrant(z):
        if z.imag >= 0:
            return 0 if z.real >= 0 else 1
        return 3 if z.real >= 0 else 2
    def cover(a,b,depth):
        values = box(a,b).erfc()
        ends = [midpoint(box(v,v).erfc()) for v in (a,b)]
        if any(all(sign*getattr(z,part)>0 for z in [values,*ends])
               for part in ("real","imag") for sign in (-1,1)):
            turn = (quadrant(ends[1])-quadrant(ends[0]))%4
            assert turn != 2
            return (turn if turn < 2 else -1), 1
        if depth==25:
            raise ArithmeticError("could not certify winding on an edge")
        m = tuple((u+v)/2 for u,v in zip(a,b))
        k,l = cover(a,m,depth+1)
        i,j = cover(m,b,depth+1)
        return k+i,l+j
    low,high,zero = map(Fraction,(-3,3,0))
    vertices = [(left,low),(zero,low),(zero,high),(left,high),(left,low)]
    pieces = [cover(a,b,0) for a,b in zip(vertices,vertices[1:])]
    turns = sum(i for i,_ in pieces)
    assert turns==8
    print(f"erfc: winding {turns//4} from {sum(j for _,j in pieces)} certified edges",flush=True)


def normal_zero():
    """Return a complex rectangle enclosing a zero of erfc(x / sqrt(2))."""
    ctx.prec = 256
    t = acb("-1.916", "2.816")
    root_two = arb(2).sqrt()
    root_tau = (2 * arb.pi()).sqrt()
    for _ in range(8):
        f = (t / root_two).erfc() / 2
        df = -(-t**2 / 2).exp() / root_tau
        t = midpoint(t - f / df)
    f = (t / root_two).erfc() / 2
    df = -(-t**2 / 2).exp() / root_tau
    radius = arb(2)**-130
    size = abs(t) + radius
    curvature = size * (size**2/2).exp() / root_tau
    assert 2*abs(f) < radius*abs(df) and 2*radius*curvature < abs(df)
    interval = arb(0, radius)
    result = t + acb(interval, interval)
    point = result/root_two
    assert -arb(11)/8 < point.real < 0 and 0 < point.imag < 3
    return result


def example(n, xi):
    ctx.prec = 3*n + 256
    tau = 2*arb.pi()
    sqrt_n = arb(n).sqrt()
    first = n + sqrt_n*xi
    second = first + (xi**2 - 1)/3
    third = second + xi*(xi**2 - 7 + 6*arb.pi()**2)/(36*sqrt_n)
    w = midpoint(third)
    ii = acb(0, 1)
    # F_n and its first derivative F_{n-1}.
    scale = (-ii*tau)**n / factorial(n)
    radius = arb(2)**-n
    for _ in range(20):
        z = arb(1)/2 + ii*w/tau
        f = scale*z.bernoulli_poly(n)
        df = scale*ii*n/tau*z.bernoulli_poly(n-1)
        if 2*abs(f) < radius*abs(df):
            break
        w = midpoint(w-f/df)
    else:
        raise ArithmeticError(f"failed to enclose a root at degree {n}")
    # F_n'' = F_{n-2}, whose scaled Taylor coefficients have absolute value <=2.
    assert 4*radius*(abs(w)+radius).exp() < abs(df)
    distances = [abs(w-t)+radius for t in (first,second,third)]
    assert distances[2] < distances[1] < distances[0]
    print(f"{n:5d} "+" ".join(f"{float(e.upper()):12.7f}" for e in distances), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degrees", nargs="*", type=int, default=[128,256,512,1024])
    args = parser.parse_args()
    audit_rightmost()
    xi = normal_zero()
    print("    n       leading     constant       1/sqrt")
    for n in args.degrees:
        if n < 64:
            parser.error("the sample is designed for n >= 64")
        example(n, xi)


if __name__ == "__main__":
    main()
