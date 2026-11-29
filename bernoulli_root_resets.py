"""Compare the limiting sawtooth with certified Bernoulli roots (python-flint)."""
import argparse
from math import atan, atan2, ceil, comb, cos, cosh, e, exp, log, pi, sin, sinh, sqrt

from flint import ctx, fmpq, fmpq_poly


S = 2*pi*e
A = S/(sqrt(2*pi)*(exp(S)-1))
H0 = log(2/sqrt(1+e*e))/S + atan(e)/(2*pi)
DRIFT = 0.25 - 1/S


def profile(y):
    if y == 0:
        return H0
    a = cos(S*y)/cosh(2*pi*y)
    b = -sin(S*y)/sinh(2*pi*y)
    # Unwrap the argument: exp(i*S*y)*(a+ib) has positive real part.
    angle = -S*y + atan2(a*sin(S*y)+b*cos(S*y), a*cos(S*y)-b*sin(S*y))
    return log(2/sqrt(a*a+b*b))/S - angle/(2*pi)


def height(n):
    u = (n+0.5*log(n))/S
    phase = (n/4-u+log(A)/S-H0) % 1
    lo, hi = 0., 1.
    assert profile(hi)>H0+1
    for _ in range(55):
        mid = (lo+hi)/2
        if profile(mid)<H0+phase:
            lo = mid
        else:
            hi = mid
    return phase, (lo+hi)/2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100)
    parser.add_argument("--first", type=int, default=20)
    args = parser.parse_args()
    if not 20<=args.first<=args.limit:
        parser.error("use 20 <= first <= limit")
    ctx.prec = max(256, ceil(2*args.limit))
    bernoulli = [fmpq.bernoulli(i) for i in range(args.limit+1)]
    previous = None
    missed = []
    actual_resets = []
    largest_error_away = 0.
    for n in range(args.first,args.limit+1):
        p = fmpq_poly([comb(n,j)*bernoulli[n-j] for j in range(n+1)])
        ys = [z.imag for z,m in p.complex_roots() if z.imag > 0]
        # Roots related by B_n(1-z)=(-1)^n B_n(z) can give identical heights.
        lowest = min(ys, key=float)
        ph,predicted = height(n)
        if 0.08<=ph<=0.92:
            largest_error_away=max(largest_error_away,abs(float(lowest)-predicted))
        if previous:
            last,prev_phase=previous
            assert lowest<last or lowest>last
            if lowest<last:
                actual_resets.append(n)
            if bool(lowest<last)!=(ph<prev_phase):
                missed.append(n)
        previous = lowest,ph
    print(f"degrees {args.first}..{args.limit}")
    print("numeric reset degrees:", actual_resets)
    print("reset disagreements with asymptotic phase:", missed)
    print("max height discrepancy on phase [0.08, 0.92]:", f"{largest_error_away:.6g}")
    print("limiting mean gap:", 1/DRIFT)


if __name__ == "__main__":
    main()
