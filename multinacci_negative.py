"""Exact repeated negative-index magnitudes in an even-order Fibonacci sequence.

Python integers suffice for the census. The optional --heat switch uses
python-flint to certify the limiting last-descent constant by ball arithmetic.
"""

import argparse
from collections import defaultdict


def census(k):
    if k < 2 or k % 2:
        raise ValueError("the order must be even and at least two")
    a = [0] * (k - 1) + [1, 1]
    run = 0
    largest = 1
    last_descent = k - 1
    while run < k + 1:
        value = 2 * a[-k] + a[-k - 1]
        if value <= a[-1]:
            last_descent = len(a) - 1
        run = run + 1 if value > largest else 0
        largest = max(largest, value)
        a.append(value)
    # All subsequent first differences are positive by the same recurrence,
    # and the verified terminal block consists of consecutive strict records.
    occurrences = defaultdict(list)
    for index, value in enumerate(a[1:], 1):
        occurrences[value].append(index)
    multiple = {v: idx for v, idx in sorted(occurrences.items()) if len(idx) > 1}
    return len(a) - 1, last_descent, multiple


def heat_constant():
    from flint import arb, ctx

    ctx.prec = 160
    pi = arb.pi()
    log3 = arb(3).log()
    radius_error = arb("1e-30")

    def series(x, y):
        val, derivative = log3, arb(0)
        for j in range(1, 6):
            w = 2 * pi * j
            c, s = (w * y).cos(), (w * y).sin()
            amp = 2 * (-w**2 * x / 9).exp()
            val += amp * (log3 * c - w * s)
            derivative -= amp * w * (log3 * s + w * c)
        return val + arb(0, radius_error), derivative + arb(0, radius_error)

    lo = arb("0.5589234798")
    hi = arb("0.5589234799")
    # Bounds for omitted modes j>=6 using j²>=36+12(j-6).
    # For all x>=.55 one has w_1²*x/9 > 2.4; the second derivative of H is <400
    # by summing the first five modes and bounding the same geometric tail.
    lam = 4 * pi**2 * arb(".55") / 9
    assert lam > arb("2.4")
    # w_j^a*(log3+w_j) for derivatives through a=2 grows by < 2 per step,
    # whereas exp(-lam*j²) shrinks by exp(-12*lam) or better for j>=6.
    tail = 2 * (12 * pi) ** 2 * (log3 + 12 * pi) * (-36 * lam).exp()
    tail /= 1 - 2 * (-12 * lam).exp()
    assert tail < radius_error
    second = tail + sum(
        2 * (2*pi*j)**2 * (log3+2*pi*j) * (-lam*j*j).exp() for j in range(1, 6)
    )
    assert second < 400
    witness = arb(".27716016")
    assert series(lo, witness)[0] < 0
    todo = [(arb(1)/2, arb(1)/2)]
    leaves = 0
    while todo:
        midpoint, radius = todo.pop()
        val, slope = series(hi, midpoint)
        if val - abs(slope)*radius - 200*radius**2 > 0:
            leaves += 1
            continue
        if radius < arb("1e-11"):
            raise ArithmeticError("the positive-side certificate did not close")
        half = radius / 2
        todo.extend(((midpoint - half, half), (midpoint + half, half)))
    print(f"0.5589234798 < critical time < 0.5589234799; {leaves} dyadic intervals")


if __name__ == "__main__":
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("orders", type=int, nargs="*")
    cmd.add_argument("--heat", action="store_true")
    args = cmd.parse_args()
    for k in args.orders:
        stop, descent, multiple = census(k)
        print(f"k={k}: terminal record={stop}, last nonincrease={descent}, D/k³={descent/k**3:.8f}")
        for value, indices in multiple.items():
            print(f"  {value}: {','.join(map(str, indices))}")
    if args.heat:
        heat_constant()
