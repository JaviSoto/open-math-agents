"""Enclose each labelled small root by Banach iteration and Arb arithmetic.

Run with python-flint installed: python multinacci_roots.py 4 32 127 128 1024.
The enclosures use a proved geometric tail; no numerical polynomial root finder
or matching of unordered approximate roots is required.
"""

import argparse
from flint import acb, arb, ctx


def enclosures(k):
    assert k >= 2
    pi = arb.pi()
    for h in range(1, k // 2 + 1):
        t = 2 * pi * h / k
        omega = acb(0, t).exp()
        z = omega
        m = 0
        while k**m < 2**100:
            z = omega * (-(2 - z).log() / k).exp()
            m += 1
        # Both the initial point and its unknown fixed point lie in the disk.
        err = arb(0, arb(2) / k**m)
        ball = z + acb(err, err)
        theta = t - (2 - ball).arg() / k
        yield h, t, ball, theta


def describe(k):
    pi = arb.pi()
    upper = list(enclosures(k))
    gains = []
    radii = []
    left = 0
    for h, t, z, theta in upper:
        assert abs(z) < 1 and abs(theta - t) < pi / (6 * k)
        assert not z.real.contains(0)
        if z.real < 0:
            left += 1 if 2 * h == k else 2
        gains.append(k * (theta - t))
        radii.append(abs(z))
    assert left == k - 1 - 2 * ((k - 1) // 4)
    assert all(r > s for r, s in zip(radii, radii[1:]))
    max_gain = max(gains, key=float)
    assert all(g <= max_gain or g.overlaps(max_gain) for g in gains)
    gaps = [(r - s) * k**3 for r, s in zip(radii, radii[1:])]
    if gaps:
        assert all(g > arb(1) / 8 for g in gaps)
    mingap = min(gaps, key=float) if gaps else None
    if gaps:
        assert all(g >= mingap or g.overlaps(mingap) for g in gaps)
    print(
        f"k={k}: left/right={left}/{k-left}, max kΔθ={float(max_gain):.9f}, "
        f"k(π/6-max kΔθ)={float(k*(pi/6-max_gain)):.9f}, "
        f"k³ min distinct inner modulus gap={float(mingap) if gaps else None}, "
        f"k³(1-largest inner modulus)={float(k**3*(1-radii[0])):.9f}"
    )


if __name__ == "__main__":
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("degrees", type=int, nargs="+")
    args = cmd.parse_args()
    ctx.prec = 180
    for degree in args.degrees:
        describe(degree)
