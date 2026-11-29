"""Arb checks of the residue-zero root and the parity correction at sample orders."""

from argparse import ArgumentParser
from math import factorial

from flint import acb, arb, ctx


def sample(k):
    ctx.prec = 5 * k + 180
    m = k - 1
    a = arb(factorial(m)).root(m)
    R = a.mid()
    for _ in range(12):
        defect = m * (R / a).log() + (1 + R / k).log()
        R = (R - defect / (m / R + 1 / (k + R))).mid()
    radius = arb(2) ** (-2 * k - 80)
    equation = lambda t: m * (t / a).log() + (1 + t / k).log()
    assert equation(R - radius) < 0 < equation(R + radius)

    # Finite Fourier formula independent of the factorial-tail expansion.
    unit_angle = acb(0, 2 * arb.pi())
    roots = [(unit_angle * j / k).exp() for j in range(1, k)]
    v = (a * (unit_angle * (m // 2) / m).exp()).mid()

    def values(v):
        terms = [(1 - w) * (w * v).exp() for w in roots]
        return sum(terms) / k, sum(w * z for w, z in zip(roots, terms)) / k

    for _ in range(13):
        value, deriv = values(v)
        v = (v - value / deriv).mid()
    value, deriv = values(v)
    # |D''| <= 2 exp(|v|+radius), so Rouché certifies one simple zero.
    assert abs(value) + radius**2 * (abs(v) + radius).exp() < radius * abs(deriv)
    correction = k**2 * (abs(v) - R)
    error = 2 * k**2 * radius
    correction = arb(correction.mid(), correction.rad() + error)
    return R, correction


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="*", default=[15, 16, 31, 32, 63, 64, 127, 128])
    args = parser.parse_args()
    for k in args.k:
        if k < 3:
            parser.error("order must be at least 3")
        R, correction = sample(k)
        print(f"k={k}: R={R.str(15)}, k^2 (|v|-R)={correction.str(12)}")
    print("even-order limit:", (arb.pi()**2 / (2 * (arb.const_e() + 1)**2)).str(15))
