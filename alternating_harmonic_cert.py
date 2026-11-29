"""Check the rational bounds used to classify alternating harmonic segments.

Run: uv run --with sympy python alternating_harmonic_cert.py
"""
from itertools import groupby
from math import comb, isqrt

from sympy import Poly, QQ, symbols


def main():
    s0, y0 = symbols("s y")
    s, y = [Poly(w, s0, y0, domain=QQ) for w in (s0, y0)]
    one = s**0

    def shifted(P, sbase, ybase, name):
        """s=sbase+u, y=ybase(s)+v: positive coefficients prove P>0."""
        Q = 0 * one
        for (i, j), c in P.terms():
            Q += c * s**i * (y + ybase)**j
        Q = Q.shift_list([sbase, 0])
        nonpositive = [(m, c) for m, c in Q.terms() if c < 0]
        assert not nonpositive and Q.TC() > 0, (name, nonpositive[:4], Q.TC())
        print(name, len(Q.terms()), "nonnegative coefficients")

    def moments(odd):
        # h=F*Y/m for even and h=F*Y/x for odd. The two sech Taylor
        # bounds give h_lower <= h <= h_upper, with denominator B=64Y^6.
        B = 64 * y**6
        A = 0 * one
        for r, coeff in [(1, 64), (3, -16), (5, 20), (7, -61)]:
            W = 0 * one
            for j in range(int(not odd), r + 1, 2):
                W += comb(r, j) * (y+s)**((r-j)//2) * s**(j//2)
            A += coeff * W * y**(7-r)
            if r == 5:
                upper = A
        return A, upper, B

    low, high, B = moments(False)
    # m^2=s, Q=(Y+3/4)/m, E=(1/F-Q)/F.
    # E decreases with h on our interval; bound |E-(1-1/s)| by C/Y.
    C = 16
    for name, A, sign in [("even lower", high, 1), ("even upper", low, -1)]:
        aerr = 4*y**2*B**2 - y*(4*y+3)*B*A - 4*(s-1)*A**2
        shifted(sign*y*aerr + 4*C*s*A**2, 1, 8*s, name)
    shifted(low, 1, 8*s, "even positive")
    shifted(8*y*B-(4*y+3)*high, 1, 8*s, "even monotonicity")

    low, high, B = moments(True)
    # s=(n+1/2)^2, x^2=Y+s, L=1/F, J=x(x-L)+x/L-1-n(n+1).
    # J=Y-3/4 -Y/h +(Y+s)*h/Y is increasing in h.
    for name, A, sign in [("odd lower", low, 1), ("odd upper", high, -1)]:
        jnum = (4*y-3)*y*A*B - 4*y**2*B**2 + 4*(y+s)*A**2
        shifted(sign*jnum + 4*16*A*B, 2, s**2+4, name)
    shifted(low, 2, s**2+4, "odd positive")


def finite():
    """Equality over Q implies equality in F_p; exhaust all possible short strips."""
    limit = 4095
    width = isqrt(8 * limit)
    modulus = 2**61 - 1
    prefix = [0]
    for i in range(1, limit + 1):
        inv = pow(i, -1, modulus)
        prefix.append((prefix[-1] + (-inv if i % 2 else inv)) % modulus)
    blocks = []
    for a in range(2, limit + 1):
        for b in range(a, min(limit, a + width - 1) + 1):
            value = prefix[b] - prefix[a-1]
            value = (-value if a % 2 else value) % modulus
            blocks.append((value, a, b))
    blocks.sort()
    matches = []
    for _, group in groupby(blocks, key=lambda t: t[0]):
        rows = list(group)
        for j, (_, a, b) in enumerate(rows):
            for _, c, t in rows[j+1:]:
                if b < c:
                    assert b == a+1 and c == t == a*(a+1), (a,b,c,t)
                    matches.append(a)
    expected = [a for a in range(2, limit) if a*(a+1) <= limit]
    assert sorted(matches) == expected
    print(f"t <= {limit}: {len(blocks)} blocks; {len(matches)} disjoint equal residues, "
          f"exactly a={min(matches)}..{max(matches)} with [a,a+1] and [a(a+1),a(a+1)]")


if __name__ == "__main__":
    main()
    finite()
