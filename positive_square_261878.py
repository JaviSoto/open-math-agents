"""Check the rational enclosures and finite floor for reciprocal-square progressions.

Run: uv run --with sympy==1.14.0 python positive_square_261878.py
"""
from math import comb, gcd, lcm
from sympy import Poly, QQ, Rational, factor, symbols


def main():
    z, k, w = symbols('z k w')
    primitive = 0
    for c, r in [(1, 1), (Rational(-1, 12), 3), (Rational(7, 240), 5), (Rational(-31, 1344), 7)]:
        primitive += c / z**r
        gap = factor(primitive.subs(z, k-Rational(1, 2))-primitive.subs(z, k+Rational(1, 2))-1/k**2)
        numerator, denominator = gap.as_numer_denom()
        for expression in (numerator*(-1)**((r-1)//2), denominator):
            q = Poly(expression.subs(k, w+1), w)
            assert q.TC() > 0 and min(q.coeffs()) >= 0
    print('per-term rational upper/lower bounds verified for k>=1')

    s0, y0 = symbols('s y')
    s, y = (Poly(z, s0, y0, domain=QQ) for z in (s0, y0))
    B = 6720*y**6
    F = B
    for r, coefficient in ((3, -560), (5, 196), (7, -155)):
        # For odd r, (b^r-a^r)/(b-a) is the Lucas sum b^r+(-a)^r
        # divided by h=b-a. The product of the two bases is -Y.
        D = sum((Rational(r, r-j)*comb(r-j, j)*s**((r-1)//2-j)*y**j
                 for j in range((r-1)//2+1)), 0*s)
        F += coefficient*D*y**(7-r)
        if r == 5:
            upper = F
    lower = F

    def positive(name, P):
        # Substitute Y=4s+v, s=1+w. All remaining coefficients must be nonnegative.
        shifted = 0*s
        for (i, j), a in P.terms():
            shifted += a*s**i*(y+4*s)**j
        shifted = shifted.shift_list([1, 0])
        assert shifted.TC() > 0 and min(shifted.coeffs()) >= 0, name
        print(name, len(shifted.terms()), 'nonnegative coefficients')

    positive('normalized sum positive', lower)
    positive('E decreases', 8*y*B-(4*y+1)*upper)
    for name, A, sign in [('lower E', upper, 1), ('upper E', lower, -1)]:
        err = 12*y**2*B**2-3*y*(4*y+1)*B*A-(s-1)*A**2
        positive(name, sign*y*err + 12*s*A**2)

    # u < l and l^2 < 2t. Checking all admissible blocks (including
    # overlaps) is inexpensive. The common denominator makes this exact.
    endpoint = 127
    parameters = blocks = 0
    for u in range(1, 16):
        for v in range(u):
            if gcd(u, v) != 1:
                continue
            ds = [u*i-v for i in range(1, endpoint+1)]
            multiple = lcm(*ds)
            modulus = multiple**2
            prefix = [0]
            for d in ds:
                prefix.append(prefix[-1]+(multiple//d)**2)
            seen = set()
            for a in range(1, endpoint+1):
                end = 1 if a == 1 and u-v == 1 else endpoint
                for b in range(a, end+1):
                    value = (prefix[b]-prefix[a-1]) % modulus
                    assert value not in seen, (u, v, a, b)
                    seen.add(value)
            parameters += 1
            blocks += len(seen)
    assert 16**2 >= 2*endpoint
    print('endpoint', endpoint, 'parameters', parameters, 'exact fractional parts', blocks)


if __name__ == '__main__':
    main()
