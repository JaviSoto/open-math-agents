"""Generate rational isolating disks; the emitted Lean inequalities certify the roots.

Usage: python with python-flint installed, this script, [first last].
Only root proposals use Arb. All checks here use exact rational arithmetic, and
the resulting Lean file is independently checkable without Python or FLINT.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

from flint import ctx, fmpq, fmpq_poly

from bernoulli_disk_284849 import bernoulli_numbers, bernoulli_count


def scale(x, denominator):
    y = (x * denominator).mid().fmpq()
    return round(Q(int(y.p), int(y.q)))


def horner(coefficients, x):
    def mul(u, v):
        return u[0]*v[0]-u[1]*v[1], u[1]*v[0]+u[0]*v[1]
    a = b = (0, 0)
    for c in reversed(coefficients):
        p, q = mul(x, b)
        b = a[0]+p, a[1]+q
        p, q = mul(x, a)
        a = c+p, q
    return a, b


def certificate(n, bernoulli):
    coefficients = [bernoulli[n-j] * comb(n, j) for j in range(n+1)]
    polynomial = fmpq_poly([fmpq(c.numerator, c.denominator) for c in coefficients])
    proposal = polynomial.complex_roots()
    assert len(proposal) == n and all(multiplicity == 1 for _, multiplicity in proposal)
    M = max([1]+[int(float(abs(z.real)+abs(z.imag)))+1 for z,_ in proposal])
    curvature = sum(abs(c)*j*(j-1)*M**(j-2) for j,c in enumerate(coefficients) if j >= 2)
    expected, _ = bernoulli_count(n, bernoulli)
    # Use the coarsest certificate among this small family. This keeps kernel
    # integer arithmetic and the final list of centers small.
    for bits in range(6, 101, 2):
        r = Q(1, 2**bits)
        den = 2 ** (bits+5)
        data = sorted((scale(z.real, den), scale(z.imag, den)) for z,_ in proposal)
        coords = [(Q(a,den), Q(b,den)) for a,b in data]
        count = 0
        for x in coords:
            val, der = horner(coefficients, x)
            l = max(abs(der[0]),abs(der[1]))
            norm = x[0]**2+x[1]**2
            if sum(map(abs,x))+r>M or not l or 2*sum(map(abs,val))>r*l or 2*curvature*r>l:
                break
            if norm < (1-r)**2:
                count += 1
            elif not ((1+r)**2 < norm or (x == (1,0) and val == (0,0))):
                break
        else:
            if count != expected or any(max(abs(a-c),abs(b-d)) <= 2*r
                for j,(a,b) in enumerate(coords) for c,d in coords[:j]):
                continue
            return M, bits, data, count
    raise ValueError(f"no certificate for degree {n}")


def main():
    ctx.prec = 512
    low, high = map(int, sys.argv[1:]) if len(sys.argv) == 3 else (0, 28)
    bernoulli = bernoulli_numbers(high)
    out = ["import BernoulliDiskTable284849", "", "namespace OMA.BernoulliDiskRows284849",
           "open OMA.BernoulliDiskFinite284849 OMA.BernoulliDiskTable284849 OMA.BernoulliDisk284849",
           "", "def points (den : ℕ) (data : List (ℤ × ℤ)) : Finset Point :=",
           "  (data.map (fun (a,b) => ((a:ℚ)/den, (b:ℚ)/den))).toFinset", ""]
    for n in range(low, high+1):
        M, bits, data, expected = certificate(n, bernoulli)
        den = 2**(bits+5)
        out.extend([f"def row{n} := points {den} [",
                    ",\n".join("  "+",".join(f"({a},{b})" for a,b in data[j:j+3])
                                for j in range(0,len(data),3))+"]",
                    "",
                    "set_option maxRecDepth 16384 in",
                    f"theorem c{n} : count {n}={expected} :=",
                    f"  finite_count (M:={M}) (r:=1/{2**bits}) (cs:=row{n}) (by decide) (by norm_num) (by norm_num)",
                    "    (by decide +kernel) (by decide +kernel) (by decide +kernel)", ""])
        print(n, bits, expected)
    out.append("end OMA.BernoulliDiskRows284849")
    name = "BernoulliDiskRows284849" if (low, high) == (0, 28) else f"BernoulliDiskPilot{low}to{high}284849"
    Path(name+".lean").write_text("\n".join(out)+"\n")


if __name__ == "__main__":
    main()
