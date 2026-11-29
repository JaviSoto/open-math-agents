"""Compare Arb-enclosed minimum heights with real-root counts, without float selection."""
import argparse
from functools import reduce
from math import comb

from flint import arb, ctx, fmpq, fmpq_poly


def counts_and_height(n, numbers):
    polynomial = fmpq_poly([comb(n,j)*numbers[n-j] for j in range(n+1)])
    roots = polynomial.complex_roots()
    real = sum(multiplicity for z,multiplicity in roots if z.imag == 0)
    positive = [z.imag for z,_ in roots if z.imag > 0]
    assert all(z.imag == 0 or z.imag > 0 or z.imag < 0 for z,_ in roots)
    assert real + 2*sum(m for z,m in roots if z.imag > 0) == n
    return real, reduce(arb.min, positive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=12)
    parser.add_argument("--limit", type=int, default=150)
    args = parser.parse_args()
    if not 12<=args.first<args.limit:
        parser.error("use 12 <= first < limit")
    ctx.prec=max(256,2*args.limit)
    numbers = [fmpq.bernoulli(k) for k in range(args.limit+1)]
    previous, height = counts_and_height(args.first,numbers)
    drops = []
    for n in range(args.first+1,args.limit+1):
        current, new_height = counts_and_height(n,numbers)
        assert new_height<height or height<new_height, f"overlapping minimum enclosures at n={n}"
        if new_height<height:
            assert current==previous-3, (n,previous,current)
            drops.append(n)
        else:
            assert current==previous+1, (n,previous,current)
        previous, height = current,new_height
    print(f"Every one of {args.limit-args.first} strict height comparisons matches the real-count change.")
    print(f"Drops ({len(drops)}):", drops)


if __name__ == "__main__":
    main()
