"""Replay the separated-prime certificate for A245212, 7-exponents 110–126.

Compile seven_far_245212.cpp using its first lines, then run this script with
the resulting executable. An optional --first/--last restricts the rows.
"""

import argparse
from math import isqrt
from pathlib import Path
import subprocess


def moments(prime, exponent):
    """Independent of the native closed forms: add the individual terms."""
    powers = [prime**i for i in range(exponent + 1)]
    return (sum(i * power for i, power in enumerate(powers, start=1)),
            sum(powers), (exponent + 1) * powers[-1])


def prime_window(exponent):
    w2, s2, t2 = moments(2, 6)
    w7, s7, t7 = moments(7, exponent)
    mass = 2 * t2 * t7
    sigma = s2 * s7
    gap = mass - w2 * w7
    if gap <= 0:
        raise ValueError(f"Exponent {exponent} has no positive one-prime gap")
    count = max(4, sigma // gap + 1)
    while all(count % d for d in range(2, isqrt(count) + 1)):
        count += 1
    return 3 * mass // gap + 1, 2 * mass * count // (gap * count - sigma)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--first', type=int, default=110)
    parser.add_argument('--last', type=int, default=126)
    parser.add_argument('--workers', type=int, default=2, choices=range(1, 31), metavar='1–30')
    args = parser.parse_args()
    if not (110 <= args.first <= args.last <= 126):
        parser.error('Choose an increasing range within 110–126')

    for exponent in range(args.first, args.last + 1):
        low, high = prime_window(exponent)
        if low > high:
            print(f'a={exponent} empty range={low}..{high}', flush=True)
        else:
            subprocess.run([str(args.binary.resolve()), str(exponent), str(low), str(high),
                            str(args.workers)], check=True)


if __name__ == '__main__':
    main()
