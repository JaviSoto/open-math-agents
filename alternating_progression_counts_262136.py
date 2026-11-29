"""Independently count candidate parameters and interval shapes.

Usage: python3 alternating_progression_counts_262136.py 512 --prime-moment
Without --prime-moment, count the original --moment-prune replay. This
does not compute residues or prove their exact inequality.
"""

import argparse
from functools import cache
from math import gcd


def totients(limit):
    values = list(range(limit + 1))
    for p in range(2, limit + 1):
        if values[p] == p:
            for multiple in range(p, limit + 1, p):
                values[multiple] -= values[multiple] // p
    return values


def totals(height, prime_moment, dyadic_moment=False):
    phi = totients(height**2)

    @cache
    def interval_count(first, modulus):
        length = height - first + 1
        largest_half = length // 2
        even = sum(length + 1 - 2*half for half in range(1, largest_half + 1)
                   if half - modulus >= 1 or half + modulus <= largest_half)
        odd = sum(1 + min(center - first, height - center)
                  for center in range(first, height + 1)
                  if center - modulus >= first or center + modulus <= height)
        return even + odd

    parameters = blocks = 0
    for power in range(1, height):
        first = 1 if power == 1 else power + 1
        gap = height - first
        # Start from the original wider step range for both modes.
        for step in range(1, power*gap + 1):
            if power == step == 1:
                continue
            divisor = gcd(power, step)
            if prime_moment or dyadic_moment:
                divisor = gcd(2, divisor)
            if dyadic_moment and step % 4 == 0:
                divisor = 1
            modulus = step // divisor
            if modulus > gap:
                continue
            parameters += phi[step]
            if step == 1:
                length = height - first + 1
                blocks += length*(length + 1)//2
                continue
            # Exactly one offset at first=1 has denominator one, giving
            # first=2 instead. Its admissible singleton cannot collide.
            unit_offset = int(first == 1)
            blocks += (phi[step] - unit_offset)*interval_count(first, modulus)
            if unit_offset:
                blocks += interval_count(2, modulus)
    return parameters, blocks


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("height", type=int)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--prime-moment", action="store_true")
    mode.add_argument("--dyadic-moment", action="store_true")
    args = cli.parse_args()
    if args.height < 2:
        cli.error("Height must be at least two")
    parameters, blocks = totals(args.height, args.prime_moment, args.dyadic_moment)
    print(f"N={args.height} parameters={parameters:,} blocks={blocks:,}")
