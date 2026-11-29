"""Compute exact near-pole bounds before scanning the middle A245212 window.

The integer formulas are those in CountWindowPoleSqueeze245212.Numeric,
automaticData and RankThreeFiveCount245212.lengths. No floating point or
primality probabilities are used. A failed numeric guard aborts the row.
"""

import argparse
from math import isqrt
from pathlib import Path
import subprocess

from fixed_least_batch_245212 import coefficients
from kellner_derivatives import primes_through
from rank_three_middle_blocks_245212 import ilog


def degree(weight, sigma, prime, last, length):
    return (ilog(prime, last) + 1) * length + ilog(prime, 2 * (weight * (length + 1) + sigma)) + 2


def cost(weight, sigma, last, length):
    square = last * last
    return 2 * (weight * (length + 1) * square + last * (weight + sigma * square)) + weight + sigma * square


def near_cap(cofactor, weight, sigma, prime, last, far_length):
    upper = 0
    for bit in range(last.bit_length()):
        low = max(prime + 1, 2**bit)
        high = min(last, 2**(bit + 1))
        if low > high:
            continue
        initial = 2 * weight * (prime + high)
        size = 2 + 3 * (cofactor.bit_length() + initial * high.bit_length())
        round_cost = 2 * weight * (size + 1) * high**2 + weight + sigma * high**2
        first = max(sigma * high // weight + 1, ilog(prime, round_cost) + 1)
        border = degree(weight, sigma, prime, high, first)
        short = ilog(prime, cost(weight, sigma, high, border)) if border + 1 < low else first
        upper = max(upper, degree(weight, sigma, prime, high, max(short, far_length)))
    return upper


def squeeze_data(exponent, weight, sigma, mass, prime):
    """Return the six integers in the verified Numeric predicate."""
    anchor = 7**exponent
    reduced_gap = mass * (prime - 1) - weight * prime
    if not (anchor >= 72 and reduced_gap > 0 and prime > exponent + 1):
        raise ValueError(f'Exhaustive affine bounds do not apply at exponent {exponent}, prime {prime}')

    last_prime = 1 + 2 * weight * prime // reduced_gap
    far_length = 2 * (weight + sigma * (prime - 1)) // weight
    first = near_cap(64 * anchor, weight, sigma, prime, last_prime, far_length)
    second = first + ilog(prime, 2 * (weight * (first + 1) + sigma)) + 2
    extent = max(first, second)
    if extent + 1 < prime:
        short = ilog(prime, cost(weight, sigma, last_prime, extent))
        first = min(first, degree(weight, sigma, prime, last_prime, short))
    first = max(first, 4 * sigma * (prime - 1) // reduced_gap)
    second = first + ilog(prime, 2 * (weight * (first + 1) + sigma)) + 2
    roof = 2 * (prime**2 * far_length * weight * (first + 1) +
                (prime + 1) * (sigma * prime + far_length * weight))
    last_prime = max(last_prime, roof // (anchor // 72) + 1)
    scale = 1538 * prime**2 * (first + 1) * (second + 1)
    if scale * last_prime**2 >= anchor:
        raise ValueError(f'Affine gap size check failed at exponent {exponent}, prime {prime}')

    envelope = sigma + weight * (first + second + 2)
    short = ilog(prime, envelope) - 1
    quick = ilog(prime, 2 * (sigma * prime + weight * (far_length + 1))) + 1
    cap = max(far_length, short, quick, ilog(prime, 2 * (weight * (short + 1) + sigma) * envelope) + 1)
    return first, second, last_prime, short, cap, quick


def windows(exponent):
    weight, sigma, half_mass = coefficients(7, 6, exponent)
    mass = 2 * half_mass
    gap = mass - weight
    first = mass // gap + 1
    last = 3 * mass // gap
    primes = primes_through(last)
    if mass % gap == 0 and mass // gap in primes:
        raise ValueError(f'Exact prime pole at exponent {exponent}: p={mass // gap}')
    least_count = max(4, sigma // gap + 1)
    while all(least_count % d for d in range(2, isqrt(least_count) + 1)):
        least_count += 1

    for prime in primes:
        if prime < first:
            continue
        margin = prime * gap - 2 * mass
        count_cap = prime * sigma // margin if margin > 0 else None
        if count_cap is not None and count_cap < least_count:
            yield prime, 0, 0, least_count, 0
            continue
        if count_cap is not None and count_cap <= 2 * least_count:
            upper_b = upper_c = count_cap // 2 - 1
        else:
            first_bound, second_bound, _, _, square_bound, _ = squeeze_data(exponent, weight, sigma, mass, prime)
            upper_b = min(first_bound, square_bound)
            upper_c = min(second_bound, square_bound)
        bounds_count = (upper_b + 1) * (upper_c + 1)
        last_count = bounds_count if count_cap is None else min(bounds_count, count_cap)
        yield prime, upper_b, upper_c, least_count, last_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path, nargs='?')
    parser.add_argument('--first', type=int, default=110)
    parser.add_argument('--last', type=int, default=126)
    parser.add_argument('--workers', type=int, default=2, choices=range(1, 31))
    args = parser.parse_args()
    if not (110 <= args.first <= args.last <= 126):
        parser.error('Choose an increasing range within 110–126')
    for exponent in range(args.first, args.last + 1):
        data = list(windows(exponent))
        if args.binary:
            rows = ''.join(' '.join(map(str, row)) + '\n' for row in data)
            subprocess.run([str(args.binary.resolve()), '--near', str(exponent), str(args.workers)],
                           input=rows, text=True, check=True)
        else:
            print('a=', exponent, 'primes=', len(data), 'caps=', max(row[1] for row in data),
                  max(row[2] for row in data), 'sum first lengths=', sum(row[1] for row in data), flush=True)


if __name__ == '__main__':
    main()
