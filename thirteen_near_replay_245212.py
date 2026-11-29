"""Exact low-side exponent windows for a fixed dyadic and odd prime prefix.

Run with the compiled seven_far_245212.cpp verifier. The native side
independently enumerates the primes and checks receipt order. The arithmetic
uses RankThreeLowRectangle245212.bounds, or the original product-of-lengths
bound when it is available. Neither script guesses a cap on the last prime.
"""

import argparse
from pathlib import Path
import subprocess

from fixed_least_batch_245212 import coefficients
from kellner_derivatives import primes_through
from rank_three_middle_blocks_245212 import ilog
from seven_near_replay_245212 import degree, near_cap


def coarse_rectangle(cofactor, weight, sigma, half_mass, prime):
    full_mass = 2*half_mass
    gap = full_mass*(prime-1) - weight*prime
    last_cut = 1 + 2*weight*prime // gap
    far_length = 2*(weight+sigma*(prime-1)) // weight
    first = max(near_cap(cofactor, weight, sigma, prime, last_cut, far_length),
                4*sigma*(prime-1) // gap)
    second = first + ilog(prime, 2*(weight*(first+1)+sigma)) + 2
    return first, second, last_cut, far_length


def squeeze_numbers(anchor, weight, sigma, prime, first, second, last_cut, far_length):
    """Propose the guarded integers in DyadicThirteenNearSqueeze245212.Numeric."""
    if anchor < 288:
        return None
    roof = 2*(prime**2*far_length*weight*(first+1) +
              (prime+1)*(sigma*prime+far_length*weight))
    q_cap = max(last_cut, roof // (anchor // 288) + 1)
    if 196610*prime**2*q_cap**2*(first+1)*(second+1) >= anchor:
        return None
    envelope = sigma + weight*(first+second+2)
    short = ilog(prime, envelope)-1
    if short < 0:
        return None
    quick = ilog(prime, 2*(sigma*prime+weight*(far_length+1))) + 1
    cap = max(far_length, short, quick,
              ilog(prime, 2*(weight*(short+1)+sigma)*envelope) + 1)
    return q_cap, short, cap, quick


def far_rectangle(cofactor, weight, sigma, mass, prime, first):
    """Reuse the near bound, affine denominator, and logarithmic far bound."""
    u = prime-1
    gap = mass*u-weight*prime
    last_cut = 1+2*weight*prime//gap
    far_length = 2*(weight+sigma*u)//weight
    near_first = near_cap(cofactor, weight, sigma, prime, last_cut, far_length)
    far_first = 0
    for second in range(1, far_length+1):
        # Same coefficients and integer bounds as RankThreeFourSmallFar.
        slope = (second+1)*u*gap
        tail = sigma*u-(second+1)*weight
        constant = -prime*tail
        numerator_slope = prime*second*weight*u
        numerator_tail = second*weight-sigma*u
        top = 2*(numerator_slope*(first+1) +
                 abs(prime*numerator_tail) + abs(numerator_tail))+2
        length = max(ilog(prime, 2*abs(tail))+1,
                     degree(weight, sigma, prime, top, second))
        root, remainder = divmod(-constant, slope)
        if not remainder and 1 <= root-1 <= first:
            length = max(length, root-1)
        far_first = max(far_first, length)
    return max(near_first, far_first), near_first, far_length


def windows(exponent, squeeze=True, corner=False, *, order=12, least=13, count_floor=0):
    weight, sigma, half_mass = coefficients(least, order, exponent)
    mass = 2 * half_mass
    gap = mass - weight
    if gap <= 0:
        raise ValueError(f"Expected a positive Euler gap at exponent {exponent}")
    least_count = max(4, count_floor, sigma // gap + 1)
    if least == 13 and order == 13 and exponent == 13:
        if least_count != 180:
            raise ValueError("Unexpected order-thirteen minimum length product")
        # The native mode below first checks 180 over its own entire interval.
        # The following product, 181, cannot have two factors at least two.
        least_count = 182
    upper = 2 * mass * least_count // (gap * least_count - sigma)
    pole, remainder = divmod(mass, gap)
    primes = primes_through(upper)
    if not remainder and pole > least and pole in primes:
        raise ValueError(f"Exact prime pole at exponent {exponent}: {pole}")

    anchor = least**exponent
    cofactor = (2**order) * anchor
    with_corner = corner or order >= 13 or least > 13
    for prime in primes:
        if prime <= max(least, pole):
            continue
        if prime <= max(order, exponent) + 1:
            raise ValueError(f"The last-prime divisor condition is missing at {exponent}, {prime}")
        corner_limits = (2**32 - 1, 2**32 - 1)
        count_gap = prime * gap - 2 * mass
        if count_gap > 0:
            max_count = prime * sigma // count_gap
            if max_count < least_count:
                row = (prime, 0, 0, least_count, 0)
                yield (*row, *corner_limits) if with_corner else row
                continue
            max_b = max_c = max_count // 2 - 1
        else:
            coarse = coarse_rectangle(cofactor, weight, sigma, half_mass, prime)
            max_b, max_c = coarse[:2]
            max_count = (max_b+1) * (max_c+1)
        # The native discrete-defect cutoff handles this rectangle directly,
        # without generating one affine bound for every second exponent.
        native_corner = (least >= 17 and prime > max(order, exponent)+1 and
                         max(max_b, max_c)+1 < prime)
        if order >= 13 and squeeze and max_b >= 2048 and not native_corner:
            bounded, near_b, far_c = far_rectangle(cofactor, weight, sigma, mass, prime, max_b)
            max_b = min(max_b, bounded)
            max_c = min(max_c, max_b+ilog(prime, 2*(weight*(max_b+1)+sigma))+2)
            max_count = min(max_count, (max_b+1)*(max_c+1))
            corner_limits = (near_b, far_c)
        if least == 13 and order == 12 and squeeze and max_count > 128 and anchor >= 288:
            if count_gap > 0:
                coarse = coarse_rectangle(cofactor, weight, sigma, half_mass, prime)
            tighter = squeeze_numbers(anchor, weight, sigma, prime, *coarse)
            if tighter is not None:
                _, short, cap, quick = tighter
                max_b, max_c = min(cap, max_b), min(cap, max_c)
                max_count = min(max_count, (max_b+1)*(max_c+1))
                corner_limits = (max(short, quick), short)
        if max(max_b, max_c) >= 2**32 - 1 or max_count >= 2**64:
            raise ValueError(f"The native integer caps are exceeded at {exponent}, {prime}")
        row = (prime, max_b, max_c, least_count, max_count)
        yield (*row, *corner_limits) if with_corner else row


def replay(exponent, binary, workers, squeeze, corner, *, order=12, least=13, count_floor=0):
    rows = windows(exponent, squeeze, corner, order=order, least=least, count_floor=count_floor)
    payload = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    if least > 13:
        args = ["--dyadic-near", str(order), str(least), str(exponent), str(count_floor)]
    elif order >= 14:
        args = ["--least-thirteen-near", str(order), str(exponent)]
    elif order == 13:
        args = ["--order-thirteen-near", str(exponent)]
    else:
        mode = "--thirteen-near-corner" if corner else "--thirteen-near"
        args = [mode, str(exponent)]
    subprocess.run([str(binary), *args, str(workers)],
                   input=payload, text=True, check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("first", type=int)
    cli.add_argument("last", type=int)
    cli.add_argument("--workers", type=int, default=1)
    cli.add_argument("--order", type=int, default=12)
    cli.add_argument("--least", type=int, default=13)
    cli.add_argument("--count-floor", type=int, default=0,
                     help="first length product in the outer window; smaller products are checked separately")
    squeeze = cli.add_mutually_exclusive_group()
    squeeze.add_argument("--baseline", action="store_true", help="use only the original exponent and count bounds")
    squeeze.add_argument("--corner", action="store_true", help="also apply the checked short-power corner bound")
    args = cli.parse_args()
    if args.least < 13 or args.order < 1 or not 0 <= args.count_floor < 2**32-1:
        cli.error("need an odd prime at least 13, positive order, and an unsigned count floor")
    if args.least == 13 and (not 12 <= args.order <= 25 or args.count_floor):
        cli.error("least-prime-13 replay uses the known order 12–25 windows, including its fixed count split")
    end = (1339 if args.order == 12 else 13) if args.least == 13 else 2**32-2
    if not args.binary.is_file() or not 1 <= args.first <= args.last <= end or not 1 <= args.workers <= 30:
        cli.error(f"need a compiled verifier, exponents 1–{end} and 1–30 workers")
    if (args.order,args.least) != (12,13) and args.corner:
        cli.error("the short-power corner bound only applies at order 12")
    for exponent in range(args.first, args.last + 1):
        replay(exponent, args.binary.resolve(), args.workers, not args.baseline, args.corner,
               order=args.order, least=args.least, count_floor=args.count_floor)
