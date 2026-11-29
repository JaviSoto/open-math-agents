"""Replay all rank-three prefixes for a fixed least odd prime s and v2 >= s.

The integer cap is DyadicPrimeFrontier245212.exponent_cap. The native high
and low replay checks each prefix, and the low mode independently verifies
every admissible product below a requested count floor. Use --skip-last-low
to process the single hardest prefix in a separate run of the low verifier;
the summary then explicitly says that the family is incomplete.
"""

import argparse
from pathlib import Path
import subprocess

from kellner_derivatives import primes_through
from thirteen_near_replay_245212 import replay


def cap(least: int, order: int) -> int:
    denominator = (least-1) * (order+1-least)
    return max(0, (order*least-1) // denominator - 1)


def check(binary: Path, least: int, workers: int, last_count_floor: int,
          skip_last_low: bool, first_order: int | None = None) -> None:
    high_rows = low_rows = 0
    start = least if first_order is None else first_order
    for order in range(start, 2*least):
        end = cap(least, order)
        if not end:
            continue
        print(f"Least {least}, order {order}: exponents 1–{end}", flush=True)
        subprocess.run([str(binary), "--dyadic-high", str(order), str(least),
                        "1", str(end), str(workers)], check=True)
        high_rows += end
        for exponent in range(1, end+1):
            last_low = order == least and exponent == end
            if last_low and skip_last_low:
                continue
            replay(exponent, binary, workers, squeeze=True, corner=False,
                   order=order, least=least, count_floor=last_count_floor if last_low else 0)
            low_rows += 1
    left = " (isolated low row still pending)" if skip_last_low and start == least else ""
    partial = f" from order {start}" if start != least else ""
    print(f"Least {least}{partial}: checked {high_rows} high and {low_rows} low prefixes{left}", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("least", type=int)
    cli.add_argument("--workers", type=int, default=2)
    cli.add_argument("--first-order", type=int, help="resume at this dyadic order; lower orders are not included")
    hard_row = cli.add_mutually_exclusive_group()
    hard_row.add_argument("--last-count-floor", type=int, default=0)
    hard_row.add_argument("--skip-last-low", action="store_true")
    args = cli.parse_args()
    if args.least < 17 or args.least not in primes_through(args.least):
        cli.error("Choose an odd prime of at least 17")
    if args.first_order is not None and not args.least <= args.first_order < 2*args.least:
        cli.error("The first order must be within the covered range")
    if not 1 <= args.workers <= 30 or not 0 <= args.last_count_floor < 2**32-1:
        cli.error("Expected 1–30 workers and an unsigned count floor")
    check(args.binary.resolve(), args.least, args.workers,
          args.last_count_floor, args.skip_last_low, args.first_order)
