"""Check coverage across the ordinary and checkpointed A245212 receipts.

Example: python3 dyadic_frontier_receipts_245212.py 53 8000 \
  --ordinary least53-order53-frontier-245212.log least53-order54-plus-245212.log \
  --last-low least53-last-low-floor8000-245212.log \
  --earlier-low least53-last-low-245212.log

This reconciles independently generated exact replay receipts; it does not
rerun their mathematical or numerical checks.
"""

import argparse
from pathlib import Path
import re

from dyadic_near_checkpoint_245212 import geometry
from dyadic_prime_frontier_replay_245212 import cap


PARTIAL = re.compile(r"^(?:Reused )?partial order=(\d+) least=(\d+) a=(\d+) floor=(\d+) "
                     r"middle=(\d+)\.\.(\d+) full_near=(\d+)\.\.(\d+) below_floor=not_checked ")


def lines(path):
    data = path.read_text().splitlines()
    if any(re.search(r"equalities=[1-9]|Traceback|Aborted|OverflowError", line) for line in data):
        raise ValueError(f"Unsuccessful receipt in {path.name}")
    return data


def ordinary(least, paths):
    want = {(order, exponent, side) for order in range(least, 2*least)
            for exponent in range(1, cap(least, order)+1) for side in ("high", "near")}
    isolated = (least, cap(least, least), "near")
    want.remove(isolated)
    found = set()
    for path in paths:
        current = None
        for line in lines(path):
            header = re.fullmatch(rf"Least {least}, order (\d+): exponents 1–(\d+)", line)
            if header:
                current, last = map(int, header.groups())
                if not least <= current < 2*least or cap(least, current) != last:
                    raise ValueError(f"Wrong prefix limits: {line}")
            row = re.match(r"^a=(\d+) (high|near)=.* equalities=0$", line)
            if row:
                key = (current, int(row[1]), row[2])
                if key not in want or key in found:
                    raise ValueError(f"Unexpected or repeated ordinary prefix: {key}")
                found.add(key)
    if found != want:
        raise ValueError(f"Missing ordinary prefixes: {sorted(want-found)[:5]}")
    return len([key for key in found if key[2] == "high"])


def partials(data, least, floor):
    _, low, high = geometry(least, least, least, floor)
    ranges = []
    for line in data:
        match = PARTIAL.match(line)
        if not match:
            continue
        order, p, exponent, requested, first, last, full_lo, full_hi = map(int, match.groups())
        if (order, p, exponent, requested, full_lo, full_hi) != (least, least, least, floor, low, high):
            raise ValueError(f"Unexpected exact range: {line}")
        if not line.endswith(" equalities=0") or not low <= first <= last <= high:
            raise ValueError(f"Uncertified range: {line}")
        ranges.append((first, last))
    return ranges


def isolated(least, floor, path, earlier):
    first_product, low, high = geometry(least, least, least, floor)
    data = lines(path)
    tag = f"order={least} least={least} a={least}"
    fixed = [int(m[1]) for line in data if (m := re.fullmatch(
        rf"(?:Analytic |Reused )?{tag} count=(\d+) .* equalities=0", line))]
    if fixed != list(range(first_product, floor)):
        raise ValueError("The fixed-count receipts do not cover every product in order")
    reused = next((m for line in data if (m := re.fullmatch(
        r"Reused (\d+) lower-floor receipts for middle primes (\d+)\.\.(\d+)", line))), None)
    ranges = []
    if reused:
        if earlier is None:
            raise ValueError("Supply the earlier lower-floor receipts that were reused")
        count, first, last = map(int, reused.groups())
        old = lines(earlier)
        match = next((m for line in old if (m := PARTIAL.match(line))), None)
        if match is None or not int(match[4]) < floor:
            raise ValueError("The earlier receipts must come from a strictly lower floor")
        ranges = partials(old, least, int(match[4]))[:count]
        if not ranges or len(ranges) != count or first != low or min(high, ranges[-1][1]) != last:
            raise ValueError("The earlier ranges don't match the reported reusable prefix")
    ranges += partials(data, least, floor)
    next_prime = low
    for first, last in ranges:
        if first != next_prime:
            raise ValueError(f"Expected prime interval starting at {next_prime}, got {first}")
        next_prime = last+1
    if min(next_prime, high+1) != high+1:
        raise ValueError(f"Isolated receipts stop at {next_prime-1}, expected {high}")
    complete = rf"Complete low side for {tag}: {len(fixed)+len(ranges)} receipts \(\d+ reused\), zero equalities"
    if not any(re.fullmatch(complete, line) for line in data):
        raise ValueError("The isolated replay did not record completion")
    return len(fixed), len(ranges)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("least", type=int)
    cli.add_argument("floor", type=int)
    cli.add_argument("--ordinary", type=Path, nargs="+", required=True)
    cli.add_argument("--last-low", type=Path, required=True)
    cli.add_argument("--earlier-low", type=Path)
    args = cli.parse_args()
    high = ordinary(args.least, args.ordinary)
    fixed, ranges = isolated(args.least, args.floor, args.last_low, args.earlier_low)
    print(f"Least {args.least}: complete {high} upper and {high} lower prefixes; "
          f"{fixed} fixed products and {ranges} middle-prime intervals in the isolated prefix")


if __name__ == "__main__":
    main()
