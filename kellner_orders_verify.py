#!/usr/bin/env python3
"""Build a verified count/maximum table for the first K Bernoulli derivative orders.

Compile kellner_order_lists.cpp first. Use:
python3 kellner_orders_verify.py /path/to/binary 1536 2000000 --table orders.tsv

The finite native scan covers t below the square of the root cutoff. Exact
prime-count blocks continue from that cutoff to the published analytic range.
"""

import argparse
from pathlib import Path
import subprocess

from kellner_derivatives import END, cover, primes_through


def summarize(binary, order, root):
    counts = [0] * (order + 1)
    largest = [0] * (order + 1)
    last_t = 0
    with subprocess.Popen([str(binary), str(order), str(root)], text=True, stdout=subprocess.PIPE) as scan:
        for line in scan.stdout:
            t, threshold = map(int, line.split())
            if not (last_t < t < root**2 and 1 <= threshold <= order):
                raise ValueError("Unexpected row from the exact threshold scanner")
            counts[threshold] += 1
            largest[threshold] = t
            last_t = t
        if scan.wait() != 0:
            raise ValueError("The exact finite threshold scan did not complete")

    from_lower_orders = largest_t = 0
    rows = []
    for k in range(1, order + 1):
        from_lower_orders += counts[k]
        largest_t = max(largest_t, largest[k])
        rows.append((k, from_lower_orders + k - 1, largest_t + k - 1))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("order", type=int)
    parser.add_argument("root", type=int)
    parser.add_argument("--table", type=Path, required=True)
    args = parser.parse_args()
    # Dusart's large-range surplus is >(5/48)*END/16². It must exceed k+5.
    if not (1 <= args.order and (args.order + 5) * 48 * 16**2 < 5 * END):
        parser.error("The chosen order is outside this version of the analytic bound")
    if not (2 <= args.root < END and args.order <= 4*args.root + 9):
        parser.error("The root cutoff must be below the analytic range and make (m+3)^2 exceed t+k-1")

    primes = primes_through(END + END // 8)
    blocks = cover(primes, start=args.root, end=END, order=args.order)
    print(f"{len(blocks)} intermediate blocks: {blocks[0]} .. {blocks[-1]}", flush=True)
    rows = summarize(args.binary.resolve(), args.order, args.root)
    with args.table.open("x") as table:
        table.write("order\tcount\tlargest_degree\n")
        table.writelines(f"{k}\t{count}\t{last}\n" for k, count, last in rows)
    print(f"Order {rows[-1][0]}: {rows[-1][1]} integral degrees, last {rows[-1][2]}")


if __name__ == "__main__":
    main()
