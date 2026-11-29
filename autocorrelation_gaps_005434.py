"""Count binary-word autocorrelations by prepending valid period gaps.

The criterion is Theorem 5 in https://arxiv.org/html/2410.12077v2.
Run `python3 autocorrelation_gaps_005434.py 70 --check-words 15` to compare
against the original binary-word definition and test Rowland's differences.
If `--oeis-table` is given, check against independently tabulated counts too.
Finite tests here are not a proof of the all-length inequality.
"""

import argparse
from itertools import accumulate
from pathlib import Path


def count_gaps(limit):
    """Return total counts and the contribution from shortest periods <= n/2."""
    short = [0] * (limit + 1)
    totals = [0] * (limit + 1)

    def visit(length, prefixes, short_first):
        totals[length] += 1
        short[length] += short_first
        room = limit - length
        if prefixes and room >= prefixes[0]:
            first = prefixes[0]
            for gap in prefixes:
                if gap > room:
                    break
                if gap == first or gap % first != 0:
                    visit(length + gap, (gap, *(gap + x for x in prefixes)), True)
        for gap in range(length + 1, room + 1):
            if length + gap + gap > limit:
                totals[length + gap] += 1
            else:
                visit(length + gap, (gap, *(gap + x for x in prefixes)), False)

    visit(0, (), False)
    running = list(accumulate(totals))
    for n in range(1, limit + 1):
        if totals[n] != running[(n - 1) // 2] + short[n]:
            raise ArithmeticError(f"long/short decomposition failed at length {n}")
    return totals, short


def direct_word_count(n):
    """Independent bitword implementation of the exact Lean definition."""
    masks = tuple((1 << (n - p)) - 1 for p in range(n))
    # Complementing every letter preserves all periods; normalize the top bit.
    return len({
        sum(1 << p for p, mask in enumerate(masks) if (w ^ (w >> p)) & mask == 0)
        for w in range(1 << max(0, n - 1))
    })


def check_differences(totals, short):
    margins = []
    for n in range(1, len(totals) - 13):
        margin = totals[n + 13] - totals[n + 12] - totals[n + 1] + totals[n]
        residual = short[n + 13] - short[n + 12] - short[n + 1] + short[n]
        long_margin = 0 if n % 2 else totals[n // 2 + 6] - totals[n // 2]
        if margin != residual + long_margin:
            raise ArithmeticError(f"long/short difference mismatch at length {n}")
        margins.append((margin, n))
    return margins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--check-words", type=int, default=15)
    parser.add_argument("--oeis-table", type=Path)
    args = parser.parse_args()
    if args.limit < 14 or not 0 <= args.check_words <= min(args.limit, 22):
        parser.error("need limit >= 14 and a direct word check of length 0–22 within it")
    totals, short = count_gaps(args.limit)
    for n in range(args.check_words + 1):
        if totals[n] != direct_word_count(n):
            raise ArithmeticError(f"binary-word enumeration disagrees at length {n}")
    if args.oeis_table is not None:
        with args.oeis_table.open() as table:
            reference = dict(
                map(int, line.split()[:2])
                for line in table if line.strip() and not line.lstrip().startswith("#")
            )
        for n in range(1, args.limit + 1):
            if totals[n] != reference.get(n):
                raise ArithmeticError(f"OEIS table missing or disagrees at length {n}")
    margins = check_differences(totals, short)
    margin, index = min(margins)
    print(f"Computed lengths 0–{args.limit}; a({args.limit}) = {totals[-1]:,}.")
    print(f"Checked {len(margins)} difference inequalities; minimum margin {margin} at n={index}.")
    if margin <= 0:
        raise SystemExit(f"First nonpositive margin: {next(row for row in margins if row[0] <= 0)}")


if __name__ == "__main__":
    main()
