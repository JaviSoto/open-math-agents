"""Resume an exact A245212 low-side replay without rerunning checked chunks.

Run with seven_far_245212.cpp built as a native executable:
  python3 dyadic_near_checkpoint_245212.py ./rank-three-replay receipts.sqlite \
    25 23 2 --count-floor 9 --workers 4

Reuse the same receipt database after interruption. Each receipt is keyed by
the executable, exact command and generated input. The driver independently
checks all fixed products below the floor and requires the prime subranges
to cover the full interval reported by the native verifier.
Use --fixed-workers to parallelize the independent analytic product checks.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import closing
from functools import partial
from hashlib import file_digest, sha256
import json
from pathlib import Path
import sqlite3
import subprocess

from fixed_least_batch_245212 import coefficients
from fixed_count_projective_245212 import DEFAULT_WIDTH, certify_projected
from thirteen_near_replay_245212 import windows


def geometry(order, least, exponent, count_floor):
    weight, sigma, half_mass = coefficients(least, order, exponent)
    mass = 2*half_mass
    gap = mass-weight
    if gap <= 0:
        raise ValueError("Expected a positive Euler gap at this prefix")
    first_product = max(4, sigma//gap+1)
    count = max(first_product, count_floor)
    return first_product, max(least+1, mass//gap+1), 2*mass*count//(gap*count-sigma)


def segments(low, high, largest):
    first = low
    while first <= high:
        width = min(largest, max(128, (first-low)//8))
        last = min(high, first+width-1)
        yield first, last
        first = last+1


def receipt_key(binary_hash, args, payload):
    signature = [binary_hash, args, sha256(payload).hexdigest()]
    return sha256(json.dumps(signature).encode()).hexdigest()


def check_report(report, expected):
    if not report.startswith(expected) or not report.endswith(" equalities=0") or "\n" in report:
        raise ValueError(f"Verifier did not certify {expected.strip()}: {report}")


def obtain(db, binary, binary_hash, args, payload, expected):
    key = receipt_key(binary_hash, args, payload)
    old = db.execute("SELECT output FROM replay_receipts WHERE digest=?", (key,)).fetchone()
    if old is None:
        report = subprocess.run([str(binary), *map(str, args)], input=payload,
                                stdout=subprocess.PIPE, check=True).stdout.decode().strip()
    else:
        report = old[0]
    check_report(report, expected)
    if old is None:
        with db:
            db.execute("INSERT OR IGNORE INTO replay_receipts VALUES (?, ?)", (key, report))
    print(("Reused " if old is not None else "") + report, flush=True)
    return old is not None


def partial_inputs(order, least, exponent, floor, low, high, chunk):
    rows = iter(windows(exponent, corner=True, order=order, least=least, count_floor=floor))
    row = next(rows, None)
    while row is not None and row[0] < low:
        row = next(rows, None)
    for first, last in segments(low, high, chunk):
        lines = []
        while row is not None and row[0] <= last:
            if row[0] < first:
                raise ValueError(f"Unexpected prime {row[0]} before the chunk {first}..{last}")
            lines.append(" ".join(map(str, row)) + "\n")
            row = next(rows, None)
        yield first, last, "".join(lines).encode()
    if row is not None:
        raise ValueError(f"Unexpected prime {row[0]} above the full interval {low}..{high}")


def partial_request(order, least, exponent, floor, first, last, low, high, workers):
    args = ["--dyadic-near-range", order, least, exponent, floor, first, last, workers]
    expected = (f"partial order={order} least={least} a={exponent} floor={floor} "
                f"middle={first}..{last} full_near={low}..{high} below_floor=not_checked ")
    return args, expected


def covered_prefix(db, binary_hash, order, least, exponent, old_floor, workers, chunk, high):
    # A lower count floor covered a superset at every prime. Trust only the
    # contiguous prefix with exact matches for native command and input.
    _, low, old_high = geometry(order, least, exponent, old_floor)
    checked = 0
    next_prime = low
    for first, last, payload in partial_inputs(order, least, exponent, old_floor, low, old_high, chunk):
        args, expected = partial_request(order, least, exponent, old_floor, first, last, low, old_high, workers)
        key = receipt_key(binary_hash, args, payload)
        saved = db.execute("SELECT output FROM replay_receipts WHERE digest=?", (key,)).fetchone()
        if saved is None:
            break
        check_report(saved[0], expected)
        checked += 1
        next_prime = last+1
        if next_prime > high:
            break
    return next_prime, checked


def fixed_proof(order, least, exponent, count):
    _, _, upper = geometry(order, least, exponent, count)
    if upper >= 2**20:
        # The exact rational interval often leaves a handful of integers
        # even when the coarse prime window would require a large sieve.
        # Native bases are uint32. When their cutoff would overflow, let
        # the bounded-memory Python sieve cover the wider integer interval.
        width = None if upper >= 2**32-1 else DEFAULT_WIDTH
        checked = certify_projected(order, least, exponent, count, max_width=width)
        if checked["status"] == "proved":
            return (f"Analytic order={order} least={least} a={exponent} count={count} "
                    f"middle_through={upper} orientations={len(checked['rows'])} equalities=0")
    return None


def fixed_native(db, binary, binary_hash, order, least, exponent, count, workers):
    prefix = f"order={order} least={least} a={exponent}"
    args = ["--fixed-count", order, least, exponent, count, workers]
    return obtain(db, binary, binary_hash, args, b"", f"{prefix} count={count} ")


def fixed_receipt(db, binary, binary_hash, order, least, exponent, count, workers):
    report = fixed_proof(order, least, exponent, count)
    if report is not None:
        print(report, flush=True)
        return False
    return fixed_native(db, binary, binary_hash, order, least, exponent, count, workers)


def fixed_receipts(db, binary, binary_hash, order, least, exponent, counts, workers, fixed_workers):
    if fixed_workers == 1 or not counts:
        return sum(fixed_receipt(db, binary, binary_hash, order, least, exponent, count, workers)
                   for count in counts)
    check = partial(fixed_proof, order, least, exponent)
    reused = 0
    with ProcessPoolExecutor(max_workers=fixed_workers) as pool:
        # Only the parent writes SQLite and receipts. Match the serial order
        # even when a different worker completes an inexpensive product first.
        for count, report in zip(counts, pool.map(check, counts, chunksize=32)):
            if report is not None:
                print(report, flush=True)
            else:
                reused += fixed_native(db, binary, binary_hash, order, least, exponent, count, workers)
    return reused


def replay(db, binary, order, least, exponent, floor, workers, chunk, reuse_floor=None, fixed_workers=1):
    first_product, low, high = geometry(order, least, exponent, floor)
    with binary.open("rb") as executable:
        binary_hash = file_digest(executable, "sha256").hexdigest()
    prefix = f"order={order} least={least} a={exponent}"
    counts = range(first_product, floor)
    checked = len(counts)
    reused = fixed_receipts(db, binary, binary_hash, order, least, exponent, counts, workers, fixed_workers)
    if low > high:
        # An empty prime interval has no legal partial request. Let the full
        # command verify it, including its usual fixed-count validation.
        command = [str(binary), "--dyadic-near", str(order), str(least), str(exponent), str(floor), str(workers)]
        subprocess.run(command, input=b"", check=True)
    else:
        start = low
        if reuse_floor is not None:
            start, prior = covered_prefix(db, binary_hash, order, least, exponent, reuse_floor, workers, chunk, high)
            if prior:
                print(f"Reused {prior} lower-floor receipts for middle primes {low}..{min(high,start-1)}", flush=True)
                checked += prior
                reused += prior
        if start <= high:
            for first, last, payload in partial_inputs(order, least, exponent, floor, start, high, chunk):
                args, expected = partial_request(order, least, exponent, floor, first, last, low, high, workers)
                reused += obtain(db, binary, binary_hash, args, payload, expected)
                checked += 1
    print(f"Complete low side for {prefix}: {checked} receipts ({reused} reused), zero equalities")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("state", type=Path)
    cli.add_argument("order", type=int)
    cli.add_argument("least", type=int)
    cli.add_argument("exponent", type=int)
    cli.add_argument("--count-floor", type=int, default=0)
    cli.add_argument("--workers", type=int, default=1)
    cli.add_argument("--fixed-workers", type=int, default=1,
                     help="processes for independent analytic fixed-count checks")
    cli.add_argument("--max-chunk", type=int, default=1_000_000)
    cli.add_argument("--reuse-floor", type=int,
                     help="reuse a contiguous prefix checked at this lower count floor with the same binary and chunk size")
    args = cli.parse_args()
    if (not args.binary.is_file() or not args.state.parent.is_dir()
        or not 1 <= args.order < 2**32-1 or not 1 <= args.exponent < 2**32-1
        or not 17 <= args.least < 2**32-1 or not 0 <= args.count_floor < 2**32-1
        or not 1 <= args.workers <= 30 or not 1 <= args.fixed_workers <= 30 or args.max_chunk < 1):
        cli.error("Expected a verifier, a state path in an existing directory, valid unsigned bounds and 1–30 workers")
    if args.reuse_floor is not None and not 0 <= args.reuse_floor < args.count_floor:
        cli.error("The reused count floor must be lower than the current count floor")
    with closing(sqlite3.connect(args.state, timeout=60)) as db:
        db.execute("CREATE TABLE IF NOT EXISTS replay_receipts (digest TEXT PRIMARY KEY, output TEXT NOT NULL)")
        replay(db, args.binary.resolve(), args.order, args.least, args.exponent,
               args.count_floor, args.workers, args.max_chunk, args.reuse_floor, args.fixed_workers)


if __name__ == "__main__":
    main()
