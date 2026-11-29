"""Resume A262136's prime-moment search, with one exact receipt per exponent.

python3 alternating_progression_power_262136.py 64 --binary ./alt-progression \
    --sha256 BINARY_SHA256 --db /path/to/receipts.sqlite --workers 8

Use --max-new 3 for a bounded batch, or --max-new 0 to verify stored coverage.
Exit 0 means every exponent was checked, 1 an exact equality, 2 an error, and
3 incomplete coverage. Ctrl-C/SIGTERM stops the native workers; completed
rows stay committed. The native binary must include both optional patches.
"""

import argparse
import asyncio
from contextlib import closing
from hashlib import file_digest
from pathlib import Path
import re
import signal
import sqlite3
import sys


LABELS = ("parameters", "blocks", "equal residues", "equal sums")


def checked_binary(path, expected):
    with path.open("rb") as stream:
        actual = file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"Binary SHA-256 mismatch: expected {expected}, found {actual}")


def counts(height, power, report):
    lines = report.splitlines()
    pattern = f"N={height} power={power}" + "".join(f" {s}=([0-9,]+)" for s in LABELS)
    match = re.fullmatch(pattern, lines[0]) if lines else None
    if not match:
        raise ValueError(f"Wrong or missing native summary for N={height}, power={power}")
    numbers = tuple(int(word.replace(",", "")) for word in match.groups())
    if tuple(f"{n:,}" for n in numbers) != match.groups() or numbers[3] > numbers[2]:
        raise ValueError(f"Invalid native counts at power {power}")
    if len(lines) != 1+numbers[3]:
        raise ValueError(f"Wrong number of equality records at power {power}")
    return numbers


class EqualityFound(Exception):
    """The native verifier reported an exact equality."""


async def run(args, db):
    # Check even on a read-only replay: an absent/wrong binary must not be
    # silently accepted because the database happens to contain every row.
    checked_binary(args.binary, args.sha256)
    db.execute("""CREATE TABLE IF NOT EXISTS prime_power_rows (
        sha TEXT NOT NULL, n INTEGER NOT NULL, power INTEGER NOT NULL, report TEXT NOT NULL,
        PRIMARY KEY (sha, n, power))""")
    key = (args.sha256, args.height)

    def receipts():
        rows = {}
        for power, report in db.execute(
            "SELECT power,report FROM prime_power_rows WHERE sha=? AND n=?", key
        ):
            if not 1 <= power < args.height:
                raise ValueError(f"Invalid saved power: {power}")
            rows[power] = counts(args.height, power, report)
            if rows[power][3]:
                raise EqualityFound(report)
        return rows

    before = receipts()
    missing = [m for m in range(1, args.height) if m not in before]
    pending = iter(missing[:args.max_new])

    async def worker():
        for power in pending:
            checked_binary(args.binary, args.sha256)
            proc = await asyncio.create_subprocess_exec(
                str(args.binary), str(args.height), "--prime-moment-prune", "--power",
                str(power), stdout=asyncio.subprocess.PIPE,
            )
            try:
                output, _ = await proc.communicate()
            finally:
                if proc.returncode is None:
                    try:
                        proc.kill()
                    except ProcessLookupError:
                        pass  # Completed between checking returncode and kill.
                    await proc.communicate()
            checked_binary(args.binary, args.sha256)
            report = output.decode("ascii")
            if proc.returncode not in (0, 1):
                raise ValueError(f"Native verifier failed at power {power}: exit {proc.returncode}")
            row = counts(args.height, power, report)
            if proc.returncode != bool(row[3]):
                raise ValueError(f"Native exit disagrees with equality count at power {power}")
            with db:
                db.execute("INSERT OR IGNORE INTO prime_power_rows VALUES (?,?,?,?)",
                           (*key, power, report))
                stored, = db.execute(
                    "SELECT report FROM prime_power_rows WHERE sha=? AND n=? AND power=?",
                    (*key, power),
                ).fetchone()
                if stored != report:
                    raise ValueError(f"Conflicting receipts for power {power}")
            if row[3]:
                raise EqualityFound(report)

    jobs = [asyncio.create_task(worker()) for _ in range(min(args.workers, len(missing)))]
    try:
        await asyncio.gather(*jobs)
    finally:
        for job in jobs:
            job.cancel()
        await asyncio.gather(*jobs, return_exceptions=True)
    rows = receipts()
    print(f"Coverage: {len(rows)}/{args.height-1} powers; {len(before)} previously stored",
          file=sys.stderr)
    if len(rows) != args.height-1:
        return 3
    print(f"N={args.height}" + "".join(
        f" {label}={sum(row[i] for row in rows.values()):,}" for i, label in enumerate(LABELS)
    ))
    return 0


async def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--db", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--max-new", type=int)
    args = parser.parse_args()
    if not (2 <= args.height and args.height**3 < 2**61-1 and args.workers >= 1):
        parser.error("Invalid height or worker count")
    if args.max_new is not None and args.max_new < 0:
        parser.error("--max-new must be nonnegative")
    if not re.fullmatch("[0-9a-f]{64}", args.sha256):
        parser.error("--sha256 must be a lowercase SHA-256 hex digest")
    args.binary = args.binary.resolve(strict=True)
    asyncio.get_running_loop().add_signal_handler(signal.SIGTERM, asyncio.current_task().cancel)
    with closing(sqlite3.connect(args.db, timeout=30)) as db:
        return await run(args, db)


if __name__ == "__main__":
    try:
        sys.exit(asyncio.run(main()))
    except EqualityFound as exc:
        print(exc, end="")
        sys.exit(1)
    except (OSError, ValueError, sqlite3.Error) as exc:
        print(exc, file=sys.stderr)
        sys.exit(2)
    except (KeyboardInterrupt, asyncio.CancelledError):
        sys.exit(130)
