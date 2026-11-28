"""Replay the missing irregular half-sum digits and verify both power-sum screens.

Inputs: the compiled irregular_half_digits program and a four-column file from
missing_squareclasses.py. Default two workers; --workers sets parallelism.
Each row is evaluated once. The check reports all hits for both screens even
when the input flags are both zero. A hit requires a separate full power-sum
check. Output rows can be retained with --output.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from hashlib import sha256
from pathlib import Path
import subprocess


def check(binary, rows):
    process = subprocess.run([binary], input="".join("%d %d %d %d\n" % r for r in rows),
                             text=True, capture_output=True, check=True)
    output = [tuple(map(int, line.split())) for line in process.stdout.splitlines()]
    if [r[:4] for r in output] != rows or any(len(r) != 6 for r in output):
        raise ValueError("arithmetic output does not match the ordered input rows")
    if any(not (0 <= s < p and 0 <= t < p) for p, k, c, h, s, t in output):
        raise ValueError("arithmetic output outside prime field")
    return output


def controls(binary):
    small = [(37, 32), (59, 44), (379, 174), (6263, 3286)]
    table = {
        (639169, 135232): (268568, 423245),
        (639169, 319596): (6379, 270706),
        (63910069, 43238038): (50915684, 24605585),
    }
    for p, k in small:
        values = []
        for e in (k-1, k+p-2):
            residue = sum(pow(x, e, p*p) for x in range(1, (p+1)//2)) % (p*p)
            if residue % p:
                raise ValueError("bad irregular control index")
            values.append(residue//p)
        table[p,k] = tuple(values)
    rows = [(p,k,1,1) for p,k in table]
    for p,k,_,_,s,t in check(binary, rows):
        if (s,t) != table[p,k]:
            raise ValueError(f"control digits disagree at {p}, {k}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("rows", type=Path)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not 1 <= args.workers <= 12:
        parser.error("--workers must be between 1 and 12")
    raw_rows = args.rows.read_bytes()
    rows = [tuple(map(int,l.split())) for l in raw_rows.splitlines()]
    if any(len(r) != 4 for r in rows) or sorted({r[:2] for r in rows}) != [r[:2] for r in rows]:
        raise ValueError("input pairs must be in strictly increasing order")
    binary = args.binary.resolve()
    controls(binary)
    digest = sha256()
    hits13, hits16 = [], []
    checked = 0
    blocks = [rows[i:i+12] for i in range(0, len(rows), 12)]
    with (args.output.open('wb') if args.output else nullcontext(None)) as out, \
            ThreadPoolExecutor(max_workers=args.workers) as executor:
        for block in executor.map(lambda group: check(binary, group), blocks):
            for p,k,c,h,s,t in block:
                line = f"{p} {k} {c} {h} {s} {t}\n".encode("ascii")
                digest.update(line)
                if out is not None:
                    out.write(line)
                if (s+(k+3)*(t-s)) % p == 0:
                    hits13.append((p,k,c,h,s,t))
                if (2*s+(2*k+1)*(t-s)) % p == 0:
                    hits16.append((p,k,c,h,s,t))
            checked += len(block)
            if checked % 1200 == 0:
                print(f"{checked}/{len(rows)}", flush=True)
    print(f"verified={checked} input_sha256={sha256(raw_rows).hexdigest()} digits_sha256={digest.hexdigest()}")
    print("C13", hits13, "C16", hits16)


if __name__ == "__main__":
    main()
