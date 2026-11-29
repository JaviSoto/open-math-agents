"""Check the exceptional and extremal rank rows against HHO and exact Bernoullis.

Usage: uv run --with python-flint python bacher_rank_examples.py TABLE HHO_ARCHIVE
"""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path

from flint import fmpq, fmpz

from missing_squareclasses import primary


def recorded(path):
    data = {}
    for line in path.read_text().splitlines():
        if not line.startswith("example "):
            continue
        tag, p, rank, h, recurring, j, indices, *ks = line.split()
        if (tag, rank, recurring, indices) != ("example", "rank", "recurring", "indices"):
            raise ValueError(line)
        data[int(p)] = int(h), int(j), tuple(map(int, ks))
    if len(data) != 8:
        raise ValueError("expected six sporadic and two extremal primes")
    return data


def source_rows(targets, archive):
    # Only eight named rows are needed: do not parse 105 million irrelevant rows.
    found, tail = {}, b""
    names = {p: b"\n"+str(p).encode()+b" " for p in targets}
    for chunk in primary(archive):
        text = tail + chunk
        end = text.rfind(b"\n")
        if end < 0:
            tail = text
            continue
        complete = b"\n"+text[:end]+b"\n"
        tail = text[end+1:]
        for p, name in names.items():
            i = complete.find(name)
            if i < 0:
                continue
            row = complete[i+1:complete.index(b"\n", i+1)]
            if p in found:
                raise ValueError(f"duplicate HHO row for {p}")
            found[p] = tuple(map(int, row.split()[1:]))
    if tail or found.keys() != targets.keys():
        raise ValueError("incomplete source")
    return found


def verify(table, archive):
    data = recorded(table)
    source = source_rows(data, archive)
    # For these eight rows all primes q|g other than p are regular or
    # have at most 2836 indices. Recompute them independently of the survey.
    numerators = {}
    for p, (least, recurring, indices) in data.items():
        if not fmpz(p).is_prime() or source[p] != indices or len(indices) != 1:
            raise ValueError(f"incomplete irregular row for {p}")
        k, = indices
        g = gcd(p-1, k-1)
        factors = fmpz(g).factor()
        b = 1 + sum(e for _, e in factors)
        old = []
        for q0, _ in factors:
            q = int(q0)
            if q not in numerators:
                numerators[q] = {i for i in range(2,q-1,2) if fmpq.bernoulli(i).p % q == 0}
            if numerators[q]:
                old.append(q)
        actual_sporadic = (1+p*g) % (p-1) == k and all(
            (1+p*g) % (q-1) not in numerators[q] for q in old)
        # Verify one actual prime in the cofactor class whose congruences
        # exclude all old primes. Dirichlet supplies the rest on that class.
        step = (p-1)//g
        seed = (k-1)//g
        for j in range(2000):
            s = seed+j*step
            if fmpz(s).is_prime() and s not in {p,*[int(q) for q,_ in factors]} and all(
                    gcd(s,q-1)==1 and (1+p*g*s) % (q-1) not in numerators[q] for q in old):
                break
        else:
            raise ValueError(f"no prime cofactor class at {p}")
        if (least,recurring) != (b+(not actual_sporadic), b+1):
            raise ValueError(f"rank mismatch at {p}")
        print(f"{p}: forced {g}, variable prime class witnessed by {s}"
              + (f", sole lower-rank N={1+p*g}" if actual_sporadic else ""))
    n = 21174
    if gcd(n-1, int((fmpq.bernoulli(n)/n).p)) != 683:
        raise ValueError("first sporadic quotient check failed")
    print("checked eight complete HHO rows and Q(21174)=683 directly")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    verify(args.table, args.archive)
