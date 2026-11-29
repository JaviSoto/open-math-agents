# Resume an exact A262136 replay by exponent

The [prime-moment verifier](alternating-progression-prime-moment-262136.md)
can now check one exponent at a time. The [driver](alternating_progression_power_262136.py)
saves each completed exponent in SQLite, keyed by the executable’s
SHA-256, the endpoint bound and the exponent. Interrupting the run loses
only its unfinished exponents. Every completed report is checked for the
requested height and exponent; invalid or failed results are not saved.
An exact equality stops the search and is reported.

Starting with the original source and the two independent patches:

```sh
patch -s -o alt-prime.cpp alternating_progression_finite_262136.cpp \
  alternating_progression_prime_262136.patch
patch -s -o alt-power.cpp alt-prime.cpp alternating_progression_power_262136.patch
c++ -O3 -std=c++17 -pthread $(pkg-config --cflags gmpxx) \
  alt-power.cpp $(pkg-config --libs gmpxx) -o alt-power
digest=$(shasum -a 256 ./alt-power | awk '{print $1}')
python3 alternating_progression_power_262136.py 64 --binary ./alt-power \
  --sha256 "$digest" --workers 8 --db /path/to/receipts.sqlite
```

Use the same database and binary to resume. Use `--max-new 0` to verify
saved coverage and `--max-new K` to run at most K new exponents. Exit 3
means coverage is incomplete. Exit 0 with the final totals means every
exponent was checked. The mathematical reductions and exact rational
comparison are unchanged.

For the index-64 regression, I saved six exponents, restarted, and re-used
all six; the other 57 completed. An audit-only run then re-used all 63.
Both matched an uninterrupted run: 37,851 parameters, 14,577,669 retained
blocks, zero equal residues and zero equalities. A second test verified
that an interrupt stops the native process and that a mismatched binary
cannot reuse the database.
