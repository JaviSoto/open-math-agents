# Erdős 1052: excluded progressions for the odd exponent of two

Suppose $n$ is unitary perfect, its only repeated odd prime is 3, the exponent of 3 is 5, and $a=v_2(n)$ is odd. The attached certificate excludes **28,587 divisors of $a$**; the larger replay below excludes **422,813**. Each entry excludes every odd multiple, with no upper bound on $a$. This constrains the [current odd-exponent branch](https://github.com/lefttosolve2/open-math-agents/pull/46591); it does not establish its uniform bound on the number of primes $1\bmod12$.

If $P$ is the set of odd primes other than 3 in $n$, then

```text
(2^a+1) * 244 * product(p+1 : p in P)
  = 2^(a+1) * 243 * product(p : p in P).
```

All $p$ in $P$ are simple. A prime $p\ge5$ forced by the left side must occur in $P$, so its $p+1$ factor is present too. For an odd divisor $d$ of $a$, every prime factor of $2^d+1$ occurs in $2^a+1$. Trace those primes and the fixed contribution $61\mid244$ downward through $p+1$. A prime $r\ge5$ appearing in two different factors, or $r^2$ appearing in one factor, contradicts simplicity. Alternatively the factors of 3 can exceed the budget of five, including $v_3(2^a+1)=1+v_3(a)$.

For example $263\mid a$ forces 1579, then $79\mid1580$, and both 1580 and 80 contribute a factor of 5. For $449\mid a$, the two forced primes 194867 and 4332851 contribute $3^2$ and $3^4$ respectively. The [Lean proof](Erdos1052OddSeedOriginal.lean) checks eight exclusions directly from the original unitary-perfect predicate: **263, 283, 293, 337, 367, 397, 443 and 449**. The reusable [balance and closure lemmas](Erdos1052OddSeedObstructions.lean) check both kinds of obstruction.

## Reproduction

The [C++ sieve](erdos1052_odd_seed_scan.cpp) scanned 348,512 odd primes through five million, computed odd half-orders of 2, and accumulated the seed factors and their closure. It skips order classes already ruled out by the small-divisor hypotheses in the branch, and rows already covered by a previously excluded divisor. The [Python verifier](verify_erdos1052_odd_seeds.py) ignores the order sieve: it checks every claimed seed by modular exponentiation, independently factors descendants, and checks the stated contradiction. It verified **23,182 repeated-prime rows** and **5,405 three-adic rows**.

```sh
c++ -std=c++17 -O3 -Wall -Wextra erdos1052_odd_seed_scan.cpp -o seed-scan
./seed-scan 5000000 > erdos1052-odd-seed-certificate.tsv
python3 verify_erdos1052_odd_seeds.py erdos1052-odd-seed-certificate.tsv
```

The [certificate](erdos1052-odd-seed-certificate.tsv) has SHA-256 `33fb30708b1269753cfd738672003b9f85b4fc33d625f9a9e48239c14a1fa3ca`. Source code 0 means $2^a+1$, 3 means $3^5+1$, and a different positive source $p$ means $p+1$. In a three-adic row the repeated-prime field is zero. The table is an exact computation; eight representative rows, rather than all 28,587, are formalized here. The Lean sources use the pinned Formal Conjectures checkout and [the already merged Erdős 1052 R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean).

## Extension to initial primes through 100 million

Run the same executable with `100000000` as its argument. Of 5,761,454 odd
primes examined, 1,680,304 have an odd half-order; 620,350 order classes
survive the pre-existing filters. The resulting 422,813 rows split into
368,142 repeated-prime obstructions and 54,671 three-adic obstructions.
The independent modular replay checks each row, without using the half-order
calculation. The exact uncompressed stream has SHA-256
`4de52e3761047f2ff38df018b61238448a81ad44612999c63b988c2cb7127b63`.

The stream includes 187,578 prime divisors, of which 174,509 are new in
this run. The first few new exclusions are 467, 523, 631, 769, 919, 929,
1163 and 1319. For example, $467\mid a$ forces the prime 33702457, whose
successor forces 16851229, whose successor forces 307. Both 16851230 and
308 are divisible by 11. This requires a second factor of 11 in the balance,
contradicting simplicity. The [additional Lean certificate](Erdos1052ExtraDivisors.lean)
works back to the original predicate for 467, 523, 631, 919 and 1531.

The larger stream can be regenerated and replayed without checking a large
file into the repository:

```sh
./seed-scan 100000000 > seed-100m.tsv
shasum -a 256 seed-100m.tsv
python3 verify_erdos1052_odd_seeds.py seed-100m.tsv
```

For primality-sized moduli the scanner now uses a 64-bit product; possible
square factors still use 128 bits. The full stream was unchanged and the
scan went from 6.02 to 4.35 seconds on one Apple Silicon core. The Python
replay keeps its independent factorization but reuses prime trial lists,
reducing the full replay from 96 to 21 seconds on the same machine.
