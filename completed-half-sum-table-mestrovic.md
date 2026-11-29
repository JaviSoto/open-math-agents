# The missing half-sum digits and a bound for square inputs

The electronic [Buhler–Harvey table](https://people.reed.edu/~jpb/bernoulli/) has two gaps below $39\cdot2^{22}$. The [supplement](buhler-harvey-missing-half-sums.tsv.gz) gives the two half-sum digits at **every one of the 32,284 irregular pairs in those gaps**. It supplies neither a replacement for the authors’ other columns nor an independent computation of their irregular indices: those indices were checked against the [Hart–Harvey–Ong survey](https://doi.org/10.1090/mcom/3211).

Put $M=163{,}577{,}857$ and $H=2^{31}$. For the two [Meštrović power sums](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf), the consequences are:

* **Conjecture 13 (OEIS [A284760](https://oeis.org/A284760)).** An odd composite solution of $n^4\mid\sum_{a=1}^{n-1}a^{n-2}$ satisfies $n\ge MH=351{,}280{,}773{,}082{,}382{,}336$. Below $(MH)^2$, the only remaining square inputs are $n=p^2$, where $100{,}000{,}000{,}003<p<MH$ and $p$ itself passes the quartic prime test.
* **Conjecture 16.** A square solution $n\ge5$ of $n^3\mid\sum_{a=1}^{n-1}a^{(n-1)/2}$ satisfies $n\ge(MH)^2=123{,}398{,}181{,}537{,}356{,}190{,}350{,}038{,}305{,}284{,}816{,}896$. The square need not be squarefree in its square root.

## Completing the table

The [coverage audit](repaired-squareclasses-mestrovic.md) reconciles the two surveys at every prime in their common range, accounting for repeated records. The missing primes consist of 59,200 in $(63{,}917{,}459,64{,}984{,}571)$ and 5,000 in $(153{,}567{,}563,153{,}660{,}863)$. The previous squareclass computation handled 5,654 irregular pairs; this supplement adds the disjoint complement of 26,630 pairs. Together they give 32,284 pairs on **25,434** irregular primes. All 32,284 have $s\ne t$.

For an irregular pair $(p,k)$, let $H_e(p)=\sum_{1\le a\le(p-1)/2}a^e$. The four tab-separated columns, without a header, are $p,k,s,t$, where $s=H_{k-1}(p)/p\bmod p$ and $t=H_{k+p-2}(p)/p\bmod p$. The pair is admissible for Conjecture 13 only if $s+(k+3)(t-s)=0\pmod p$, or for Conjecture 16 only if $2s+(2k+1)(t-s)=0\pmod p$. No new pair passes either test. Including the covered records and the [checked higher digits](half-square-mestrovic-16.md), the only possible prime below $M$ in a Conjecture 13 solution is $6263$, to multiplicity one; the only ones in a Conjecture 16 solution are $59,379$, likewise to multiplicity one.

## A quadratic search through the two-billion survey

For a square $n=u^2$, every prime divisor of $u$ is therefore at least $M$. For Conjecture 16, $u$ cannot be a prime power: if $n=p^{2a}$, then $2(p-1)\mid n-1$, so $p$ occurs in the **denominator** of $B_{(n-1)/2}$ by von Staudt–Clausen, contradicting the required numerator divisibility. For either test, suppose $u$ has two different prime divisors and $u<MH$. It cannot have three prime factors counted with multiplicity, since $M^2\ge H$. Hence $u=pq$ with distinct primes $M\le p<q<H$.

Kummer’s first congruence imposes the following *mutual* irregular indices for $n=(pq)^2$:

| Test | Index modulo $p-1$ at $p$ | Index modulo $q-1$ at $q$ |
| --- | --- | --- |
| 13 | $q^2-3$ | $p^2-3$ |
| 16 | $(q^2-1)/2$ | $(p^2-1)/2$ |

For the second line, $p^2\equiv1\pmod{2(p-1)}$ justifies division by two. For each irregular index $k$ at $q$, solve $p^2\equiv k+3\pmod{q-1}$ or $p^2\equiv 2k+1\pmod{2(q-1)}$, respectively. If the right-hand side is a nonunit, a prime root must divide the modulus, so it suffices to try its prime divisors. For a unit, lift all roots at each odd prime power, use the roots at the power of $2$, and combine them by CRT. Search the previously read prime rows for the reciprocal irregular index at each candidate $5\le p<q$. This examines 105,062,054 congruences over the complete HHO data. Its entire output is:

| Test | $p$ | $q$ | Index at $p$ | Index at $q$ |
| --- | ---: | ---: | ---: | ---: |
| 13 | 593 | 11,909 | 22 | 6,314 |
| 16 | 103 | 20,393 | 24 | 5,304 |
| 16 | 653 | 2,371 | 48 | 2,274 |
| 16 | 258,677 | 99,273,719 | 28,040 | 1,652,198 |

Every smaller prime is below $M$. This proves the square bounds. In fact the four second-digit tests at their smaller primes give, in table order, $179,86,570,212833$ modulo $p$; none is zero. Thus no square $(pq)^2$ with distinct primes $5\le p<q<2^{31}$ satisfies either test, including the pairs below $M$. The [standalone Lean file](SquareRootJoinOriginal16.lean) proves the two necessary rows for the original Conjecture 16 power sum and deduces the lower bound from the prime census and absence of large compatible pairs. The finite table and search are checked separately from Lean.

For Conjecture 13, a remaining square below $(MH)^2$ is consequently $p^{2a}$. Its prime factor is a Korselt divisor ($p-1\mid n-1$), so [prime-power descent](korselt-power-sum-descent.md) forces $p$ itself to pass the quartic prime test. The [prime-input survey and next-prime calculation](first-post-survey-prime-284760.md) give $p>100{,}000{,}000{,}003$. Then $p^4>(MH)^2$, forcing $a=1$. This does not rule out all prime squares.

## The general composite bound for Conjecture 13

If $n<MH$ is composite, three factors at least $M$ are too large, as are $6263M^2$ and $6263^2$ as a permitted divisor. Thus either $n=pq$ with $M\le p\le q<H$, or $n=6263q$. The [previous full semiprime join](quartic-composite-hho.md) covers the first case, including $p=q$. For the second, the same local tests require $q\equiv3289\pmod{6262}$ and $q\mid\operatorname{num} B_{6260}$. The earlier scan ended at $21{,}916{,}286{,}495{,}158$. Its extension through $\lfloor(MH-1)/6263\rfloor=56{,}088{,}260{,}112{,}147$ contains **5,457,038,265 progression positions and 364,398,433 primes**. None divides the numerator. The two disjoint scans together processed 610,526,369 primes.

The small-prime residues also restrict arbitrary perfect-power cofactors. If $n=m x^a$ passes the indicated test, the table gives exactly when the resulting congruence for $x$ has a solution. It makes no primality assumption on $x$.

| Test | $m$ | Congruence for $x^a$ | Necessary restriction on $a$ |
| --- | ---: | --- | --- |
| 13 | 6263 | $3289\pmod{6262}$ | $\gcd(a,30)=1$ |
| 16 | 59 | $31\pmod{116}$ | $\gcd(a,14)=1$ |
| 16 | 379 | $727\pmod{756}$ | $\gcd(a,6)=1$ |
| 16 | 22361 | $17285\pmod{21924}$ | $\gcd(a,6)=1$ |

Indeed $3=3289\bmod31$ has order $30$; $2=31\bmod29$ has order $28$; and $727$ has orders $2$ and $9$ modulo $4$ and $27$. In the last row $17285$ has order $18$ modulo $27$ and equals $1$ modulo $29$. For the converse purely at the congruence level, the prime divisors of the group exponents are exactly the listed primes, except for the order-$7$ part modulo $29$ in the final row, where the target is $1$. For example, if $n=6263q^a$ with $q$ prime and $a>1$, then $a\ge7$ and $n\ge6263M^7$.

## Reproduction

Download [To163.gz](https://people.reed.edu/~jpb/bernoulli/To163.gz) and [twobillion.tar.bz2](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). The Python code authenticates the decompressed source tables. With a C++17 compiler and Python 3.11 or later:

```sh
python3 missing_squareclasses.py To163.gz twobillion.tar.bz2 --rows /tmp/selected.rows --other-rows /tmp/rest.rows
c++ -std=c++17 -O3 irregular_half_digits.cpp -o /tmp/digits
python3 certify_missing_digits.py /tmp/digits /tmp/selected.rows --workers 4 --output /tmp/selected.digits
python3 certify_missing_digits.py /tmp/digits /tmp/rest.rows --workers 4 --output /tmp/rest.digits
python3 assemble_irregular_supplement.py /tmp/selected.digits /tmp/rest.digits /tmp/digits.tsv.gz
c++ -std=c++17 -O3 square_root_irregular_join.cpp -o /tmp/square_join
python3 square_root_irregular_scan.py /tmp/square_join --control To163.gz
python3 square_root_irregular_scan.py /tmp/square_join --archive twobillion.tar.bz2
```

The square-root search checks every unit residue (including nonresidues) over all even moduli through 1,024; synthetic all-pairs tests cover small primes and selected large prime powers dividing $q-1$. A second [literal modular-power program](direct_irregular_digits.cpp) evaluates both defining sums directly on an individual row. For example, at $(p,k)=(64{,}473{,}667,30{,}078{,}256)$ it gives $(51{,}111{,}972,61{,}261{,}886)$; at $(153{,}660{,}659,58{,}995{,}234)$ it gives $(122{,}411{,}522,82{,}437{,}556)$.

SHA-256: the complementary input is `4c44971ed912aefd280ee4da89e5c3528940702ee69ef164c5200c153844572d`; its six-column output is `8deb909a6bcd2b17ffbe1f0ef2a723d41d7b3443cc8627f7d71f350a70bb5fac`. The complete four-column TSV is `8e78adb171674294764beeaf3ee679eb1914aca00215454a68de79b990c63443`; this release’s 518,988-byte gzip is `c6061e2bb3a30c46f1dd799f1ae0b53da0174f96c06ff9ae6af454ba7c81f695`.

To reproduce the extra progression scan, build [quartic_progression.cpp](quartic_progression.cpp) with GMP as in the [previous bound](quartic-composite-hho.md), then run:

```sh
python3 -X int_max_str_digits=50000 -c 'from quartic_single_cofactor import bernoulli_numerator; print(bernoulli_numerator(6260))' |
  /tmp/quartic_progression 21916286495159 56088260112147 6262 3289 4
```

For the Lean reduction, run `lake env lean /absolute/path/to/SquareRootJoinOriginal16.lean` in the pinned LeftToSolve checkout. Both final theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
