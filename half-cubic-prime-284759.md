# The first prime passing Meštrović’s half-exponent cubic test

**$P=1{,}007{,}400{,}151$** is the only prime below $2^{31}$ with
$p\equiv3\pmod4$ and $p^3\mid\sum_{i=1}^{p-1}i^{(p-1)/2}$.
We evaluated the original billion-term sum modulo $P^3$ directly: its
remainder is zero. This example satisfies the prime side of
[Meštrović’s Conjecture 15](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf);
the question of a **composite** passing the test remains open.

The search matched $2k=p-3$ against every irregular index in the
[Hart–Harvey–Ong table](https://arxiv.org/abs/1605.02398). Only
$(P,503{,}700{,}074)$ matched. The full table's uncompressed checksum
agreed with the authors' value. An independent calculation using a
primitive root and first-order Voronoi summation verified
$B_{503700074}=0\pmod P$. Before checking $P$, it reproduced 192
exact rational Bernoulli residues at smaller primes. The general
connection between the prime power sum and this index is equation (20)
of Meštrović’s paper, and is also in our [Lean criterion](cubic-tests-284759.md).

### Consequences for composites

Let $n\equiv3\pmod4$ pass the half-exponent test. If $p\mid n$ is
prime and $p-1\mid n-1$, then $p\equiv3\pmod4$ and $p$ passes
the same test. Furthermore, if $p\ge11$ and $p^2\mid n$, then
$p^2\mid\operatorname{num}B_{(p-3)/2}$. Both implications are
[formally proved](half-cubic-repeated-284759.tar.gz).

At $P$, the direct calculation of the neighboring even-power sum gave

$$\sum_{i=1}^{P-1}i^{(P-3)/2}\equiv461{,}703{,}361\,P^2\not\equiv0\pmod{P^3}.$$

By [Kellner's Proposition 8.5](https://arxiv.org/pdf/math/0409223#page=36),
this excludes $P^2\mid\operatorname{num}B_{(P-3)/2}$. Consequently:

* **No composite prime power $p^a$ with $p<2^{31}$** and $p^a\equiv3\pmod4$
  passes, however large $a$ is. For prime powers the divisibility
  $p-1\mid p^a-1$ is automatic. A composite prime power in this
  residue class has odd exponent at least three.
* A Carmichael counterexample has **at most one prime factor below
  $2^{31}$**, since its prime factors are distinct and all satisfy the
  descent hypothesis. A Carmichael number has at least three prime
  factors. Thus any such counterexample is **greater than
  4,645,813,191,328,339,357,025,173,504** ($P\cdot2^{62}$).
* For arbitrary $n$, even a single prime divisor $p<2^{31}$ satisfying
  $p-1\mid n-1$ must be $P$ and can occur only once. This makes no
  claim about the other factors.

For the descent, put $e=(n-3)/2$ and $t=(p-3)/2$. The quotient
$(n-1)/(p-1)$ is odd because $n\equiv3\pmod4$. Hence
$e\equiv t\pmod{p-1}$, and $2e\equiv2t\equiv-3\pmod p$.
Our [Bernoulli index transfer](korselt-power-sum-descent.md) gives
the first-order and, for repeated primes, second-order conclusions.
Lean also handles the small primes separately; no table is assumed
in these general implications.

### Reproduce

1. Compile [irregular_product_join.cpp](irregular_product_join.cpp)
   and [prime_bernoulli_voronoi.cpp](prime_bernoulli_voronoi.cpp) with
   `c++ -std=c++17 -O3`. Run
   `python3 hho_product_join.py INDEX_BINARY --archive twobillion.tar.bz2 --prime-rows --cases 12 15 16`.
   This mode stores only the current prime's rows. The independent command
   `VORONOI_BINARY 1007400151 503700074 8` returns zero.
2. Compile [power_sum_rows.cpp](power_sum_rows.cpp) with C++17, GMP
   and GMPXX. Pass `8 1007400151 1022365144953275189185642951 E 1`, first with
   $E=503700075$ and then $E=503700074$. These are direct modular
   exponentiations, independent of both the table and the index-transfer proof.
3. Replay the [23-file Lean archive](half-cubic-repeated-284759.tar.gz)
   with `lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/half-cubic-repeated-284759.tar.gz --workers 3`
   in the [pinned checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
   The final theorem is `OMA.HalfCubicRepeated284759.second_digit`.
