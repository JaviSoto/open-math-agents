# Locating a possible A245212 equality with three odd primes

Let $n>0$ have exactly three distinct odd prime factors and suppose it
satisfies the original A245212 equality. Then $64\mid n$, neither 3 nor 5
divides $n$, and:

* If 7 divides $n$, then $v_2(n)=6$ and **$85\le v_7(n)\le127$**.
  Conversely, $v_2(n)=6$ forces 7 to divide $n$.
* If 7 does not divide $n$, then **$512\mid n$**. If neither 7 nor 11
  divides $n$, then **$1024\mid n$**.

In the first case, write $n=64\cdot7^a p^b q^c$. Exact inequalities first
bound $p$; each remaining interval treats *all* possible $q,b,c$.
At $a=73$ the proof splits near equality using bounds on the two variable
exponents. At $a=81$ only three intervals exceeded the original per-file
time budget. Subdividing those three while reusing the already checked
intervals established their original propositions. The cases $a=82,83,84$
then complete the lower bound.

The [dyadic proof](rank-three-location-245212.md) excludes orders
[seven](rank-three-one-twenty-eight-large-245212.md) and
[eight](rank-three-two-fifty-six-large-245212.md) when all odd primes
are at least eleven, and [nine](rank-three-order-nine-245212.md) when
they are at least thirteen. The standalone seventh-order source was
also checked from the original import in 48 minutes, with 2.7 GiB peak memory.

The combined theorem `OMA.RankThreeLocationAfter84_245212.original`
passed the pinned Lean kernel against the compiled proof modules.
Its [3,602-module source archive](rank-three-location-after84-245212.tar.gz)
contains the complete dependency graph, hashes and replay code. In
[Formal Conjectures at the pinned commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53),
run `lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/rank-three-location-after84-245212.tar.gz --workers 6`.
Use `--cache` to preserve checked modules across runs. When extending an
earlier replay, `--read-cache path --previous earlier.tar.gz` reuses its
verified results without modifying its database and schedules new modules
first. The original A245212 conjecture remains open.
