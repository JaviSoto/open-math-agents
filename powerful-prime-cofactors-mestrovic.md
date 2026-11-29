# Powerful inputs and prime-power cofactors in two power-sum tests

Let $M=163{,}577{,}857$, $H=2^{31}$ and $U=(MH)^2$. The [complete half-sum supplement and quadratic search](completed-half-sum-table-mestrovic.md) give the following results on the original [Meštrović tests](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf). An integer is **powerful** if every prime dividing it occurs to exponent at least two; for instance $p^2q^3$ is powerful, although it is not a perfect power when $p\ne q$.

* In either test, a powerful solution below $U$ must be a prime power. For Conjecture 13 the only forms left are $p^2$ and $p^3$; the prime $p>100{,}000{,}000{,}003$ must itself pass the quartic test. For Conjecture 16 the only form left is $p^3$, where $200{,}000{,}000{,}000<p\le497{,}855{,}053{,}617$ and $p$ itself must pass the half-exponent test.
* For Conjecture 13, **no** $6263q^a$ with $q\le2^{40}$ prime and $a\ge1$ is a solution. A solution in this family with $a>1$ must exceed $6263\cdot 2^{280}$.
* For Conjecture 16, **no** $m q^a$ with $m\in\{59,379,22361\}$, $q<2^{31}$ prime, and $a\ge1$ is a solution. Neither assertion about $m q^a$ imposes an upper bound on the input $n$.

## Powerful inputs

Every small prime allowed by the two local tests occurs at most once, so every prime factor of a powerful solution is at least $M$. Since $M^5>U$, such an $n<U$ has at most four prime factors counted with multiplicity. With at least two distinct factors the only possible shape is $p^2q^2$, $p<q$; $p\ge M$ and $n<U$ then give $q<H$. The quadratic search excludes every such pair. The [standalone Lean lemma](PowerfulSupportMestrovic.lean) proves this structural step with the numerical inputs separated.

If $n=p^a$, $a\ge2$, then $p-1\mid n-1$, and [prime-power descent](korselt-power-sum-descent.md) shows that $p$ passes the corresponding prime-input test. For Conjecture 13 the [Wolstenholme survey and next-prime check](first-post-survey-prime-284760.md) imply $p>100{,}000{,}000{,}003$. For Conjecture 16 an even exponent is impossible by von Staudt–Clausen, while a prime hit requires $p\mid\operatorname{num} B_{(p-1)/2}$. This is excluded through $2\cdot10^{11}$ by [van der Poorten, te Riele and Williams](https://doi.org/10.1090/S0025-5718-02-01527-2). In both cases $p^4>U$. Finally $\lfloor\sqrt[3]{U}\rfloor=497855053617$. [Reinhart](https://arxiv.org/pdf/2410.21864#page=6) explicitly notes that his search above $2\cdot10^{11}$ was not independently verified; no stronger prime-input exclusion is used here.

## The cofactor $6263$ at arbitrary exponent

Put $n=6263q^a$ and suppose $n$ passes the quartic test. The allowed small-prime list and multiplicities imply $q\ge M$. The [necessary branch at 6263](quartic-single-cofactor-284760.md) gives
$$q^a\equiv3289\pmod{6262},\qquad 6262=2\cdot31\cdot101.$$
Modulo 31 the right side is 3, of order 30. Hence $\gcd(a,30)=1$, and in particular $a>1$ implies $a\ge7$. Since the exponent of $(\mathbb Z/6262)^\times$ is $\mathrm{lcm}(30,100)=300$, raising to $a$ is invertible. The target $3289$ has order $60$ (its order modulo $101$ is $20$). Thus $q\equiv3289^j\pmod{6262}$ for one of just $\varphi(60)=16$ exponents $j$ coprime to 60. Conversely all 16 residues are possible at this congruence alone.

At $q$, the index $n-3$ is congruent to $6260\pmod{q-1}$, independent of $a$. Kummer’s congruence and $q\nmid6260(n-3)$ show $q\mid\operatorname{num} B_{6260}$. We searched all sixteen progressions from $M$ through $2^{40}$, inclusively: **2,808,937,845 entries, 219,695,187 primes, zero divisors**. The sieve uses primes through the square root of the upper bound and product gcds with the exact 53,339-bit numerator; it does not rely on a factorization of that numerator. The computation also checks the 16 residue classes by a second, exhaustive finite-group calculation.

## The three half-exponent cofactors

For $n=m q^a$, $m\in\{59,379,22361\}$, a solution again has $q\ge M$: no smaller prime can supplement this support, even at multiplicity one, by the [small-support test](half-square-mestrovic-16.md). An even $a$ makes $n$ one of the [three excluded squareclasses](half-squareclasses-mestrovic-16.md). For odd $a$, $q^a\equiv q\pmod{2(q-1)}$. The necessary irregular index of $B_{(n-1)/2}$ at $q$ is therefore $k=(q+m-2)/2$; this integer is already strictly between zero and $q-1$ since $q>m$. The authenticated HHO scan found **no irregular index of any of these three forms** in the larger interval $63{,}917{,}461\le q<2^{31}$, before applying any reciprocal congruence at $m$. This observation removes the restriction $a=1$ from the original finite scan.

## Reproduction

Use Python 3.11 or later. Build the [previous progression sieve](quartic_progression.cpp) against GMP, adding the appropriate include and library paths if needed:

```sh
c++ -O3 -std=c++17 quartic_progression.cpp -lgmpxx -lgmp -o /tmp/quartic_progression
python3 power_cofactor_mestrovic.py /tmp/quartic_progression --workers 2
python3 cofactor_indices_mestrovic.py --archive twobillion.tar.bz2
lake env lean /absolute/path/to/PowerfulSupportMestrovic.lean
```

The [new progression driver](power_cofactor_mestrovic.py) computes the exact Bernoulli numerator, or accepts a cached decimal integer with `--numerator` and checks its SHA-256. The [HHO reader](cofactor_indices_mestrovic.py) authenticates the [authors’ archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2), checks its census of 105,097,564 prime rows, and returns `candidates: []`. The two final Lean declarations use only the three standard axioms; the tabular computations are external.
