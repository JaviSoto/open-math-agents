# No composite Meštrović quartic solution below 137,261,702,319,177,728

For $S_e(n)=\sum_{j=1}^{n-1}j^e$, every composite solution of $n^4\mid S_{n-2}(n)$ must satisfy

$$ n\ \ge\ 63{,}917{,}461\cdot 2^{31}=137{,}261{,}702{,}319{,}177{,}728. $$

This improves the [previous composite bound](quartic-single-cofactor-284760.md) by a factor of 33.6. The separate prime-input bound is unchanged. The result uses two finite computations and the previously proved prime-factor criteria.

Put $M=63{,}917{,}461$. By the [quartic Bernoulli and irregular-index tests](quartic-bernoulli-284760.md) and the [second digit at 6263](quartic-single-cofactor-284760.md), the only prime below $M$ permitted in such a solution is 6263, to exponent one. Assume $n<M2^{31}$. The product of three primes at least $M$ already exceeds this bound, as does $6263 M^2$. Hence there are two possible composite shapes.

1. **$n=pq$, with $M\le p\le q<2^{31}$.** The strict upper bound on $q$ follows from $p\ge M$. The two necessary irregular indices are $(q-3)\bmod(p-1)$ at $p$ and $(p-3)\bmod(q-1)$ at $q$. The authenticated [Hart–Harvey–Ong table](https://arxiv.org/abs/1605.02398) contains only five prime pairs meeting both tests anywhere below $2^{31}$: $(157,1569473)$, $(5309,106321)$, $(16843,16843)$, $(75079,102677)$ and $(2124679,2124679)$. Every smaller member is below $M$. This includes equal-prime pairs.
2. **$n=6263q$, with $M\le q\le21{,}916{,}286{,}495{,}158$.** As in the earlier cofactor proof, the only irregular branch at 6263 gives $q\equiv3289\pmod{6262}$. At $q$, the residue of $n-3$ is $6260\pmod{q-1}$, so $q\mid\operatorname{num}B_{6260}$ is necessary by Kummer’s congruence. The interval contains **3,499,875,851** integers in that progression. Sieving by all primes up to the square root of the upper endpoint leaves **246,127,936 primes**. None divides the numerator. Its 53,339 bits were recomputed via the tangent-number triangle and its Bernoulli recurrence checked independently at three indices.

For the second calculation the sieve acts on progression indices, not all integers: for every prime $\ell\nmid6262$ it strikes one class of indices modulo $\ell$. Each surviving $q$ is prime. In each group of at most 16,384 survivors the verifier computes the gcd of their product with the numerator; a nontrivial gcd would be resolved by individual divisions. No probable-prime test or incomplete integer factorization is used.

## The half-exponent test on the same interval

The same two-large-factor check narrows [Conjecture 16](half-square-mestrovic-16.md), where $n\equiv1\pmod4$ and the condition is $n^3\mid S_{(n-1)/2}(n)$. The only possible primes below $M$ are 59 and 379, each to exponent one. Three large factors or $59M^2$ are already too large. The all-table semiprime join for this exponent finds a single pair, $(37,101)$, whose smaller member is outside the allowed range. Thus every composite solution below $M2^{31}$ must have the form $n=mq$, with $q$ prime, $q\ge2^{31}$, and:

| $m$ | Required congruence on $q$ |
|---:|---|
| 59 | $q\equiv31\pmod{116}$ |
| 379 | $q\equiv727\pmod{756}$ |
| 22,361 | $q\equiv17285\pmod{21924}$ |

Indeed $n\equiv89\pmod{116}$ when $59\mid m$, and $n\equiv349\pmod{756}$ when $379\mid m$. The earlier [verified cofactor scan](cofactor_indices_mestrovic.py) excludes $q<2^{31}$ in all three rows. Unlike the full exponent, the half exponent at $q$ has index $(q+m-2)/2$, which varies with $q$. The table narrows these cases; it does not exclude them past its cutoff.

## Reproduction

Use the [authors’ HHO archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). Compile the [existing irregular-index join](irregular_product_join.cpp) and the [progression sieve](quartic_progression.cpp), then run the [combined verifier](quartic_composite_bound.py) with Python 3.11 or later:

```sh
c++ -std=c++17 -O3 irregular_product_join.cpp -o /tmp/irregular_product_join
c++ -std=c++17 -O3 quartic_progression.cpp -lgmpxx -lgmp -o /tmp/quartic_progression
python3 quartic_composite_bound.py /tmp/quartic_progression /tmp/irregular_product_join --archive twobillion.tar.bz2
```

On macOS with Homebrew GMP, add `-I/opt/homebrew/include -L/opt/homebrew/lib` to the second command. The verifier checks the uncompressed HHO MD5, computes the Bernoulli numerator and checks its SHA-256, and compares the sieve with trial division on five shorter intervals including one at the high endpoint. The numerical exclusion is not asserted as a Lean theorem.
