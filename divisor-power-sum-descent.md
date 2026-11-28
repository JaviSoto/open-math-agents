# A divisor sieve for the quartic power-sum conjecture

Let $S_e(n)=\sum_{i=1}^{n-1}i^e$. Suppose $n>1$ satisfies $n^4\mid S_{n-2}(n)$, the divisibility prohibited by [Meštrović’s Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf). Let $h>1$ divide $n$. If

$$
 n\equiv h\pmod{\varphi(p^{2a})}\qquad\text{for every }p^a\parallel h,
$$

then $h^4\mid S_{h-2}(h)$ as well. Here $p^a\parallel h$ means that $a$ is the exact exponent of the prime $p$ in $h$.

For **squarefree** $h$, it suffices that $n\equiv h\pmod{p-1}$ for every $p\mid h$. Indeed $n\equiv h\equiv0\pmod p$ and $\varphi(p^2)=p(p-1)$. At a prime $h=p$, the condition becomes $p-1\mid n-1$, recovering [prime-factor descent](korselt-power-sum-descent.md). An entire group of factors can descend even when none of the individual factors satisfies the prime condition: $2387=7\cdot11\cdot31$ has no prime divisor with $p-1\mid2386$, but for $h=77$ the difference $2387-77=2310$ is divisible by both $6$ and $10$. This illustrates the divisor condition; $2387$ is not a counterexample.

In particular, once $h>1$ is excluded, so are all integers $n>1$ in the progression

$$
 n\equiv h\pmod{M(h)},\qquad
 M(h)=\operatorname{lcm}\bigl(h,\{\varphi(p^{2a}):p^a\parallel h\}\bigr).
$$

For example, $h=77$ excludes every $n\equiv77\pmod{2310}$. At each $p^a\parallel h$, $\varphi(p^{2a})$ already contains $p^a$, so one can equivalently omit $h$ in the lcm. The formula displayed is the one directly used in Lean.

## Proof

The [quartic power-sum criterion](https://github.com/JaviSoto/open-math-agents/blob/b90d02b716198c7703a21a6e539e5bc3f4f931d8/quartic-bernoulli-284760.md) says precisely that $n$ is odd and $n^2\mid\operatorname{num}B_{n-3}$. The same proof excludes prime factors $2,3,5$, and establishes $p-1\nmid n-3$ at every $p\mid n$.

Fix $p^a\parallel h$. We have $p^{2a}\mid\operatorname{num}B_{n-3}$, and the exponents $n-3$ and $h-3$ agree modulo $\varphi(p^{2a})$. Neither index, nor either successor, is divisible by $p$ since $n$ and $h$ both vanish modulo $p\ge7$. Also $p-1\nmid h-3$. Finally $2a+4\le p^a\le h\le n$, so both indices exceed $2a$. The [Kummer transfer](korselt-power-sum-descent.md) at order $2a$ gives $p^{2a}\mid\operatorname{num}B_{h-3}$. Multiplication over the prime divisors yields $h^2\mid\operatorname{num}B_{h-3}$. Applying the quartic criterion to the odd integer $h$ proves the original congruence there.

A least counterexample can therefore have no proper nontrivial divisor meeting the displayed local tests. This leaves all prime cases and a narrower composite case open.

## Verification

[DivisorDescent284760.lean](DivisorDescent284760.lean) proves the general divisor theorem, its squarefree specialization, and the explicit progression. It imports only the [standalone Kummer and quartic proof](PrimePowerMestrovicOriginal.lean), which itself imports only Mathlib. With these two files together in a source directory, run from the pinned LeftToSolve Lean project:

```bash
src=/absolute/path/to/source
lake env lean -R "$src" -o "$src/PrimePowerMestrovicOriginal.olean" "$src/PrimePowerMestrovicOriginal.lean"
lake env bash -c 'LEAN_PATH="$LEAN_PATH:$1" lean -R "$1" "$1/DivisorDescent284760.lean"' _ "$src"
```

The final declarations are `OMA.DivisorDescent284760.descend`, `squarefree`, and `progression` in that namespace.
