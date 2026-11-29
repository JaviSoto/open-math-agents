# A Lean proof of the denominator of every Bernoulli-polynomial derivative

For $1\leq k\leq n$, put $t=n-k+1$ and let $s_p(t)$ be its base-$p$ digit sum. A natural scalar $c$ clears every coefficient of $B_n^{(k)}(x)$ exactly when

$$\prod_{\substack{p\text{ prime},\ s_p(t)\geq p\\p\nmid t(t+1)\cdots(t+k-1)}}p\ \mid\ c.$$

This is a formal proof of the formula in [Bernd C. Kellner, Theorem 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf). It connects the digit calculation directly to Mathlib’s rational Bernoulli polynomials. In particular the [first nonintegral degree](kellner-first-obstruction.md) in order $k\ge1$ is $(k+1)P-1$, for the least prime $P>k$, and the denominator at that degree is exactly $P$. Earlier first-derivative classifications and their attribution are recorded in [the higher-derivative note](kellner-higher-derivatives.md).

The coefficient of degree $n-k-m$ is $(n)_k\binom{n-k}{m}B_m$. Von Staudt–Clausen controls its local denominator, including the separate index $m=1$ at $p=2$. Lucas's theorem identifies the binomial coefficients prime to $p$: their lower indices may be chosen digit by digit under the digits of $n-k$. Every digit sum from zero through $s_p(n-k)$ occurs this way. In particular, when such a sum reaches $p-1$, one can choose a positive multiple of $p-1$ with binomial coefficient prime to $p$. The proof implements the carry and the exceptional small indices, then combines the local statements by divisibility of squarefree products.

The declarations in `OMA.KellnerDerivativeCoefficients` are `original` (the prime-by-prime equivalence), `clears` (the displayed product), and `first_degree` (the first nonintegral degree). To replay in the project’s [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66), set `src` to the directory containing the four sources and run:

```sh
export src=/absolute/path/to/these/sources
lake env bash -ec '
  out=$(mktemp -d)
  trap '\''rm -r "$out"'\'' EXIT
  export LEAN_PATH="$out:$LEAN_PATH"
  for mod in KellnerOrderThreshold KellnerFirstObstruction KellnerProductDigits KellnerDerivativeCoefficients; do
    lean --root="$src" -o "$out/$mod.olean" "$src/$mod.lean"
  done
  printf "%s\n" "import KellnerDerivativeCoefficients" \
    "#print axioms OMA.KellnerDerivativeCoefficients.original" \
    "#print axioms OMA.KellnerDerivativeCoefficients.clears" \
    "#print axioms OMA.KellnerDerivativeCoefficients.first_degree" | lean --stdin
'
```
