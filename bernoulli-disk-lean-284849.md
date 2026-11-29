# A Lean proof of the unit-disk conjecture for Bernoulli polynomials

The theorem `OMA.BernoulliDisk284849.large_count` proves the Greathouse–Ferudun conjecture of [OEIS A284849](https://oeis.org/A284849). It applies already in degrees $n\ge29$ (the entry asks for $n>63$):

$$\#\{z:B_n(z)=0,\ |z|<1\}=\begin{cases}3,&n\equiv1\pmod4,\\4,&\text{otherwise}.\end{cases}$$

`count` filters the actual multiset of complex roots of Mathlib's `Polynomial.bernoulli n`, with multiplicities and the boundary excluded. All five Lean sources here are original. [The companion paper](bernoulli-disk-284849.md) uses Cauchy's residue theorem and Rouché's theorem; the Lean proof instead obtains the analytic approximation from Mathlib’s Bernoulli Fourier formula and locates individual roots by a contraction.

* `BernoulliDiskApprox284849.lean` proves the explicit two-wave error bound $8\,2^{-n}\exp(4\pi|z|)$ across the whole plane (in the doubled normalization of that file). At zero this follows by bounding the tail of the zeta series. The derivative of the error of degree $n+1$ is $2\pi i$ times the error of degree $n$, so the result propagates along each radial segment. For $|z|\le11/10$ and $n\ge28$ the error is below $1/4$.
* `BernoulliDiskLocal284849.lean` applies the contraction mapping theorem on a radius-$1/16$ disk about each comparison zero. The derivative stays close to a nonzero constant there. This gives existence, uniqueness and simplicity.
* `BernoulliDiskGrid284849.lean` puts every root with $|z|\le1$ into one of these disks. It uses Jordan's sine inequality and the hyperbolic sine bound in the real and imaginary directions.
* `BernoulliDiskBoundary284849.lean` handles the two disks crossing the unit circle. At $1$ the odd polynomial vanishes exactly. At $-1$, $B_n(-1)=-n$, and evaluating the sign to each side decides the location of the other root.
* `BernoulliDiskCount284849.lean` counts the resulting multiset.

To replay with the project's [pinned Mathlib environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66), set `src` to this source directory and run the following from that environment's root:

```sh
export src=/absolute/path/to/these/sources
lake env bash -ec '
  out=$(mktemp -d)
  trap '\''rm -r "$out"'\'' EXIT
  export LEAN_PATH="$out:$LEAN_PATH"
  for part in Approx Local Grid Boundary Count; do
    mod=BernoulliDisk${part}284849
    lean --root="$src" -o "$out/$mod.olean" "$src/$mod.lean"
  done
  printf "%s\n" "import BernoulliDiskCount284849" \
    "#print axioms OMA.BernoulliDisk284849.large_count" | lean --stdin
'
```
