# Uncovered intervals in a putative A262136 collision

For a coprime progression with step $u>1$ and power $m\ge1$, a
fractional-part collision between two **disjoint** admissible blocks
forces both lengths to be even. If their lengths are $2a$ and $2b$
in increasing starting order, then $b>a$ and
$$\frac{u}{\gcd(u,m)}\mid b-a.$$
This uses either of Sun’s two sign conventions.

An odd-length normalized alternating sum lies between its last and
first terms. Two disjoint odd blocks therefore differ. Mixed parity is
excluded modulo a prime dividing the step. For two even blocks, the
earlier sum is larger when it has the same number of terms. Extending
it by an even number of terms adds a positive normalized alternating
tail. Thus the later block must be longer. The signed first moment is
minus the half-length; the congruence modulo $u^2$ gives the divisibility.

For the sign convention $(-1)^i$ (the same sign at a common index), the
same conclusion applies to the two **uncovered** intervals of a crossing
or strict nesting. With $j<s\le k<t$ the uncovered intervals are
$[j,s-1]$ and $[k+1,t]$. With $j<s\le t<k$ they are $[j,s-1]$ and $[t+1,k]$.
Canceling the shared indices leaves equal fractional parts in the
crossing case. In the nesting case it leaves a sum of the two signed
tails that is an integer; their magnitudes add to less than one, so
the integer is zero. The normalized positive magnitudes then agree.

The [source packet](alternating-uncovered-intervals-262136.tar.gz)
checks the exact registered hypotheses with `AlternatingSeparated262136.original`,
`AlternatingCrossing262136.crossing`, and `.nested`. None uses extra axioms.
From the packet use the pinned replay tool:

```sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures \
  --target AlternatingCrossing262136 --jobs 4
```
