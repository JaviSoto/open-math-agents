# Recovering the full first-moment modulus when the step is a multiple of four

The [prime-power bound](alternating-progression-prime-moment-262136.md)
gives the full step $u$ unless both $u$ and the exponent $m$ are even.
The factor of two can also be recovered whenever $4\mid u$. Thus the
only unresolved modulus loss is when $u$ is $2\pmod4$ and $m$ is even.
The [Lean source packet](alternating-dyadic-moment-262136.tar.gz)
verifies this strengthening. The previous numerical results themselves
still use the slightly weaker bound.

Consider the remaining case $4\mid u$, $2\mid m$, and put
$e=\nu_2(u)\ge2$, $s=\nu_2(m)$ and $A=-v$. All denominators are odd.
Set $Q=2^{s+2e}$ and $C=\binom m2u^2$. The binomial identity
$k\binom mk=m\binom{m-1}{k-1}$ shows that the degree-$k$ term of
$(A+ui)^m$ vanishes modulo $Q$ for $k\ge3$: indeed
$\nu_2(k)\le k-2$, so $ek-\nu_2(k)\ge2e$.
The quadratic coefficient has valuation at least $s+2e-1$. Since
$i^2-i$ is even, $Ci^2\equiv Ci\pmod Q$. It follows that

$$
(A+ui)^m\equiv A^m+A^{m-2}Ki\pmod Q,
\qquad K=mAu+C.
$$

The first term in $K$ has valuation exactly $s+e$ because $A$ is
odd; the other has valuation at least $s+2e-1>s+e$. Thus $K$ has
valuation exactly $s+e$, and $K^2\equiv0\pmod Q$. Multiplying the
preceding expression by $A^2-Ki$ now gives $A^{m+2}$ modulo $Q$.
The odd denominators are units, so the corresponding scaled
reciprocals have residue $A^2-Ki$. For equal signed blocks of the
same parity, the zeroth moments cancel and $K\Delta\equiv0\pmod Q$,
where $\Delta$ is their signed first-moment difference. Dividing out
the exact valuation of $K$ gives $2^e\mid\Delta$. The odd-prime
part of $u$ already divides $\Delta$ by the earlier result, and
hence $u\mid\Delta$.

Replay the declaration `OMA.AlternatingDyadicMoment262136.full_step`
with the same checked toolchain:

```sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures \
  --target AlternatingDyadicMoment262136 --jobs 3
```

## Use the stronger filter

The [native patch](alternating_progression_dyadic_262136.patch) preserves
the previous modes. With `--dyadic-moment-prune`, the modulus is halved
only for even exponents and steps congruent to two modulo four.
The [index-128 comparison](alternating-progression-dyadic-height128-262136.log)
retained 392,187,307 blocks versus 469,510,811 before, a 16.5% reduction.
It preserved all three modular matches, and all three failed exact
rational comparison. The [independent count](alternating_progression_counts_262136.py)
also predicts 1,230,873,135,727 retained blocks at index 640, 16.6% fewer
than the original prime-moment replay.

Apply the extra patch to the `alt-power.cpp` from the [checkpoint guide](alternating-progression-power-checkpoints-262136.md),
compile it the same way, and run:

```sh
patch -s -o alt-dyadic.cpp alt-power.cpp alternating_progression_dyadic_262136.patch
c++ -O3 -std=c++17 -pthread $(pkg-config --cflags gmpxx) \
  alt-dyadic.cpp $(pkg-config --libs gmpxx) -o alt-dyadic
./alt-dyadic 128 --dyadic-moment-prune --workers 2
python3 alternating_progression_counts_262136.py 128 --dyadic-moment
```

To resume a larger dyadic replay, apply the [optional driver patch](alternating_progression_dyadic_driver_262136.patch)
to the existing Python driver and pass `--mode dyadic` and the new
binary's hash. The patched driver stores its per-exponent results by
mode in a separate table. Use the unpatched driver to resume old
databases with the original prime-mode executable.

## Exact replay through index 768

The stronger filter rules out collisions for all admissible parameters
and sign conventions through endpoint index 768. The unbounded
conjecture remains open. The [exact output](alternating-progression-dyadic-height768-262136.log)
is:

| Parameter tuples | Retained blocks | Equal residues | Equal rational sums |
|---:|---:|---:|---:|
| 57,163,403 | 3,063,427,912,649 | 1,898 | 0 |

The parameter and block totals match the independent count. The
24-worker replay took 11 minutes 15 seconds, and a second audit read
all 767 completed exponent receipts without recomputing any of them.
GMP exact rational comparison rejected every residue match. The
numerical replay is outside the Lean kernel.

```sh
patch -s -o dyadic-replay.py alternating_progression_power_262136.py \
  alternating_progression_dyadic_driver_262136.patch
digest=$(shasum -a 256 ./alt-dyadic | awk '{print $1}')
python3 dyadic-replay.py 768 --mode dyadic --binary ./alt-dyadic \
  --sha256 "$digest" --workers 24 --db /path/to/index768.sqlite
python3 alternating_progression_counts_262136.py 768 --dyadic-moment
```
