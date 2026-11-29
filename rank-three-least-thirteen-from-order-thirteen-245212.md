# A245212: least odd prime 13 is impossible from order thirteen onward

For three distinct odd prime factors, the divisor-balance equality
cannot hold with least odd prime 13 and $v_2(n)\ge13$. At order
13, any rank-three solution must have all its odd primes at least 17.
These results use Lean reductions followed by an exact integer replay.
The separate order-13 cases with least odd prime at least 17 are not
part of this exclusion.

## What Lean proves

Write $n=2^k13^a p^b q^c$, with $13<p<q$ and positive odd exponents.
The prefix-veto inequality gives $a\le13$ if $k=13$. For $k\ge14$,
it gives $k\le25$ and the following remaining bounds:

| $k$ | 14 | 15 | 16 | 17–18 | 19–25 |
|---|---|---|---|---|---|
| Largest $a$ | 6 | 4 | 3 | 2 | 1 |

The [Lean archive](rank-three-least-thirteen-from-order-thirteen-245212.tar.gz)
includes the checked original-equation theorems
`OMA.RankThreeDyadicFrom13Replay245212.least13` and `.order13`.
Their explicit premises hold if the native arithmetic below excludes
those 37 prefixes. At exact order 13, the Lean-only parts exclude 3,
5, 7 and 11 as the first odd prime; no other prime below 17 remains.
Run the bundled script from a compiled Formal Conjectures checkout
at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## What the exact replay checks

The verifier splits at the first Euler pole and independently sieves
every permitted middle prime. If the pole is itself a prime, the
verifier rejects the window; none of these 37 prefixes has such a pole.
The order-13, $a=13$ lower side has minimum exponent-length product
$(b+1)(c+1)=180$. The checker first tests all 16 ordered factor pairs
of 180 against all **3,797,612** possible middle primes, with no hit.
Product 181 is impossible because it is prime. The normal lower-side
range then starts at length product 182; it checks all **372,582**
permitted middle primes, still with no hit.

In the largest numerical row, the original first-exponent rectangle
went up to 12,615,788 at middle prime 32,537. The new
`RankThreeAffineRectangle245212.rectangle` uses the existing near-pole
argument and the affine leading denominator farther away. It keeps
the single possible zero of that denominator, if it is an integral
eligible exponent. Otherwise the nonzero coefficient bounds the last
prime, whose logarithmic bound cuts the first exponent. The exact new
first cap at 32,537 is **3,256**, and if the first exponent exceeds
1,090, the other exponent is at most 361. That makes the replay
practical without changing its coverage.

```sh
c++ -O3 -std=c++17 -pthread $(pkg-config --cflags gmpxx) \
  seven_far_245212.cpp $(pkg-config --libs gmpxx) -o rank-three-replay
./rank-three-replay --order-thirteen-high 1 13 4
python3 thirteen_near_replay_245212.py ./rank-three-replay 1 13 --order 13 --workers 4
```

For each integer order from 14 to 25, take the endpoint from the
table above and run the corresponding two commands:

```sh
./rank-three-replay --least-thirteen-high "$order" 1 "$end" 2
python3 thirteen_near_replay_245212.py ./rank-three-replay 1 "$end" --order "$order" --workers 2
```

Each row finished with `equalities=0`. On the Mac used here the entire
order-13 low-side replay took 338 seconds using four workers. The
higher-order 24 prefixes, both sides, took 8 seconds using two.
These are exact GMP results; the Lean axiom report audits the
formal reductions, not the C++ solver itself.
