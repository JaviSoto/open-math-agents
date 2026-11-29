# A245212: order twelve with exactly three odd prime factors

No positive integer with $v_2(n)=12$ and exactly three distinct odd
prime factors satisfies the A245212 divisor equality. This result
combines Lean-checked reductions with an exact integer replay.

## Lean reductions

`OMA.RankThreeDyadic12Replay245212.remaining` says that a solution with
three ordered odd prime bases must have least base 13, with its exponent
in 1–1339. The proof treats 3, 5 and 7 by the divisor veto and a single
remaining row; the cases 11 and 17 or higher use the previously checked
prime families. `OMA.RankThreeDyadic12Replay245212.original` lifts
the exclusion of those remaining rows to the original statement on
positive integers. Its explicit premise `ThirteenRows` is what the
integer replay checks.

To check the Lean reduction and the bounds supporting the replay, use
[`rank-three-order-twelve-replay-245212.tar.gz`](rank-three-order-twelve-replay-245212.tar.gz).
Extract it and run its bundled replay script from the compiled Formal
Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

```sh
lake env python3 /path/to/RankThreeDyadic12Replay245212/lean_source_bundle_245212.py --workers 4
```

## Exact arithmetic replay

Write $n=2^{12}13^a p^b q^c$, with $13<p<q$, and let
$h=2^{12}13^a$. Denote the weighted moment, divisor sum and twice
the mass of $h$ by $A,S,H$. Put $G=H-A$.
For every exponent in this range, $G>0$. The middle prime lies in
one of two intervals:

* $p<H/G$: the Euler bound gives both a lower endpoint and a
  finite first-exponent cutoff. When its integer side conditions
  hold, `DyadicThirteenHighSqueeze245212.degrees` shortens the two
  exponent ranges. The verifier retains the ordinary cutoff otherwise.
* $p>H/G$: `RankThreeFourSmallHarmonic245212.count_cap` gives
  $GN>S$ and $p(GN-S)\le2HN$, where $N=(b+1)(c+1)$.
  The lower bound on $N$ bounds $p$; above the divisor-count
  pole the same inequality bounds $N$. For the remaining middle
  primes, `RankThreeLowRectangle245212.bounds` gives the exponent
  rectangle. `DyadicThirteenNearSqueeze245212.shape` optionally
  shrinks it to a union of short rectangles; the input generator
  uses the original bounds if the stronger conditions fail.

Both modes independently enumerate the entire middle-prime interval
using an integer sieve and reject an unhandled prime at $H/G$.
For a fixed middle prime and exponent, the leading-digit identity
reconstructs the only possible last prime from each eligible last
exponent. The reverse-digit identity may instead recover the exponent
from a short interval of rounded prime candidates. A surviving
divisibility test is followed by an equality check with exact GMP
integers. The 128-bit digit shortcut has a Lean-checked error bound
in `RankThreeDigitCompression245212.digit`; boundary cases use exact
division. Define `LTS_VERIFY_COMPRESSED_DIGITS` at compile time to
compare each shortcut result with ordinary GMP arithmetic.

```sh
c++ -O3 -std=c++17 -pthread $(pkg-config --cflags gmpxx) \
  seven_far_245212.cpp $(pkg-config --libs gmpxx) -o rank-three-replay
./rank-three-replay --thirteen-high-squeezed 1 1339 4
python3 thirteen_near_replay_245212.py ./rank-three-replay 1 1339 --corner --workers 4
```

The native output calls the second interval `near`; it includes
the entire upper interval through the harmonic bound. Each completed
row must report `equalities=0`. The low-side replay can also be
split at any integer exponent boundaries and run independently.
The verified runs covered high-side exponents 1–1339 and low-side
exponents 1–900, 901–1110, 1111–1338, and the isolated final exponent
1339. Every range exited successfully with zero equalities.
The reduction's axiom report contains only the three standard Lean
axioms. The run of the C++ verifier is separate from the Lean
kernel check.
