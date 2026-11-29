# Least odd prime 11 above dyadic order ten in A245212

There is no solution of the A245212 divisor equation of the form
`2^k · 11^a · q^b · r^d`, where `k ≥ 11`, `11 < q < r` are primes and all three odd exponents are positive. The bounds below follow from the original equality. The final calculations use Python integers and GMP. The accompanying Lean archive certifies the reduction for the difficult prefix and excludes its nearest prime outright; the archive does not claim a Lean replay of all three numerical searches.

Write `W(n) = Σ_{u|n} u τ(u)`. For a cofactor `h` put `A=W(h)`, `S=σ(h)`, `H=2hτ(h)`, and `G=H−A`. At a solution the equation is `W(n)+σ(n)=2nτ(n)`. Multiplicativity applies to each pair of coprime factors.

## The 29 prefixes

The normalized weighted moment of any prime power increases with its exponent. When the moment of the prefix is already too large, adding the remaining factors cannot give equality. The Lean theorem `RankThreeLeastElevenHigh245212.support` gives the following complete table:

| Dyadic exponent k | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | ≥22 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Largest possible exponent a | 11 | 5 | 3 | 2 | 2 | 1 | 1 | 1 | 1 | 1 | 1 | none |

For the 28 prefixes other than `(11,11)`, use the two-free-prime bounds. Writing `C=(b+1)(d+1)`, the cofactor inequalities give

```
2Gq > A,     GC > S,      q(GC−S) ≤ 2HC.
```

In particular `q ≤ 2HL/(GL−S)` for `L=max(4,⌊S/G⌋+1)`. For each prime in that interval, let `J=qG−H`. None has `J=0` (the replay tests this explicitly). For `J<0` the strict weighted moment bounds `b+1 ≤ 2A/(−J)`; the divisibility bound on the last exponent and the last-prime digit complete the check. For `J>0` split at `r=1+⌊2Aq/J⌋`. Up to that bound, `RankThreeFourSmallCut245212.horizon_sound` bounds the shorter exponent when `Aqr>H(q−1)(r−1)`; otherwise `RankThreeFourSmallBounds245212.under_pair` bounds the last exponent. Above the split both `b≤4S(q−1)/J` and `d≤2(A+S(q−1))/A`. Thus the last prime itself never needs an assumed global cutoff. The replay covered 13,732 middle primes, 655,420 finite prime pairs, and 3,650,023 far-case exponent pairs. It found no equality.

## The prefix 2¹¹·11¹¹

Here `A=168275719170202986`, `S=1285186420266840`, `H=168283670806462464` and `G=7951636259478`. The initial inequalities give `q≥10582`, `C≥162`, and `q≤18304883`. For `162≤C<180` there are just 36 unordered exponent pairs. Each is impossible modulo at least one of 4, 5, 7, 8, 16, 27, 32 or 64: every pair of unit residues fails the moment identity. Both primes exceed 64. The kernel checks every residue in every table and permits either order of the exponents. Now `C≥180` gives `q≤414639`. Whenever `qG>2H`, we also have `C≤⌊qS/(qG−2H)⌋`. The largest-prime exponent bound gives `d≤b+23`.

For `q≤50000`, the companion moments and integer separation show `d≤460`, `b≤14d+10`. The first-prime pole is at `H/G≈21163.4`; we need more than its distance from the nearest integer. A zero in the affine leading denominator also requires `q∣(b+1)`, `(H−qG)(q−1)<A`, and `(qG−H)(d+1)<S`. Hence `21160≤q≤21245`. None of the primes in this interval has `q−1∣(d+1)A` for any admissible `d`, the additional requirement for that denominator to vanish. At the nearest prime 21163 a separate kernel proof bounds `b≤1542`, `d≤192` and checks every last digit, with no solution.

To describe the exact moderate-range calculation, let `u=q−1`, `B=b+1`, and `E=d+1`. The affine terms are

```
N(B)=q[dA(Bu−1)+Su],       D(B)=Eu(qG−H)B+q(EA−Su).
```

For `b≥25`, the threshold in `AffinePrimePair245212.choices` has been met: at a solution `D(B)>0` and the only choices for the last prime are `⌊N(B)/D(B)⌋` and its successor. Where the denominator is positive the ratio is monotone or constant, because both forms are affine. Its extrema on an interval occur at the endpoints. Splitting intervals or checking all integer candidates between these extrema therefore misses no prime. For each odd candidate `r>q` the condition `q∣W(hr^d)+σ(hr^d)` is checked first. If it passes, the reverse digit at the odd prime `q` recovers `b+1` exactly, and the code compares the original integer moments. For `b<25` it uses the ordinary last digit directly.

For `q≥50000`, the length-product ceiling alone suffices. For each possible `(q,b,d)` set `m=hq^b`, and write `A'=W(m), S'=σ(m), H'=2mτ(m)`. At a solution `D'=(d+1)(H'−A')−S'>0`, `r=⌈(dA'+S')/D'⌉` and `r∣A'+S'`. Each survivor is tested in the original identity. In both ranges composite last bases may also reach the final test; this only enlarges the search.

| Range of q | Primes | Eligible exponent pairs | Outcome |
| --- | ---: | ---: | --- |
| 10,582–50,000 | 3,843 | 4,374,978,517 | 13,394 in-range reverse-digit recoveries; zero equalities |
| 50,000–414,639 | 29,832 | 5,517,739 | 80 divisibility survivors; zero equalities |

## Replay

Extract the arithmetic source bundle and run `python3 least_eleven_replay_245212.py` inside it. This needs Python 3.10 or later, a C++17 compiler, GMP with C++ bindings and `pkg-config`. It builds the moderate-range program in a temporary directory, prints one summary per search, and exits nonzero if an equality is found. To replay one prime with the slower direct method, compile the C++ source as documented at its top and pass the prime twice, followed by `direct`.

The separate Lean bundle contains `OMA.RankThreeLeastElevenFullDomain245212.original`, the support table, the closest-prime proof, and their dependencies. Its README gives the command for the pinned Formal Conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its original-input theorems use only propositional extensionality, classical choice and quotient soundness. The order-ten case has a separate [full kernel proof](rank-three-order-ten-exact-kernel-245212.md).
