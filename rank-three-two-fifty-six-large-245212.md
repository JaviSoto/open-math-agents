# Exact dyadic order eight and least odd prime at least eleven

Let \(n>0\) have exactly three distinct odd prime factors, all at least
eleven, and \(v_2(n)=8\). Then \(W(n)+\sigma(n)\ne2n\tau(n)\), where
\(W(n)=\sum_{d\mid n}d\tau(d)\).

Write the odd primes as \(p<q<r\). The necessary Euler inequality is
\(4608(p-1)(q-1)(r-1)\le4097pqr\). It implies \(p\le25\) and \(q\le89\).
There are 570 possible triples among the bounded prime pairs, with
\(r\le1384\). Each is tested with all three exponents free, by first
choosing one of the shortest exponents and using the last-prime
divisibility test on the remaining two. In a block of four consecutive
candidate primes, the verifier tests every integer between the two
endpoints and skips only proven composites.

The other twelve ordered pairs allow unbounded \(r\): \(p=11\) with
\(q\in\{13,17,19,23,29,31,37,41,43\}\), or \(p=13\) with
\(q\in\{17,19,23\}\). For each, beyond explicit thresholds on both
of its exponents the normalized prefix already exceeds its allowed
value. Check each smaller exponent with the third prime unrestricted.
The tightest pair is \((11,43)\). Two of its anchored powers, \(11^{76}\)
and \(43^{18}\), are handled by the same bilinear interval and modular
power argument as in the [order-seven proof](rank-three-one-twenty-eight-large-245212.md).
These cases involve 10,786 and 2,089 possible middle exponents.

All 210 ordinary Lean modules passed the pinned 4.33.1 kernel. The final
theorem `OMA.RankThreeTwoFiftySixLarge245212.original` assumes only
positivity, the exact factorization at 2, the odd rank and the lower
bound on its odd primes. Importing that proof in a separate module
reported only `propext`, `Classical.choice` and `Quot.sound`.
The theorem covers arbitrarily large integers and does not assert the
full OEIS conjecture.

To reproduce the 514,169-byte original-import source in the research
workspace:

```sh
python3 rank_three_power_source_245212.py --k 8 --fast --tensor RankThreeTwoFiftySixLargeResearch245212.lean
python3 rank_three_eight_join_245212.py RankThreeTwoFiftySixLargeResearch245212.lean --out /private/tmp --jobs 5
```

SHA-256: `ff9aee2028063d6dbae3787eee2afe074623586dbd3028dab58dfed94c4d952a`.
The first command writes the complete single-import proof. The second
checks the same declarations in dependency order and emits
`Order8CheckedResult.olean`; it does not trust Python's numerical output.
Add `--isolated` to put the optimized arithmetic helpers in a dedicated
namespace and export `OMA.RankThreeCompatibleEight245212.original` for
use alongside earlier order-specific modules.
