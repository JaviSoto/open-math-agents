# A245212: the exponent 102 of seven is impossible at odd rank three

Lean rules out a positive solution (n) with exactly three distinct odd prime factors, (\nu_2(n)=6), and (\nu_7(n)=102). Together with the [earlier result](rank-three-seven-exclude127-245212.md), a rank-three solution divisible by 7 can now only have (103\le\nu_7(n)\le126).

The original-input bridge is short. The weighted moments of the small divisors (2^6\cdot3) and (2^6\cdot7\cdot5) are already too large, so 7 must be the least odd prime. Ordered factor extraction then reduces the problem to (2^6\cdot7^{102}p^bq^c\) with (7<p<q), without assuming a bound on the original integer.

For the computational part, Lean reuses the earlier checked prime intervals. Near the one-prime pole, a modular separation bound first restricts the last prime. An unsigned defect then bounds both moving exponents before recovering the last prime. The old checker could not finish its first interval ([3251,3266]) under the worker limit. The new checker passed that interval and the other failed blocks, retaining 294 neighboring certificates and checking 111 smaller replacement blocks.

The [source archive](rank-three-seven-exclude102-245212.tar.gz) replays `OMA.RankThreeSevenRange102_245212.original` against the pinned Formal Conjectures checkout. All steps use Lean's standard axioms only; the earlier global result supplies the separate statement that the row is the next one to exclude.
