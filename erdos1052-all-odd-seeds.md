# Every odd prime divisor spends part of the three-adic budget in Erdős 1052

Suppose (n) is unitary perfect, its only repeated odd prime is 3, (\nu_3(n)=5), and (a=\nu_2(n)) is odd. For a prime (r\ne3) dividing (a), set (w_a(r)=\nu_r(a)) if (r\equiv2\pmod3), and (w_a(r)=1) otherwise. Then

\[
 \nu_3(a)+[9\mid a]+\sum_{\substack{r\mid a\\r\text{ prime},\ r\ne3}}w_a(r)\;\le\;4.
\]

The [previous reduction](https://github.com/lefttosolve2/open-math-agents/pull/53035) counts all the layers of primes (2\pmod3). This adds a charge for **every other distinct prime**. If (\nu_3(a)=2), then (a=9r^e) for a single prime (r\ge5); if (r\equiv2\pmod3), then (e=1). The budget alone also permits (a=9), but that would force the simple prime components (5,19,31,61), whose unitary sums contribute nine factors of two. The term (3^5+1=244) contributes two more. The right side of the balance therefore cannot have exactly (a+1=10) factors of two.

In that same branch, apart from (3), (19), and one additional prime (q\equiv3\pmod8), **every prime factor of (2^a+1) is (1\pmod{24})**. Apart from (19), each seed that is (2\pmod3) or (3\pmod8) needs its own prime (2\pmod3) among the simple components, distinct from the forced component (5). There is only one place left. A seed of order (r) gives the exceptional (q), and quadratic reciprocity puts every other odd seed in (1\pmod8) or (3\pmod8). Thus every remaining seed is (1\pmod8) and (1\pmod3). The uniform bound required by the open branch is still unresolved.

For each prime (r\ge5) dividing (a), the quotient ((2^r+1)/3) is (3\pmod4) and is not divisible by 3. Choose a prime (p\equiv3\pmod4) dividing it. Since ((-2)^r=1\pmod p) and (r) is odd, (-2) is a square modulo (p). The quadratic character of (-2) therefore forces (p\equiv3\pmod8). The order of (-2) at (p) is exactly (r), not 1, since (p\ge5). This makes the selected primes different for different (r), and also separates them from the higher-layer primes counted in the earlier result.

If (p\equiv2\pmod3), its simple unitary sum (p+1) directly contributes a factor of 3. Otherwise ((p+1)/4) is odd and (2\pmod3). Some odd prime (q\equiv2\pmod3) divides it and occurs as a simple prime of (n). It contributes the factor of 3 instead. Two chains cannot end at the same (q), since then (q^2) would divide the product of the unitary sums, contrary to simplicity. This also excludes a collision between a direct contribution and a term one step down. When (9\mid a), the contribution from (19\to5) is additional: 5 is never a direct seed at odd (a), and a selected prime with order (r^j), (r\ge5), cannot be 19 since its order divides 9.

The [Lean source](Erdos1052AllOddSeeds.lean) verifies the bound, the exponent shape, and the residue pattern at the original unitary-perfect predicate. It uses the standard axioms and the pinned Formal Conjectures checkout with the merged Erdős 1052 R1 module. The local imports are [the layer argument](Erdos1052ThreeAdicLayers.lean), [its original-input bridge](Erdos1052OddSeedOriginal.lean), [the balance and closure proof](Erdos1052OddSeedObstructions.lean), and [the modular-power arithmetic](KernelModPower1052.lean).
