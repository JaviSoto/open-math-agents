# The first million odd parts of prime-complete triples and quadruples

The odd part of $z$ is $z/2^{v_2(z)}$. Among entries of **all** prime-complete windows (with no bound on their starts), the following are exactly the odd parts up to one million:

| Width | Odd parts $\le10^6$ that occur |
|---|---|
| 3 | 1, 3, 5, 7, 9, 11, 15, 21, 25, 27, 49, 55, 99, 175, 221, 351, 441 |
| 4 | 1, 3, 5, 7, 9, 33, 63, 65 |

All occurrences are in the known starts: $1,2,3,4,5,8,14,20,48,54,98,350,440$ for triples and $1,2,3,4,5,7,63$ for quadruples. Thus a counterexample to Ken Clements' [A398139](https://oeis.org/A398139) or [A398140](https://oeis.org/A398140) must have odd part greater than one million **in every entry**. No restriction was placed on any power of 2.

## Finite residues, unbounded exponents

Let $A2^e$ be one member of an unlisted window and $A$ odd. Write $P$ for the largest prime in the window. By the [corrected 100-smooth-pair result and original-window filter](prime-complete-smooth-starts.md), $P\ge101$. For each prime $5\le q\le101$ not dividing $A$, the residue of $A2^e$ must be one of $\pm1,\pm2,\pm3$: $q$ divides some other window member. To test all $A\le10^6$, take $D=120$, $d=\gcd(q-1,D)$ and raise to $h=(q-1)/d$. The resulting value $A^h (2^h)^e$ depends only on $e\bmod d$ by Fermat. For each $q$ and $A\bmod q$ the [checker](check_prime_complete_odd_parts.py) makes a 120-bit mask of the compatible exponents. If $q\mid A$ the mask is unrestricted. Intersecting the masks over $q$ leaves four odd cofactors:

$$1,\quad3,\quad9851,\quad894179.$$

For the last two, the position-specific checks modulo the same primes leave no possibilities. For each width $k$, position $i\in\{0,\dots,k-1\}$ and $q\nmid2A$, list the exact exponents in one orbit of $2\bmod q$ for which $A2^e\equiv i-h\pmod q$ for some $0\le h<k$. Combine these residue lists recursively using the least common multiple of the periods, retaining all compatible lifts. This enumerates all exponents, without replacing them by a bounded scan.

The earlier [dyadic classification](prime-complete-dyadic-windows.md) treats $A=1$. At $A=3$ the exact tests through 101 eliminate every position except the last in a quadruple. There the period is $98,547,649,200$, with 12 allowed classes; the least strictly positive representative is $4,284,680,400$. Exponent zero would give a last entry 3 and a nonpositive start. Thus $e$ exceeds 6 and the first member is $3(2^e-1)$. [Bang–Zsigmondy](https://doi.org/10.1017/S1446788715000269) gives a prime factor of order $e$, so $P>e$. We can therefore tighten the sieve through 103. There are 12 classes modulo $1,675,310,036,400$, all divisible by $225$ and with no representative in $[1,8\cdot10^9]$.

For any prime $q\le e$ with $q\equiv89\pmod{240}$, both 2 and $-1$ are squares and 3 is a nonsquare modulo $q$. Since $z=3\cdot2^e$ is the last member and $q$ divides the quadruple, $z\equiv0,1,2$ or $3\pmod q$. Its quadratic character forces $z\equiv3$. Hence $2^e\equiv1$, and as $q-1$ is prime to $225=3^2 5^2$, $q\mid 2^{e/225}-1$. This implication, including the character evaluations from the actual progression and divisibility of the actual window, is verified by [PrimeCompleteOddPart.lean](PrimeCompleteOddPart.lean).

But [Bennett–Martin–O'Bryant–Rechnitzer, Theorem 1.2](https://arxiv.org/pdf/1802.00085), at modulus $240$ and $e\ge8\cdot10^9$, gives

$$\vartheta(e;240,89)\ge\frac{e}{64}-\frac{e}{160\log e}>\frac{3e}{320}.$$

The divisibility just proved gives $\vartheta(e;240,89)<e\log(2)/225<3e/320$, a contradiction.

## Independent check on the prime threshold

In fact $P\ge127$ for every unlisted start. [Craig Costello, B-SIDH, §5.3](https://eprint.iacr.org/2019/1145.pdf), reports the exhaustive solution of the $2^{30}$ Pell equations at smoothness 113, giving $38,632,316,754,147,847,668,001$ as the largest integer $x$ with $x-1,x+1$ both 113-smooth. Consequently the largest 113-smooth twin starts at $(x-1)/2=19,316,158,377,073,923,834,000$, below both the previously computed [CRT start floors](prime-complete-smooth-starts.md). The period-120 calculation with primes through 127 leaves just $1$ and $3$ immediately.

Clements' [subsequent search](https://github.com/kenatiod/A002072_Solver) reached smoothness 157. Its [program](https://github.com/kenatiod/A002072_Solver/blob/main/A002072_Solver.py) uses a positive adaptive search cap, and the archived [rank-37 output](https://github.com/kenatiod/A002072_Solver/blob/main/A002072_Solver_runs/smooth_r37.json) records exponent 30 for that cap. The flag `search_complete` for such a run does not alone establish a maximum beyond its cap. The proof above uses neither a global 157-smooth maximum nor the supplementary 113-smooth threshold.

Reproduce the complete modular enumeration with `python3 check_prime_complete_odd_parts.py` (Python standard library). The numerical enumeration and the analytical contradiction are separate from the Lean divisibility lemma.
