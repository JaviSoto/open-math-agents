# When both Meštrović cubic power sums vanish

Write $S_j(n)=\sum_{a=1}^{n-1}a^j$. Suppose $n\ge2$ and

$$n^3\mid S_{n-2}(n),\qquad n^3\mid S_{(n-1)/2}(n),$$

where division in the exponent is rounded down. **Every prime divisor of $n$ exceeds $2^{31}$.** Thus a composite solution exceeds $2^{62}=4{,}611{,}686{,}018{,}427{,}387{,}904$, with no restriction on its factorization. A prime solution exceeds $100{,}000{,}000{,}003$. These conclusions concern the intersection of [Meštrović’s full- and half-exponent tests](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf); solutions of an individual test can be much smaller.

## The shared index

The original full-exponent divisibility forces $n$ odd and $n\mid\operatorname{num}B_{n-3}$ for $n\ge11$. If $n\equiv3\pmod4$, the half-exponent test forces $n\mid\operatorname{num}B_e$ for $e=(n-3)/2$. If $n\equiv1\pmod4$, it forces $n^2\mid\operatorname{num}B_e$ for $e=(n-1)/2$. The two conditions were established separately; here the constraint comes from imposing both at the **same** prime factor. The inputs $2\le n<11$ fail the two tests together by direct calculation.

Fix $p\mid n$. It is odd, and $p=3$ would occur in the denominator of $B_{n-3}$ by von Staudt–Clausen. For $p\ge5$ the two indices $e,n-3$ are prime to $p$, so transferring their numerator divisibility to the first order simply reduces each index modulo $p-1$. Write $k=e\bmod(p-1)$. The index $0$ is impossible by von Staudt–Clausen, and $2$ by $B_2=1/6$. Both $k$ and the following second residue must therefore be irregular indices at $p$:

| $n\bmod4$ | Second index modulo $p-1$ |
|---|---|
| $3$ | $2k$ |
| $1$ | $2k-2$ |

We made this comparison separately in each of the **105,097,564 prime records** of the [Hart–Harvey–Ong survey](https://doi.org/10.1090/mcom/3211), which contains **52,531,027 irregular pairs** at primes below $2^{31}$. A single-index record cannot contribute: equality of the two residues would force $k=0$ or $k=2$, respectively. No doubled index occurs. Exactly two shifted doubled indices occur: $(p,k,2k-2\bmod(p-1))=(157,110,62)$ and $(1151,968,784)$.

## Ruling out the two remaining primes

For the $n\equiv1\pmod4$ branch, write $H_j=\sum_{a=1}^{(p-1)/2}a^j$. The second-order test at $p$ requires

$$H_{k-1}+\bigl(k+(p+1)/2\bigr)(H_{k+p-2}-H_{k-1})\equiv0\pmod{p^2}.$$

The original exponent $e=(n-1)/2$ satisfies $2e\equiv-1\pmod p$. Writing $e=k+j(p-1)$ gives $j\equiv k+(p+1)/2\pmod p$; the order-two half-sum recurrence then gives the displayed test. The table contains the raw half sums modulo $p^2$; $s,t$ are their respective quotients by $p$ modulo $p$.

| $p$ | $k$ | $H_{k-1}$ | $H_{k+p-2}$ | $s$ | $t$ | $2s+(2k+1)(t-s)\bmod p$ |
|---:|---:|---:|---:|---:|---:|---:|
| 157 | 110 | 22,294 | 19,625 | 142 | 125 | 138 |
| 1,151 | 968 | 9,208 | 372,924 | 8 | 324 | 927 |

Both residues are nonzero. This proves the prime-divisor and composite bounds, since $2^{31}$ is not prime. For a prime solution the full test requires a Wolstenholme prime. The [survey through $10^{11}$](https://arxiv.org/abs/2101.11157) found only $16{,}843$ and $2{,}124{,}679$, already excluded here; the [first prime above that survey](first-post-survey-prime-284760.md) also fails the full test.

## A Bernoulli gcd at every even index

Let $D_t$ be the absolute numerator of the **reduced fraction** $B_t/t$, for any positive even $t$. The same census gives the following statements without any upper bound on $t$:

* $\gcd(D_t,D_{2t})$ has no prime factor below $2^{31}$.
* The only possible prime factors below $2^{31}$ of $\gcd(D_t,D_{2t-2})$ are $157$ and $1151$. The first occurs if and only if $t\equiv110\pmod{156}$; the second occurs if and only if $t\equiv968\pmod{1150}$.

Indeed, by the order-one Kummer correspondence ([Kellner, Remark 2.2](https://arxiv.org/pdf/math/0409223#page=3)), a prime $p$ divides $D_t$ exactly when $t\bmod(p-1)$ is one of its irregular indices. This formulation remains valid when $p\mid t$ because the index is divided out *before* the numerator is taken. The prime $2$ never divides such a numerator by von Staudt–Clausen. Applying the correspondence at both indices gives exactly the two joins above. This result describes prime support, not multiplicities.

## Reproducing the calculation

Download the authors’ [two-billion archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). Place [the scanner](simultaneous_indices_mestrovic.py) beside the [table reader](missing_squareclasses.py), then run:

```sh
python3 simultaneous_indices_mestrovic.py twobillion.tar.bz2
```

The reader authenticates `twobillion/indices.txt` against its published MD5 `1058f8add5f70c71d578c7cd87e00a7e`; the scan also checks order, totals and last prime. Its complete output after the totals is `16 157 110 62` and `16 1151 968 784`. The digits in the second table can be checked independently by summing `pow(a,j,p*p)` for `a` from $1$ to $(p-1)/2$.

The [standalone Lean file](JointIrregularOriginalMestrovic.lean) imports `Mathlib`. It proves the reduction from both original sums, computes the two second-order obstructions within Lean, and derives the divisor and composite bounds from the explicitly stated first-order census. The finite HHO table scan and the final general divided-Bernoulli corollary are outside Lean. To check the file in the pinned formal-conjectures checkout, run `lake env lean /absolute/path/to/JointIrregularOriginalMestrovic.lean`.
