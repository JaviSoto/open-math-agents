# No nonsquare quartic solution with squarefree part below 163,577,857

Write $n=d t^2$ with $d$ squarefree and $t\ge1$. If $1<d\le163{,}577{,}856$, then $n$ fails both of the following tests on their respective domains, **with no upper bound on $t$**:

* [Meštrović’s Conjecture 13](https://oeis.org/A284760): $n$ odd, $n\ge5$, and $n^4\mid\sum_{a=1}^{n-1}a^{n-2}$.
* [Meštrović’s Conjecture 16](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf#page=9): $n\ge5$, $n\equiv1\pmod4$, and $n^3\mid\sum_{a=1}^{n-1}a^{(n-1)/2}$.

The previous [squareclass bound](half-squareclasses-mestrovic-16.md) used the first missing prime in the electronic [Buhler–Harvey table](https://people.reed.edu/~jpb/bernoulli/), $M=63{,}917{,}461$. The authors’ file contains repeated prime records and lacks exactly the following primes, as a comparison against the independently tabulated [Hart–Harvey–Ong indices](https://doi.org/10.1090/mcom/3211) establishes:

| Open interval containing all the missing primes | Number missing |
|---|---:|
| $(63{,}917{,}459,64{,}984{,}571)$ | 59,200 |
| $(153{,}567{,}563,153{,}660{,}863)$ | 5,000 |

Every prime outside those intervals through $39\cdot2^{22}=163{,}577{,}856$ occurs in the file. The verifier also compares the full list of irregular indices at every covered prime, removing duplicates before that comparison.

## Why only 5,654 missing pairs need a new computation

At a covered prime, the two recorded half-sums and the [direct checks on the exceptional rows](quartic-bernoulli-284760.md) allow only $6263$ for test 13, and [only $59,379$](half-square-mestrovic-16.md) for test 16. In a nonsquare solution, those primes alone cannot form $d$. For test 13 the only such candidate is $6263t^2$, whereas its required congruence $n\equiv3289\pmod{6262}$ gives $t^2\equiv3\pmod{31}$, which is impossible. For test 16, $59t^2$ and $379t^2$ fail modulo four, and $22361t^2$ fails modulo three as shown in the earlier squareclass proof.

Thus some missing prime $p\ge M$ divides $d$. Neither a second missing prime nor an allowed covered prime can divide $d$, since already $59M>163{,}577{,}856$. Hence $d=p$. A necessary first-order condition at $p$ is that the corresponding even index $k$ be irregular. The original input $n=pt^2$ forces

| Test | Necessary congruence for the odd square $t^2$ |
|---|---|
| 13, $k=(n-3)\bmod(p-1)$ | $t^2\equiv k+3\pmod{p-1}$ |
| 16, $k=((n-1)/2)\bmod(p-1)$ | $p\equiv1\pmod4$, $t^2\equiv p(2k+1)\pmod{2(p-1)}$ |

The second line uses $p^2\equiv1\pmod{2(p-1)}$. At each odd prime power dividing the modulus, a nonzero residue is a square exactly when its valuation is even and its unit part is a quadratic residue; zero always passes. Modulo $2^a$ an odd square is precisely a residue equal to $1$ modulo $2^{\min(a,3)}$. CRT combines the tests.

HHO records 32,284 irregular pairs at the missing primes. For test 13 the square condition retains 4,283 pairs on 4,065 primes. For test 16 it retains 1,586 pairs on 1,527 primes. **Their union has 5,654 pairs** (215 shared). We recomputed the two half-sum digits of every pair in this union. None passes either second-digit test.

## Digit calculation

For an irregular pair $(p,k)$ let $H_e=\sum_{1\le x\le(p-1)/2} x^e$. The published digits are $s=H_{k-1}/p$ and $t'=H_{k+p-2}/p$ modulo $p$ (the prime divides both sums). A necessary test is $s+(k+3)(t'-s)=0$ for 13 and $2s+(2k+1)(t'-s)=0$ for 16, both modulo $p$. The [standalone Lean proof](IrregularDigitReplayOriginal.lean) connects the two original divisibilities to the lifted sums below and checks using the three standard axioms. The numerical tables are separate computations.

For each $x$, put $X=x^p\bmod p^2$ and use its representative $X=x+pT_x$. Define $A=p^{-1}\sum X^{k-1}\pmod p$ and $C=\sum T_x x^{k-2}\pmod p$ over the same half interval. Since $(X-x)^2\equiv0\pmod{p^2}$, Taylor expansion gives $s=A-(k-1)C$, while $x^{k+p-2}-x^{k-1}=(x^p-x)x^{k-2}$ gives $t'=s+C$. For speed, the program visits the pairs $\{x,-x\}$ using the first $(p-1)/2$ powers of a verified primitive root. It advances $X$ and $X^{k-1}$ multiplicatively modulo $p^2$, storing each as its two base-$p$ digits; $x^{k-2}$ advances modulo $p$. Reflecting $x$ to $p-x$ changes $X$ to $-X$ and $T_x$ to $-1-T_x\pmod p$. The verifier compares both digits with direct integer powers on small controls and with published records including $p=63{,}910{,}069$.

## Reproduction

Download [To163.gz](https://people.reed.edu/~jpb/bernoulli/To163.gz) and [twobillion.tar.bz2](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). Use Python 3.11 or later and a C++17 compiler supporting unsigned 128-bit integers:

```sh
python3 missing_squareclasses.py To163.gz twobillion.tar.bz2 --rows /tmp/selected-rows.txt
c++ -O3 -std=c++17 irregular_half_digits.cpp -o /tmp/irregular_half_digits
python3 certify_missing_digits.py /tmp/irregular_half_digits /tmp/selected-rows.txt --workers 4
```

The [coverage and square test](missing_squareclasses.py) checks the uncompressed source MD5 values, respectively `a9b0eb7c97a5e9d2163936ea145d70a6` and `1058f8add5f70c71d578c7cd87e00a7e`. The ordered four-column input has SHA-256 `76a4d893bbb85cc16b80944c9e7784b87469ea18300bf042178dc922c2f3eeea`. The [digit calculator](irregular_half_digits.cpp) and [verification driver](certify_missing_digits.py) produce SHA-256 `87d3161c378d05f08d1ce62165a92b0d22d8c98f804db138cdd906f3e441aa95` over all 5,654 six-column output rows and print `C13 [] C16 []`. To check the algebraic reduction separately, run `lake env lean /absolute/path/to/IrregularDigitReplayOriginal.lean` in the LeftToSolve pinned checkout.

The [first-prime check beyond the Wolstenholme survey](first-post-survey-prime-284760.md) is independent of these two tables and of the bound on $d$.
