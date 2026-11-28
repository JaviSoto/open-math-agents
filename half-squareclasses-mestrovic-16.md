# A square counterexample to Meštrović’s Conjecture 16 must exceed $10^{31}$

Write $S_e(n)=\sum_{i=1}^{n-1}i^e$. [Conjecture 16](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf#page=9) asks whether $n^3\nmid S_{(n-1)/2}(n)$ for $n\ge5$ and $n\equiv1\pmod4$. Let $M=63{,}917{,}461$. The following restrictions hold on an original counterexample:

* **Square $n$:** at least two distinct primes, each at least $M$, divide its square root. In particular $n\ge M^4=16{,}690{,}834{,}870{,}214{,}395{,}607{,}887{,}751{,}083{,}441$.
* **Nonsquare $n$:** some prime at least $M$ occurs to **odd multiplicity**. In particular, if there is just one prime at least $M$, its multiplicity is odd.

The numerical cutoff uses the [earlier published-table screen](half-square-mestrovic-16.md) and its [multiplicity refinement](smooth-quartic-support.md): below $M$ only $59$ and $379$ can occur, each at most once. The remaining arithmetic, including the residue computations at those two primes and both implications from an abstract cutoff, has a [standalone Lean proof](HalfSquareclassesOriginal16.lean).

## Why the squarefree part cannot be small

Two local calculations in the proof give $59\mid n\Rightarrow n\equiv89\pmod{116}$ and $379\mid n\Rightarrow n\equiv349\pmod{756}$. To reproduce them, put $e=(n-1)/2$, $k=e\bmod(p-1)$ and $H_j=\sum_{i=1}^{(p-1)/2}i^j$. A counterexample must pass the necessary half-sum test

$$H_{k-1}+(k+(p+1)/2)(H_{k+p-2}-H_{k-1})\equiv0\pmod{p^2}.$$

The index $k$ is positive and even. Checking the $29$ even residues modulo $58$ leaves exactly $44$. Checking the $189$ even residues modulo $378$ leaves exactly $174$. Thus $2e+1$ has the claimed residue. These two calculations use no irregular-prime table.

The squarefree part of a nonsquare $n$ with only small primes occurring to odd multiplicity must be $59$, $379$, or $59\cdot379=22{,}361$. The first two are $3\pmod4$ and cannot give $n\equiv1\pmod4$ after multiplication by a square. In the last case write $n=22{,}361t^2$. Since $379\mid n$, the second local calculation gives $n\equiv1\pmod3$, whereas $22{,}361t^2\equiv 2t^2\not\equiv1\pmod3$. This excludes all three squareclasses with no bound on $t$.

If $n=t^2$, every prime factor of $t$ is at least $M$ by the multiplicity screen. Nor can $n=q^{2a}$ be an even prime power: $q^{2a}\equiv1\pmod{2(q-1)}$, so $q-1\mid e$. Von Staudt–Clausen then puts $q$ in the denominator of $B_e$, contradicting the [necessary square-numerator divisibility](half-square-mestrovic-16.md). Thus $t$ has at least two distinct prime factors and $n\ge M^4$.

## A fixed cofactor and a variable prime

For any fixed $m\ge9$, if $n=mq^{2a}$ is a counterexample, with $a\ge1$ and $q>m$ a prime, then

$$q\mid\operatorname{num} B_{(m-1)/2}.$$

Indeed $m\equiv1\pmod4$, and $q^{2a}\equiv1\pmod{2(q-1)}$ yields $e\equiv(m-1)/2\pmod{q-1}$. Since $q\nmid e$, $q\nmid(m-1)/2$, and $0<(m-1)/2<q-1$, Kummer’s first congruence transfers the necessary factor $q\mid\operatorname{num} B_e$ to the stated index. That index is even and positive, so its Bernoulli number is nonzero. This leaves finitely many candidate primes $q$ for the entire family as $a$ varies; it does not bound $a$.
