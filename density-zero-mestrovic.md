# Almost every integer fails Meštrović’s four power-sum tests

Let $B_j$ be the Bernoulli numbers and write $N_j=|\operatorname{num}B_j|$. For fixed positive integers $A,B$, consider

$$\mathcal E_{A,B}=\{u\ge1:\operatorname{rad}(Au+B)\mid N_{2u}\},$$

where $\operatorname{rad}$ is the product of the distinct prime factors. **For every $\varepsilon>0$, a periodic set of density below $\varepsilon$ contains $\mathcal E_{A,B}$.** In particular $\mathcal E_{A,B}$ has natural density zero. The condition already fails for almost every $u$ when each prime is tested only once.

For [Meštrović’s Conjectures 12, 13, 15, 16](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf#page=8), put $S_k(n)=\sum_{i=1}^{n-1}i^k$. The theorem covers **all integers passing the four divisibility tests**, including the primes that Conjectures 12 and 15 predict should pass. Finitely many starting values do not affect the result.

| Conjecture | Condition | $n$ | Necessary Bernoulli divisibility |
|---|---|---|---|
| 12 | $n^3\mid S_{n-2}(n)$ | $2u+3$ | $n\mid N_{2u}$ |
| 13 | $n^4\mid S_{n-2}(n)$ | $2u+3$ | $n^2\mid N_{2u}$ |
| 15 | $n^3\mid S_{(n-1)/2}(n)$, $n\equiv3\pmod4$ | $4u+3$ | $n\mid N_{2u}$ |
| 16 | $n^3\mid S_{(n-1)/2}(n)$, $n\equiv1\pmod4$ | $4u+1$ | $n^2\mid N_{2u}$ |

The [cubic reductions](cubic-tests-284759.md), [quartic reduction](quartic-bernoulli-284760.md), and [half-exponent square-numerator reduction](half-square-mestrovic-16.md) give these necessary conditions; even $n>2$ already fails the full-exponent tests. Under $u\mapsto Au+B$, a union of $s$ classes modulo $L$ maps into $s$ classes modulo $AL$, and finitely many exceptions also have arbitrarily small periodic covers. All four sets therefore have upper Buck density zero, hence natural density zero. This is compatible with the known composite counterexamples to Conjecture 12 and with the [prime example for Conjecture 15](half-cubic-prime-284759.md), which satisfies the predicted prime condition.

## Proof

For an odd prime $p$, set $h_p=(p-1)/2$. Let $I_p$ consist of the residues $j\in\{1,\ldots,h_p-1\}$ for which $p\mid N_{2j}$. Two classical facts suffice:

1. If $p\nmid 2AB$, $p\mid Au+B$ and $p\mid N_{2u}$, then $u\bmod h_p\in I_p$. Indeed $p\nmid 2u$. If $h_p\mid u$, von Staudt–Clausen instead places $p$ in the denominator. Otherwise the first Kummer congruence for $B_{2u}/(2u)$ reduces to the unique even index $2j$ in $[2,p-3]$; $2j$ is a unit modulo $p$. See [Kellner, §2](https://arxiv.org/pdf/math/0409223#page=3).
2. For all sufficiently large $p$, $|I_p|\le 2h_p/3$. In fact Vandiver’s divisibility $p^{|I_p|}\mid h_p^-$ for the first factor of the cyclotomic class number, and Carlitz’s bound for $h_p^-$, give $|I_p|\le(1/4+o(1))p$. Both inequalities and the original references are given in [Seki, proof of Proposition 5](https://math.colgate.edu/~integers/y22/y22.pdf#page=11). No assumption about the distribution of regular primes is needed.

Start with a residue class $u\equiv b\pmod L$, $L\ge1$. Choose a finite block $P$ of sufficiently large primes $p\equiv-1\pmod{4L}$, none dividing $AB$, such that $H=\sum_{p\in P}1/p\ge1$. Such a block exists by Dirichlet’s divergence of the reciprocal-prime sum in each reduced residue class, applied with this one fixed modulus. For these primes $h_p\equiv-1\pmod{2L}$, so $h_p$, $p$ and $L$ are pairwise coprime.

Use uniform counting over a common period of $L$ and the numbers $p h_p$ for $p\in P$, conditioned on $u\equiv b\pmod L$. Let $Y$ count the $p\in P$ dividing $Au+B$, and let $X$ count those that also have $u\bmod h_p\notin I_p$. By the first fact, $X>0$ excludes $u$. CRT makes the divisibility condition at $p$ one class of measure $1/p$ and makes $u\bmod h_p$ uniform independently of that condition. Thus $\mathbb E X\ge H/3$. For distinct $p,q$, the two *divisibility conditions* have joint measure $1/(pq)$. Since $0\le X\le Y$, this gives

$$\mathbb E X^2\le\mathbb E Y^2=H+2\sum_{p<q\in P}\frac1{pq}\le H+H^2.$$

Applying Cauchy–Schwarz to $X\mathbf1_{X>0}$ yields $\Pr(X>0)\ge H^2/[9(H+H^2)]\ge1/18$. No independence between the two irregular-index conditions was used.

The block is the same for every $b$. Consequently each residue class of any periodic cover of $\mathcal E_{A,B}$ can be replaced by a union of classes of the common period retaining at most $17/18$ of its density. Starting with all integers and repeating $j$ times produces a cover of density at most $(17/18)^j$. The moduli are fixed at each individual application of Dirichlet’s theorem; no prime-number theorem uniform in the successive moduli is used. This proves the assertion.

The density argument above is a paper proof. The underlying power-sum reductions were separately checked in Lean.
