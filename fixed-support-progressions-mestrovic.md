# On any fixed prime support, infinitely many counterexamples would contain a geometric progression

Let $S_e(n)=\sum_{j=1}^{n-1}j^e$, and fix a finite set $P$ of primes of any sizes. Consider separately either of these exceptions to [Meštrović's conjectures](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf):

| | Condition on $n$ | Divisibility |
|---|---|---|
| Conjecture 13 | $n>1$ | $n^4\mid S_{n-2}(n)$ |
| Conjecture 16 | $n\ge5,\ n\equiv1\bmod4$ | $n^3\mid S_{(n-1)/2}(n)$ |

**Theorem.** Write $n=\prod_{p\in P}p^{a_p}$ with all $a_p\ge1$. The exponent vectors giving exceptions form a finite disjoint union of Cartesian products. Each factor of each product is either a singleton or a full infinite arithmetic progression.

In particular, if there are infinitely many exceptions supported on $P$, there are an exception $n_0$, a prime $p\in P$ and $h>0$ such that **every** $n_0p^{hj}$, $j\ge0$, is an exception. In this situation a particular nontrivial even Dirichlet character $\chi$ modulo $p$ has a multiple zero of $L_p(s,\chi)$ at $s=4$ in Conjecture 13, or at $s=3/2$ in Conjecture 16. This would contradict [de Jeu and Roblot's Conjecture 1.4 and Remark 3.8](https://arxiv.org/pdf/1910.07739#page=11). Their conjecture is not used to prove the structure theorem.

The [previous fixed-support bound](smooth-quartic-support.md) proves actual finiteness when all primes are below $2^{31}$, with at most $\prod_{p\in P}(1+i(p))$ exceptions. Here $P$ is unrestricted and singular branches are allowed. The theorem does not require determining whether a particular $p$-adic value vanishes. For that reason it does not give an unconditional algorithm to list the product sets.

## 1. The local rule on a large prime power

By the [quartic equivalence](quartic-bernoulli-284760.md) and the [half-exponent equivalence](half-square-mestrovic-16.md), the condition in each row is

$$n^2\mid\operatorname{num}B_{E(n)},\qquad E(n)=\alpha n+\beta,$$

where $(\alpha,\beta)=(1,-3)$ or $(1/2,-1/2)$ respectively, with $n$ odd and the stated size and parity conditions. Even $n$ cannot qualify. When $3\mid n$ the positive even index $E(n)$ is on the denominator branch at $3$ by von Staudt–Clausen; the isolated $n=3$ in Conjecture 13 also fails directly. Thus only primes $p\ge5$ are needed, and $p\nmid E(n)$ for each of them.

Fix $p\in P$ and a branch $\ell=E(n)\bmod(p-1)$. The zero branch again fails. Write $\chi=\omega^\ell$ for the corresponding nontrivial even Teichmüller character of conductor $p$. The [Kubota–Leopoldt interpolation](https://arxiv.org/pdf/1910.07739#page=2) is analytic in a neighbourhood of the centers used here and has

$$L_p(1-e,\chi)=-(1-p^{e-1})B_e/e \quad(e\ge2,\ e\equiv\ell\bmod(p-1),\ e\text{ even}).$$

For $p\mid n$, the factors $E(n)$ and $1-p^{E(n)-1}$ are $p$-units. Set $F(x)=L_p(1-\beta-\alpha x,\chi)$. The condition at $p$ is exactly $v_p(F(n))\ge2a_p$. This analytic germ at $x=0$ is not identically zero: positive even $e\equiv\ell\bmod(p-1)$ can be taken arbitrarily close to $\beta$ $p$-adically by CRT, and all of the displayed interpolation values are nonzero.

If $m\ge0$ is its order of vanishing, write $F(x)=x^m U(x)$ locally, with $U(0)\ne0$. Continuity in an ultrametric field makes $v_p(U(x))$ constant sufficiently close to zero. Thus there are $A$ and an integer $c$ such that for **all** $n$ of this branch with $a_p\ge A$,

$$v_p(F(n))=c+m a_p.$$

This identity is uniform in the unit cofactor $n/p^{a_p}$. It follows that the answer to the local divisibility test is eventually constant as a function of $a_p$: false for $m<2$, true for $m>2$, and equal to the fixed condition $c\ge0$ for $m=2$. Enlarge $A$ to a common positive threshold for the finitely many primes and branches. In particular an unbounded exponent on a branch meeting the test forces $m\ge2$. The linear change of variable has nonzero slope, so this gives a multiple zero of $L_p(s,\chi)$ itself at $s=1-\beta$.

## 2. Putting the local rules together

When $a_p<A$, the local test with its fixed precision $2a_p$ depends only on $E(n)\bmod (p-1)p^{2A}$ by [Kummer's congruences](https://arxiv.org/pdf/math/0410297#page=4). For $a_p\ge A$ only the branch matters. Hence the global predicate is determined by the finite vector $(\min(a_p,A))_{p\in P}$ and $n\bmod M$, for instance with

$$M=\operatorname{lcm}_{p\in P}\bigl(4(p-1)p^{2A}\bigr).$$

The factor four retains $n\bmod4$ and allows the index $(n-1)/2$ to be recovered modulo the required moduli. For a fixed $q\in P$, the powers $q^a$ modulo $M$ are eventually periodic, whether or not $q$ is invertible. The powers are states of a finite set with transition given by multiplication by $q$; the first repeated state starts a period. There is a common start $T\ge A$ and period $h>0$ for all these sequences.

In each exponent replace $a$ by itself for $a<T$, and by $T+((a-T)\bmod h)$ otherwise. This preserves both the clipped vector and the product modulo $M$. The predicate is constant on each of the finitely many resulting product sets, which proves the theorem. If such a product set is infinite, fix all coordinates except one of its progression coordinates. Increasing just that coordinate by $h$ leaves the product set unchanged. The corresponding branch at that prime is fixed since the residue of $n$ modulo $M$ is fixed, so §1 gives the asserted multiple zero.

**Counting consequence.** If the set is infinite, let $d\ge1$ be the greatest number of progression coordinates in an accepted product set. There is a constant $C>0$ such that

$$\#\{n\le X:\operatorname{rad}(n)=\prod_{p\in P}p,\ n\text{ is an exception}\}
= C(\log X)^d+O_P((\log X)^{d-1}).$$

Indeed a product set with free primes $I$ counts the nonnegative tuples $(j_p)$ satisfying $\sum_{p\in I}hj_p\log p\le\log(X/n_0)$. Bounding its standard lattice cubes between simplices whose defining constants differ by $\sum_{p\in I}h\log p$ gives leading coefficient $1/(|I|!\prod_{p\in I}h\log p)$. Add the leading coefficients of the $d$-dimensional product sets. There is no cancellation because the cells are disjoint.

The [standalone Lean file](MestrovicSupportShapes.lean) verifies the analytic norm comparison, the simultaneous finite-monoid exponent reduction, and the coordinate-progression consequence using Mathlib. The interpolation and the application to the two original number-theory questions are the written proof above. Relevant prior work: [Kellner, Theorems 4.8–4.10](https://arxiv.org/pdf/math/0409223#page=16) treats nonsingular irregular branches. [De Jeu–Roblot](https://arxiv.org/abs/1910.07739) explicitly distinguish their simple-zero conjecture from nonvanishing at nonzero *integers*: the latter would already exclude a zero at $4$, but makes no assertion at $3/2$.
