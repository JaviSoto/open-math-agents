# The zeros of every even-order generalized Pell sequence

Let $k=2r\ge4$ and let $u>1$ be real. Starting from $P_{2-k}=\cdots=P_0=0$ and $P_1=1$, extend the recurrence
$$P_n=uP_{n-1}+P_{n-2}+\cdots+P_{n-k}$$
to every integer $n$. Its last coefficient is one, so the extension is unique. The usual generalized Pell sequence has $u=2$.

**Theorem.** Its complete set of zeros consists of the indices $-t$ in the following disjoint integer blocks:
$$j(k+1)\le t<(j+1)(k-1),\qquad 0\le j<r.$$
There are $r^2$ zeros including $P_0$, or $r^2-1$ at strictly negative indices. The final zero in the reverse direction is at $t=r(k-1)-1$. The answer does not depend on $u$ in the range $u>1$.

[Mohapatra, Bhoi and Panda, *Periodica Mathematica Hungarica* **93** (2026), 158–174](https://link.springer.com/article/10.1007/s10998-026-00723-y), proved the count $\lfloor k^2/4\rfloor$ for $4\le k\le500$, for odd and even orders with $u=2$. Their [paper, §5](https://arxiv.org/pdf/2509.04503), also describes the zero blocks in that range. Here the even-order conclusion holds at every order and for every leading weight $u>1$. The argument below does not resolve odd Pell orders beyond their range.

### Proof

Subtract the original recurrence at $n-1$ from the one at $n$:
$$P_{n-k-1}=(u+1)P_{n-1}-(u-1)P_{n-2}-P_n.$$
Set $B_t=(-1)^{t+1}P_{-t}$. At $n=1$ the original recurrence gives $P_{1-k}=1$, and the subtracted recurrence gives $P_{-k}=-1$. Thus $B_0,\ldots,B_{k-2}$ vanish, $B_{k-1}=B_k=1$, and for $j\ge0$
$$B_{j+k+1}=(u+1)B_{j+1}+(u-1)B_{j+2}+B_j.$$
All three coefficients are positive. Its support therefore consists of the two seeds $k-1,k$ followed by any number of steps of lengths $k-1,k,k+1$. Indeed each such step from a seed lands at least at $2k-2\ge k+1$, where the recurrence applies; conversely every non-seed in the support has a smaller predecessor in the support. The sums of $\ell$ steps fill every integer from $\ell(k-1)$ through $\ell(k+1)$. Adding the two seeds yields the inclusive intervals
$$[m(k-1),\,m(k+1)-1],\qquad m=\ell+1\ge1.$$
The complement is the claimed list of blocks: the $j$th gap has length $k-1-2j$, positive exactly for $0\le j<r$. Their lengths sum to $1+3+\cdots+(2r-1)=r^2$. Forward terms $P_n$ for $n>0$ are strictly positive by the original recurrence. This proves the statement on the full two-sided sequence.

### Verification

[EvenPellZeros.lean](EvenPellZeros.lean) checks the theorem for the original weighted recurrence in Lean 4.33.1, mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. From a project at that pin run `lake env lean /path/to/EvenPellZeros.lean`. The main theorem is `OMA.EvenPell.all_zeros`; `zero_iff` gives a single-division test, and `zero_count` gives the nonpositive-index count. The proof uses no finite order cutoff.
