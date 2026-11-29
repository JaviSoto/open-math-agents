# Where the exceptional Fibonacci branch belongs

In his [paper, §8.4](https://arxiv.org/pdf/2507.11596), Mane notes that the negative-index root radii in the residue-zero branch do not follow the order of the other branches. Here is its asymptotic position. First take the index to negative infinity at fixed order $k$; only then let $k$ increase. Write $\lambda_{k,r}$ for the resulting slope against the quotient $q$ as defined in the [branch theorem](mane-negative-branch-slopes.md).

Let $m=k-1$, and let $R>0$ be the unique solution of
$$ R^m(1+R/k)=m! .$$
Then, as $k\to\infty$,
$$\lambda_{k,0}^{-1}=R+
\begin{cases}
O(2^{-k}),& k\text{ odd},\\[2pt]
\displaystyle\frac{\pi^2}{2(e+1)^2k^2}+o(k^{-2}),& k\text{ even}.
\end{cases}$$
For all sufficiently large odd $k$, the closest zero in the slope formula is negative real and simple; for even $k$ the closest zeros are a simple conjugate pair. The number of other residue branches of larger slope is
$$ \frac{k}{e}+\frac{\log k}{2e}+O(1).$$

**Proof.** The [limit formula](mane-negative-branch-slopes.md) identifies $\lambda_{k,0}^{-1}$ with the smallest modulus of a zero of
$$D(v)=S_0(v)-S'_0(v)=1-(v/a)^m(1-v/k)+U(v),\qquad
a=(m!)^{1/m},$$
where $U$ contains the terms $-v^{jk-1}(1-v/(jk))/(jk-1)!$, $j\ge2$. Stirling gives $a/k\to1/e$; also $a-R=O(1)$ by the defining equation. For all large $k$, $a+4\le k/2$. Uniformly on $|v|\le a+4$, $|v/a|^m\le(1+4/a)^m=O(1)$ and the ratio of successive factorial terms $|v|^{jk-1}/(jk-1)!$ is at most $2^{-k}$. Consequently $U=O(2^{-k})$ there, and by Cauchy's estimate $U'=O(2^{-k})$ on $|v|\le a+3$.

For every $m$th root of unity $\omega$, consider the closed disk $|v-a\omega|\le1$ and the map
$$v\longmapsto a\omega\exp\left(\frac{\operatorname{Log}(1+U(v))-\operatorname{Log}(1-v/k)}{m}\right).$$
Use the logarithms given by their power series at $1$. Their difference has modulus at most $\log 2+o(1)$ by absolute convergence. Hence the map moves its values at most $(a/m)(\log2+o(1))<1$ from $a\omega$, and its derivative is $O(k^{-1})$. The contraction theorem gives a unique fixed point in each disk; it gives a simple zero of $D$, since the derivative of the fixed-point map has modulus less than one and raising to the $m$th power is locally invertible away from zero. Conversely any zero with $|v|\le a+1$ satisfies this equation for some $\omega$, and the same displacement estimate puts it in that disk. The disks are disjoint for large $k$ since neighboring centers are $2a\sin(\pi/m)\to2\pi/e>2$ apart. At least one of these zeros has modulus less than $a+1$, so they include every nearest zero.

Write $x=|v|$ and let $d,d_0\in[0,\pi]$ be the angular distances from the negative real axis of $v$ and of its slot $\omega$. Since $|\arg(1-v/k)|=O(d)$, the fixed-point equation gives
$$|d-d_0|=O(d/m)+O(2^{-k}/m). \tag{1}$$
The real function $L(x)=m\log(x/a)+\log(1+x/k)$ vanishes at $R$, and its derivative converges uniformly to $e$ on $a-O(1)\le x\le a+O(1)$. Taking absolute values in $D(v)=0$ gives
$$L(x)=-\tfrac12\log\!\left(1-\frac{2(x/k)(1-\cos d)}{(1+x/k)^2}\right)+O(2^{-k}). \tag{2}$$
The logarithm term is bounded above and below by positive constants times $d^2$, uniformly: $x/k\to1/e$ and the expression inside the logarithm stays bounded away from zero even at $d=\pi$. For slots with $d_0=o(1)$, Taylor expansion in (1)–(2) gives
$$x-R=\left(\frac{1}{2(e+1)^2}+o(1)\right)d_0^2+O(2^{-k}). \tag{3}$$
Indeed the coefficient in $L(x)$ is $(x/k)/(2(1+x/k)^2)$, and $L'(x)\to e$. These estimates are uniform over such slot sequences.

For odd $k$ the closest slot to angle $\pi$ is $\omega=-1$, giving a real negative zero by conjugation and uniqueness. Its radial error is $O(2^{-k})$; every other slot has $d_0\ge2\pi/m$, giving a strictly larger modulus by (1)–(2). For even $k$ the closest two slots have $d_0=\pi/m$. By (3) their common radial error is asymptotic to $\pi^2/[2(e+1)^2k^2]$. A competing slot of no larger modulus would have $d_0=O(k^{-1})$ by the uniform lower bound from (2), but the next possible distance is $3\pi/m$, contradicting (3).

Finally Stirling's expansion gives
$$ R=\frac{k}{e}+\frac{\log k}{2e}
+\frac{\tfrac12\log(2\pi)-1-\log(1+1/e)}{e}
+O\!\left(\frac{(\log k)^2}{k}\right).$$
For $k\ge4$, all nonzero residues satisfy $r<\lambda_{k,r}^{-1}<r+1$ by the branch theorem. Counting these disjoint slots below $\lambda_{k,0}^{-1}$ yields the announced rank, with ambiguity of at most one at the boundary.

**Numerical check.** `uv run --with python-flint python mane_residue_zero_check.py` evaluates $D$ and $D'$ through the *finite Fourier sum*, independently of the factorial-tail proof. The [script](mane_residue_zero_check.py) encloses one simple zero in each tested slot by a Taylor remainder estimate and Rouché. For $k=16,32,64,128$, it gives $k^2(|v|-R)$ approximately $0.450781,0.406917,0.383997,0.371653$ respectively; the limit is $0.356932$. For $k=15,31,63,127$ the corresponding values are below $3\cdot10^{-7},4\cdot10^{-16},2\cdot10^{-34},2\cdot10^{-72}$. These are checks on the particular zeros, not a finite test for nearestness at all orders.
