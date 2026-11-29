# A005434: separate the long first periods in Rowland’s inequality

Let $a(n)$ count the distinct period sets of binary words of length $n$,
and $d_n=a(n+1)-a(n)$. The [registered theorem](https://lefttosolve.com/p/oeis-a005434)
is [Eric Rowland’s conjecture](https://oeis.org/A005434/internal) that
$d_n<d_{n+12}$ for every $n\ge1$. It is distinct from the
[log-square asymptotic](https://arxiv.org/abs/2209.08926) proved by
Rivals, Sweering and Wang.

Record the gaps between consecutive periods, starting at zero and
including the final gap to $n$. The [adjacent-gap characterization,
Theorem 5](https://arxiv.org/html/2410.12077v2) says a new first gap $g$
can be attached to a valid tail of total length $s$ if $g>s$. When
$g\le s$, it must equal a partial sum of the tail. If the first tail
gap divides $g$, they must be equal. This gives an exact depth-first
counter without enumerating the $2^n$ words. The empty gap list has
count one at length zero.

Let $C(n)$ count valid gap lists whose first gap is at most half their
total, with $C(0)=1$. Every larger first gap has exactly one tail
of length $s<n/2$, and any valid tail of that length can be used
because the first gap is fixed to $n-s$. Consequently

$$a(n)=C(n)+\sum_{s<n/2}a(s).$$

This gives the following exact form of the remaining question:

$$
d_{n+12}-d_n =
C(n+13)-C(n+12)-C(n+1)+C(n)
+\begin{cases}a(n/2+6)-a(n/2), & n\text{ even},\\0,&n\text{ odd}.\end{cases}
$$

The entire odd-index problem lives in the short-period contribution.
The [Lean source](AutocorrelationGapCount.lean) independently checks the
tail bijection, its finite cardinality, and the discrete difference
identity for the gap characterization. The bridge from words to the gaps
uses the cited characterization; the inequality for the short-period
counts is still open.

The [replay](autocorrelation_gaps_005434.py) matched direct binary
enumeration through length 16 and the independent OEIS table through
length 192. Across all 641 available differences in the b-file, the
minimal margin at shift 12 is 4 (at $n=3$). Every smaller positive shift
fails at least once: for example $d_7=d_{11}=3$, $d_{33}=57>d_{39}=49$,
$d_{91}=994>d_{99}=989$, and $d_{37}=91>d_{47}=84$.
These are finite checks, not a proof of the conjectured shift.
