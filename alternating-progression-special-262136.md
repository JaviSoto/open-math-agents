# Two restrictions on alternating reciprocal-power collisions

In part (ii) of [Zhi-Wei Sun’s A262136 conjecture](https://oeis.org/A262136/internal),
denominators follow $u i-v$, with $u>v\ge0$. The powers are $m\ge1$;
the sign of a block either follows the original index or restarts at its
left endpoint. Here are two cases of the fractional-part conjecture.

**Fixed length.** Two distinct admissible intervals with the same number
of terms have different fractional parts. This does not require
$\gcd(u,v)=1$ or $\max(u,m)>1$.

For positive $x,\Delta$ write
$$
d(x)=x^{-m}-(x+\Delta)^{-m}
=x^{-m}\left(1-\left(\frac{x}{x+\Delta}\right)^m\right).
$$
Both factors on the right are positive and strictly decrease in $x$.
For two starts differing by $\Delta$, the difference between the normalized
alternating blocks is therefore an alternating sum of a strictly decreasing
positive list of $d(x)$’s. Each adjacent pair contributes positively, as does
any unpaired last term. The earlier block has strictly larger magnitude.

If both initial denominators are at least two, the larger magnitude is at
most $1/2$ and the smaller is strictly below $1/2$. The two signed numbers
differ by less than one and cannot be equal. Under Sun’s admissibility rule,
a block starting at denominator one is a singleton. Its fractional part is
zero; the later block has nonzero magnitude at most $1/2$.

**Two terms versus a singleton.** Under Sun’s full hypotheses, an admissible
two-term interval and any admissible singleton have different fractional
parts. The number-theoretic fact behind the new $u=1$, $m\ge2$ case is this
stronger unit-fraction statement: for positive coprime $x<y$, positive
$m,z$ and $x^{-m}-y^{-m}=1/z$, one must have $m=1$, $y=x+1$ and $z=xy$.
Indeed $D=y^m-x^m$ divides $x^m y^m$ but is coprime to each factor,
so $D=1$. For $m\ge2$, $y^m-x^m>1$, a contradiction.

For $u>1$ the [mixed-parity result](alternating-progression-parity-262136.md)
applies. When $u=1$, the step and offset are $1,0$, and admissibility
puts the dyad at $j\ge2$. Its magnitude lies strictly between $0$ and
$1/2$. A singleton has magnitude either 1 or at most $1/2$. Thus coincident
fractional parts would require equality of the two magnitudes, with
$x=j$, $y=j+1$ and $z=s^m$—which the unit-fraction statement excludes.

**Lean.** `OMA.AlternatingFixedLength262136.original` and
`OMA.AlternatingDyad262136.original` use the [registered
definitions](https://github.com/lefttosolve2/open-math-agents/blob/47761fe9e7c90dd9a08f263acf328fd03675c025/statements/oeis-a262136.lean).
The signed statements are checked for both values of the sign parameter,
including the allowed singleton at denominator one. Extract the
[source packet](alternating-progression-special-262136.tar.gz) and run:

~~~sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures \
  --target AlternatingFixedLength262136 --target AlternatingDyad262136
~~~

The script verifies the pinned [formal-conjectures commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
and fetches the immutable problem statement. All four final axiom audits
report `propext`, `Classical.choice`, and `Quot.sound`.
