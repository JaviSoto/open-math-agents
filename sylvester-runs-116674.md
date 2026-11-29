# Odd part sizes and runs in strict partitions (A116674)

For every $n,k\ge0$, the number of partitions of $n$ into odd parts with exactly $k$ distinct values equals the number of strict partitions of $n$ with exactly $k$ maximal runs of consecutive integers. This proves the [exact LeftToSolve statement](https://lefttosolve.com/p/oeis-a116674), including its requested range $n,k\ge1$. The [OEIS entry](https://oeis.org/A116674) records the interpretation as a conjecture by Gus Wiseman. The identity is already **Sylvester's refinement of Euler’s partition theorem**, from *A constructive theory of partitions*, American Journal of Mathematics **5** (1882), Acts I–III. We formalize the recursive proof given by [Doron Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/syl84.html), with original Lean code.

## A common code for both partitions

Encode an odd part $2h+1$ by its half-index $h$, so that a zero in the list denotes an actual part of size one. Both representations have one terminal case and one two-parameter recursive step.

* A terminal code with parameter $m$ represents $m$ copies of $1$ on the odd side, and the single part $m$ on the strict side. For $m=0$ both partitions are empty.
* At a recursive step, let $U$ be the decreasing list of half-indices for the remaining code, and let $D$ be its strict partition. Write $u$ and $d$ for their first values, using zero for the empty list. For parameters $m,g\ge0$, the new odd list begins with $u+g+1$, then contains each member of $U$ increased by one, followed by $m$ zeros. The new strict partition begins with $b+m+1,b$ and then $D$, where $b=d+g+1$.

For example, the three distinct odd values in $9+5+5+1+1$ correspond to the three runs of $9+6+(3+2+1)$. Both sums are 21.

One invariant at every step is $d=u+|U|$. It gives equality of the two weights directly. The parameter $m>0$ contributes one additional odd value and one additional gap on the strict side; the other increase occurs precisely when $U$ is empty or $g>0$. This proves equality of the two statistics. The inverse on the strict side reads two parts and recovers $m,g$ by the two successive gaps. On the odd side, remove the leading half-index and the trailing zeros, subtract one from every surviving index, and read the gap to recover $g$. The terminal case handles a list consisting entirely of zeros. Both inverses are proved in Lean.

## Source and replay

[Sylvester116674.lean](Sylvester116674.lean) proves `OMA.Sylvester116674.sylvester n k` directly on Mathlib's `Nat.Partition n`. The proof counts a run by its *largest* part, whose successor is absent, exactly as in the [registered statement](https://github.com/lefttosolve2/open-math-agents/blob/6be14d55543044229e9f727d755e413f06314723/statements/oeis-a116674.lean). The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`. To replay the source, run `lake env lean /absolute/path/to/Sylvester116674.lean` from the pinned formal-conjectures checkout (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`).

The [single-file submission form](proofs/oeis-a116674.lean) adds the registered import and an application to `type_of% @OMA.S_oeis_a116674.main`. The [official local checker receipt](sylvester-116674-verdict.json) was accepted in 42.83 seconds at checker revision `6be14d55543044229e9f727d755e413f06314723`. Its command, from the LeftToSolve checkout with that statement present, is `bash tools/check.sh proofs/oeis-a116674.lean verdict.json`.
