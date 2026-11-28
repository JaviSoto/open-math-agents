# Dyadic order nine: (11,97) ruled out

The resumed run on November 28 checked the entire 899-module graph,
including all sixteen tensor rows. The pinned Lean kernel also
accepted `OMA.RankThreeNineLastPair245212.original` with only
`propext`, `Classical.choice`, and `Quot.sound`. For every positive
solution with exactly three odd prime factors and dyadic order nine,
there are positive exponents $a,b,c$ and a prime $r>101$ with
$n=512\,11^a101^br^c$. Existence of a solution in that remaining
family is open.

## Earlier checkpoint

The checked theorem `OMA.RankThreeNine97Residual245212.original` takes
the actual OEIS equality at $512\,11^a97^br^c$, with $97<r$ prime and
positive exponents. It proves $237\le a\le243$ or $24\le b\le32$.
There are 506 completed ordinary exponent rows; these sixteen separate
tensor rows suffice for the remaining case. The aggregate residual
proof took 20.33 seconds, 961 MiB, with standard axioms only.

At the 1% weekly cutoff on November 28, 628 of 899 modules were present
in the full graph. The additional complete tensor theorems
`OMA.NineFlexS11E237P97.reject` through `OMA.NineFlexS11E241P97.reject`
exclude $a=237,238,239,240,241$. Combined with the residual theorem this
leaves $a=242,243$ or $24\le b\le32$. The proof worker and its children
were stopped; the existence of individual checked intervals is not an
exclusion of the full family.

To replay the graph in this research workspace:

~~~sh
python3 rank_three_order_nine_eleven_245212.py --include97 --jobs 8 --cap 3400
~~~

The checker retains individually verified modules in `/private/tmp` and
rechecks if a direct dependency or the module source has changed. Then
compile `RankThreeNineLastPair245212.lean` and inspect its axiom audit.
The proof takes the original integer and divisor identity as inputs.
