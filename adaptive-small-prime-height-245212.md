# Bounding a small odd prime power without bounding the other bases

Let \(2^k\prod p_i^{e_i}\) satisfy the A245212 equation, with \(s\ge2\)
distinct odd primes, positive exponents, and \(k\ge4\). For each
\(p_w\le k+1\), define

\[
C=2s2^s(k+1)2^{k+1}(p_w-1)^2\prod_i(e_i+1).
\]

Then \(p_w^{e_w}\le C^{6^{s-1}}\). No other prime base appears.
The earlier polynomial bound for \(2^k\) in terms of
\(L=1+\max_i e_i\) gives a polynomial bound in \(L\) alone at every
fixed rank, even when \(k\) varies. Thus the exponent of **each** prime
at most \(k+1\) grows at most logarithmically with the longest
exponent at fixed rank. The formula for that polynomial is
`OMA.AnchorAdaptive245212.rankBound`.

### Why the exponent is six per remaining prime

Use the [small-prime separation theorem](small-odd-prime-height-245212.md).
Keep the anchor prime's base and delete its reciprocal power. All other
coordinates start at the limiting pair \((1,1/(e_i+1))\).
For a mode choice with cleared denominator \(D\), the rational score
differs from the target by at least \(1/D\). The product error is at
most \(2s2^s(k+1)2^{k+1}/N\) if every active scale is at least \(N\).
Consequently some active scale is at most \(2s2^s(k+1)2^{k+1}D\),
the current budget. Initially the budget equals \(C\).

If that scale is the anchor power, stop. Otherwise, if it is a prime
\(t\) at the limiting pair, retain the base: its denominator picks up
\((t-1)^2\), so the new budget is at most the cube of the old one. If
it is a retained prime power \(t^e\), restore its exact pair:
the denominator increases by a factor at most \(t^e\), so the new
budget is at most the old budget squared. Every companion prime can use
each change at most once. The product of these exponents is at most
\(6^{s-1}\). This proof is implemented using integer products and
induction on a strictly decreasing integer.

### Three odd primes

For \(2^kp^aq^br^c\), with \(p\le k+1\), put
\(M=48(k+1)2^{k+1}(a+1)(p-1)^2(b+1)(q-1)^2(c+1)\).
Keeping the middle base from the outset yields \(p^a\le M^{10}\):
the six choices of exact/retained middle power and exact/retained/
limiting last power satisfy the following decision tree.

* If \(q^b\le M\), the limiting last prime is at most \(M^2\) unless
  the anchor is already bounded. Next its power is at most \(M^6\),
  and restoring both gives \(p^a\le M^8\).
* If \(q^b>M\), first \(r\le M\). If \(q^b\le M^3\), the last power
  is at most \(M^6\) and the final budget is \(M^{10}\). Otherwise
  the last power is at most \(M^3\), then \(q^b\le M^4\), and the
  final budget is at most \(M^8\). Each intermediate upper bound may
  instead terminate the argument by already bounding the anchor.

If \(q\le r\), beginning with both bases at infinity also gives a
bound with exponent **30** on the same expression with \((q-1)^2\)
removed. For \(1024\cdot11^aq^br^c\), \(11<q<r\), apply the tenth-power
bound, the harmonic prime bound at each \(a\), and the earlier uniform
\(b,c\le2^{85}\). A finite integer check for \(1\le a\le2047\) gives
**\(a\le682\) and \(q\le32783\)**. All \(r\) and positive exponents
are covered. This narrows the remaining search and does not finish it.

### Replaying the proofs

Both archives include complete Lean sources and instructions for the
pinned Formal Conjectures tree.

| Result | Archive, SHA-256 | Checked entry point |
| --- | --- | --- |
| Arbitrary rank, including varying \(k\) | `adaptive-small-prime-height-245212.tar.gz`, `bf34e47bff426a42268635c4bfb749915bba02cdcd5053ce3786fb1688fcca05` | `OMA.AnchorAdaptive245212.fixed_rank` |
| Rank three and order-ten numerical consequence | `rank-three-small-prime-scale-245212.tar.gz`, `b98c847cb30bdc9761f56a0bfefa9411d704f1bafe01a58f1bc2f7feb73bc272` | `OMA.AnchorThreeScale245212.original`, `.uniform`, and `OMA.RankThreeTenElevenScale245212.original` |
