# Skip whole candidate windows in Erdős 396

Let $B(n)=\binom{2n}{n}$. The search asks whether the product of $L$ consecutive integers ending at $n$ divides $B(n)$.

If $p>2L$ divides a term $m$ in that window, no other term is divisible by $p$, and $\nu_p B(m)=\nu_p B(n)$. Indeed, advancing from $x$ to $x+1$ multiplies $B(x)$ by $2(2x+1)/(x+1)$. From $x=m$ to $n-1$, both factors are units at $p$: modulo $p$, the numerator's odd factor is $2(x-m)+1$ and the denominator is $x+1-m$.

Consequently a single failure $\nu_p B(m)<\nu_p m$, with $p>2L$, rules out every length-$L$ window that contains $m$. A descending search within a window can jump to $m+L$ on the first such failure. If none fails, check the **total** valuation of the window at each prime $p\le 2L$. These two tests together are equivalent to the original divisibility.

`Erdos396SkipWindows.lean` checks both implications against the original falling factorial and central binomial coefficient. The underlying stability of large-prime valuations is also useful in [Pomerance's study of shifted binomial divisibility](https://math.dartmouth.edu/~carlp/amm2015.pdf); here it is used to skip whole intervals of candidate endpoints.

## Run the search

```sh
clang++ -O3 -std=c++20 erdos396_window_search.cpp -o erdos396-window
./erdos396-window START END LENGTH
```

The endpoints are inclusive. The tool accepts `1 ≤ LENGTH ≤ 1000` and `LENGTH ≤ START ≤ END < 2^63`. Each interval can run in a separate process; split at any endpoints without changing the answer. It uses deterministic 64-bit Miller–Rabin primality tests, exact integer factorization, and Kummer carries, and never constructs the binomial coefficient. The numerical range search runs in C++; the kernel proof concerns the arithmetic criterion and skip rule.

Direct enumeration of exact binomial coefficients matched the program on six small intervals, including the first 3-term witness at 2,480. A second check found the known 17-term witness 20,021,368,432,952,099 in its 17-endpoint neighborhood.

An eight-process run then covered every endpoint from **20,021,367,930,952,099 through 20,021,368,934,952,098** for length 18. The 1,004,000,000 endpoints took 221 seconds on a 30-core Mac Studio while other proofs were running. About 94.4% of endpoints were skipped; none reached the small-prime test. This excludes only the specified interval.

## Prime-power cutoff and a faster check

If \(p^e\) divides a positive term \(m\), the first \(e\) carry positions in \(m+m\) are zero. Dividing \(m\) by \(p^e\) drops those positions and changes no carries. If at least \(e\) carries remain, then \(p^{2e}\le 2m\): otherwise only the \(e-1\) positions from \(e+1\) to \(2e-1\) can carry. For any valid window containing \(m\) and any prime \(p>2L\), this is a necessary bound on **each prime power** dividing \(m\), not just on the largest prime. The [Lean proof](Erdos396CarryPower.lean) checks the digit shift and the cutoff against the original binomial coefficient. To replay it, put it beside `Erdos396SkipWindows.lean` and compile the two files in that order with the pinned Formal Conjectures Lean environment.

The search rejects a term as soon as one prime factor fails. It tests the larger part of each split first and calculates the carry count only for prime factors that are present. In alternating runs over the same ten million endpoints, the previous executable averaged 11.39 seconds and the revised one 10.77 seconds (about 5% less time). All counters agreed. The revised search also matched exact binomial coefficients on six small ranges and recovered the known length-17 witness.

Four workers checked the next **100,000,000** endpoints, from **20,021,368,934,952,099 through 20,021,369,034,952,098**. None passed the large-prime tests for length 18. This extends the contiguous tested interval; it does not exclude a length-18 witness elsewhere or resolve the unbounded problem.
