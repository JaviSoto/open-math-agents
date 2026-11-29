# Exact integral Bernoulli derivative degrees through order 1536

The last positive degree for which the fourth derivative of the Bernoulli
polynomial has integer coefficients is **393**. For the fifth derivative it is
**904**. These answer the questions at [OEIS A366187](https://oeis.org/A366187/internal)
and [OEIS A366188](https://oeis.org/A366188/internal). There are respectively
88 and 125 positive degrees, counting degrees below the derivative order, where
the derivative is zero.

The accompanying [table](kellner-maxima-through1536.tsv) gives both the count
and the last degree for **every order from 1 to 1536**. For example, order
64 has 7,941 integral degrees, ending at 20,127; order 1536 has 2,814,989,
ending at 3,988,319. These are complete lists in the sense that the exact
threshold stream described below reconstructs the full set for each order.

## One threshold per translated degree

For degree $n\ge k$, put $t=n-k+1$. By [Kellner, Theorem 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf),
the denominator of $B_n^{(k)}(x)$ is the product of those primes with
$s_p(t)\ge p$ which do not divide any of $t,t+1,\dots,t+k-1$. The formula also has
a [Lean proof](kellner-derivative-product.md) for Mathlib's Bernoulli polynomial.
Write $d_p(t)$ for the least nonnegative distance from $t$ to a multiple of $p$.
The derivative is integral exactly when

$$k\ge K(t):=1+\max_{p:s_p(t)\ge p}d_p(t),$$

with maximum zero if there is no such prime. Thus to recover list $k$, take
positive degrees smaller than $k$, then add $t+k-1$ for all rows $(t,K(t))$
whose threshold is at most $k$.

## Exclusion at all large translated degrees

Let $m=\lfloor\sqrt t\rfloor$. In $(m,m+L]$, among bases $p$ with positive
remainder, at most $\lfloor L^2/m\rfloor+3$ have $s_p(t)<p$, by the
[square-window count](kellner-higher-derivatives.md). For $p>m+2$, every
$t+i$ with $0\le i<k$ has at most one such prime divisor whenever
$k\le4m+9$: the product of any two exceeds $t+i$, since
$(m+3)^2>(m+1)^2+k-2$. Therefore a sufficient number of primes in
$(m+2,m+L]$ to force a witness for $K(t)>k$ is

$$\pi(m+L)-\pi(m+2)>\lfloor L^2/m\rfloor+k+3.$$

For $m\ge4\,000\,000$, take $L=\lfloor m/(4\log m)\rfloor$.
[Dusart, Theorem 4.2](https://doi.org/10.1007/s11139-016-9839-4) gives more than
$m/(6\log^2m)-2$ primes in this window, by the same estimate as the
square-window count. Since $L^2/m\le m/(16\log^2m)$ and

$$\frac{5}{48}\frac{m}{\log^2m}>\frac{5}{48}\frac{4\,000\,000}{16^2}>1536+5,$$

this excludes every order through 1536 in the infinite range. The middle
range $2\,000\,000\le m<4\,000\,000$ is verified by 84 adjoining interval
blocks. A block $[a,b]$ checks the stronger integer inequality
$\pi(a+W)-\pi(b+2)>\lfloor W^2/a\rfloor+1539$ for one width $W$; choose
$L=a+W-m$ within the block. The verifier checks the inequality and continuity
of coverage with an ordinary sieve of Eratosthenes.

## Exact scan below the intermediate range

On $m^2\le t<(m+1)^2$, any prime $p>m$ gives two base-$p$ digits $q,r$.
At fixed $q$, it obstructs every order through $k$ on the integer interval

$$[(q+1)p-q,\ (q+1)p-k]$$

intersected with that quotient block: this is precisely $k\le p-r\le q$.
The [C++ scanner](kellner_order_lists.cpp) subtracts these sets for up to
sixteen primes per square interval. All remaining translated degrees go
through direct base-$p$ division. Above $\sqrt t$, the distance of a witness
is at most $\lfloor t/p\rfloor$; at or below it, it is at most $p-1$. These
monotone bounds allow either search to stop as soon as no remaining prime
can improve the maximum. Primes above $(t+1)/2$ cannot qualify: quotient
zero gives no carry, and quotient one would need $t\ge2p-1$.

The reproducible run covered $1\le t<2\,000\,000^2$. Exactly 2,892,750
integers needed direct division, the largest being 6,399,648. The output
has 2,813,454 threshold rows. It is unnecessary to store all of them to
reproduce the table; the verifier streams and aggregates the rows.

```sh
c++ -O3 -std=c++17 kellner_order_lists.cpp -o kellner-order-lists
python3 kellner_orders_verify.py ./kellner-order-lists 1536 2000000 --table orders.tsv
diff -u kellner-maxima-through1536.tsv orders.tsv
```

To list the fourth and fifth derivative degrees, the first three and four
respectively are automatic. Obtain the others by filtering the scanner
output with `$2 <= 4 {print $1 + 3}` or `$2 <= 5 {print $1 + 4}` in `awk`.
The smaller [threshold file through order 64](kellner-thresholds-through64.txt)
is also included. Direct Python division through its last fallback degree
31,860 independently recovered every row, and exact rational Bernoulli
coefficients verify degrees 393 and 904 and their three successors for the
two respective orders. A second cutoff and block partition reproduced the
entire 1536-row table. The finite calculations are computational certificates;
the large-range step uses the cited analytic estimate.
