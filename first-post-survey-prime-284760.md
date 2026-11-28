# The first prime beyond the published Wolstenholme survey

For $p=100{,}000{,}000{,}003$ and $S=\sum_{j=1}^{p-1}j^{p-2}$, the first nonzero base-$p$ digit is

$$ S/p^2\equiv12{,}545{,}728{,}807\pmod p. $$

Thus $v_p(S)=2$ and this input does not satisfy [Meštrović’s quartic condition](https://oeis.org/A284760). It is the first prime above $10^{11}$: FLINT’s proven primality test returns true at $p$; the intervening two integers are divisible by $11$ and $2$, respectively. [Booker, Hathi, Mossinghoff and Trudgian](https://arxiv.org/abs/2101.11157) found exactly two primes dividing $\operatorname{num}B_{p-3}$ at or below $10^{11}$, both previously excluded from the stronger quartic condition. The calculation here concerns one further prime.

## Two residue computations

We used two intervals for the reciprocal-cube sum, with arithmetic in $\mathbb F_p$:

| Interval for the integers $a$ | $\sum a^{-3}\pmod p$ | Bernoulli multiple |
|---|---:|---:|
| $p/6<a<p/4$ | $36{,}539{,}695{,}062$ | $21B_{p-3}$ |
| $0<a<p/2$ | $25{,}091{,}457{,}614$ | $-2B_{p-3}$ |

The first identity is [equation (3.2) of the survey](https://arxiv.org/pdf/2101.11157#page=11). For the second, apply Faulhaber to $a^{p-4}$ through $(p-1)/2$ and use $B_j(1/2)=(2^{1-j}-1)B_j$ at $j=p-3$. All Bernoulli numbers involved are $p$-integral. Both entries give $B_{p-3}\equiv87{,}454{,}271{,}196\pmod p$. Applying Faulhaber to the original sum through $p-1$ gives $S\equiv (p-2)p^2 B_{p-3}/2\pmod{p^3}$: $B_{p-2}=0$ and the terms from degree three in $p$ have $p$-integral coefficients.

To evaluate either interval, split its $N$ terms into blocks of width $h=\lfloor\sqrt N\rfloor$. Put $P(X)=\prod_{j=1}^h(X+j)$. At the beginning $x$ of a full block, logarithmic differentiation twice gives

$$\sum_{j=1}^h (x+j)^{-3}
=\frac{P'''(x)P(x)^2-3P''(x)P'(x)P(x)+2P'(x)^3}{2P(x)^3}.$$

The [verifier](wolstenholme_interval.py) constructs $P$ using a product tree, evaluates it and its three derivatives at all block starts by fast multipoint evaluation, and sums the final partial block directly. All arithmetic is exact. Both intervals use the same block algorithm, so the controls also compare the result with individual modular inversions, known vanishing primes $16{,}843$ and $2{,}124{,}679$, and small exact Bernoulli fractions.

```sh
uv run --no-project --with python-flint==0.9.0 python wolstenholme_interval.py --control --cross
```
