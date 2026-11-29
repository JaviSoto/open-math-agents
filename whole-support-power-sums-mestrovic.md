# Power sums with an extra prime factor at every prime of the input

Let $S_e(n)=\sum_{i=1}^{n-1}i^e$ and $\operatorname{rad}(n)=\prod_{p\mid n}p$. For **each** $h\ge1$, each row below holds for infinitely many $n$ with **exactly** $h$ distinct prime factors.

| Input | Divisibility |
|---|---|
| $n$ odd | $n^2\operatorname{rad}(n)\mid S_{n-2}(n)$ |
| $n\equiv3\pmod4$ | $n^2\operatorname{rad}(n)\mid S_{(n-1)/2}(n)$ |
| $n\equiv1\pmod4$ | $n\operatorname{rad}(n)\mid S_{(n-1)/2}(n)$ |

For $h\ge2$ there are infinitely many **different prime supports** in each row. Every admissible support obtained below has infinitely many one-prime extensions, and on each support there are infinitely many inputs. Thus first-order irregularity at every prime factor is compatible with arbitrary factorization rank. The construction permits repeated prime factors: an extra copy of each prime is in general smaller than an extra copy of $n$. In particular it does not settle [Meštrović's Conjectures 13, 15 or 16](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf).

## An extension with exactly one new prime

In the three rows take $(c,d)=(3,1),(3,2),(1,2)$ respectively and put $E(n)=(n-c)/d$. Call $n$ admissible if $E(n)\ge2$ is even, its prime factors are all at least five, and each prime factor of $n$ divides $A_{E(n)}=|\operatorname{num}(B_{E(n)}/E(n))|$. In the first row require $n$ odd. For $q\mid n$, one has $dE(n)\equiv-c\not\equiv0\bmod q$, so the use of the divided Bernoulli number costs no factor at $q$.

**Extension lemma.** Given an admissible $n$ and a bound $D$ at least its largest prime factor $Q$, there is an admissible multiple of $n$ whose prime factors are exactly those of $n$ together with a single $P>D$.

Set $L=\operatorname{lcm}(4,\{2(q-1):q\mid n,\ q\text{ prime}\})$. Since $Q$ is largest and $Q\ge5$, it is prime to $L$. Let $H=\varphi(L)$, $n_t=nQ^{Ht}$, and $E_t=E(n_t)$. All $n_t$ preserve the residue of $n$ modulo $L$. For every $q\mid n$, $E_t$ consequently preserves its nonzero irregular branch modulo $q-1$; [Kummer's congruence](https://arxiv.org/pdf/math/0409223#page=1) gives $q\mid A_{E_t}$.

We show that some $A_{E_t}$ contains a prime $P>D$. There are two sorts of primes to control:

1. For each prime $\ell\le D$ different from $Q$, choose one common $t_0$ so large that $v_Q(n_{t_0})\ge v_Q(d(\ell-1))$. If $\ell-1\mid E_{t_0}$, preserve $n_t\bmod d(\ell-1)$; von Staudt–Clausen then excludes $\ell$ from the numerator. Otherwise write $v=v_\ell(B_{E_{t_0}}/E_{t_0})\ge0$ and preserve $n_t\bmod d(\ell-1)\ell^v$. These are compatible restrictions on an infinite arithmetic progression of $t\ge t_0$: in each modulus the $Q$-power component is already zero in $n_t$, and on the coprime part $Q^{Ht}$ is periodic. Kummer's congruence modulo $\ell^{v+1}$ freezes the numerator valuation at $v$, since $1-\ell^{E_t-1}$ is a unit. This includes $\ell=2$ in the denominator case.
2. At the moving prime $Q$ the even branch $k=E(n)\bmod(Q-1)$ is nonzero. The [Kubota–Leopoldt interpolation theorem](https://doi.org/10.1007/s40993-026-00762-x) gives a $Q$-adic analytic function $F$ on $\mathbf Z_Q$ with $F(x)=(1-Q^{x-1})B_x/x$ at ordinary positive even integers $x\equiv k\bmod(Q-1)$. In the usual character convention, $F(x)=-L_Q(1-x,\omega^k)$. The character $\omega^k$ is nontrivial; the interpolating values are nonzero and their indices are dense in every $Q$-adic ball. Thus $F$ has finite vanishing order $j\ge0$ at $x_0=-c/d$: on a neighborhood write $F(x)=(x-x_0)^jG(x)$, $G(x_0)\ne0$. For all sufficiently large $t$,

   $$v_Q(A_{E_t})=v_Q(G(x_0))+j\bigl(v_Q(n)+Ht\bigr),$$

   since $E_t-x_0=n_t/d$ and $Q\nmid d$. This uses no conjecture on the simplicity or location of zeros.

On the infinite progression from (1), the part of $A_{E_t}$ supported at primes $\le D$ is therefore $O(n_t^j)$. Euler's formula $|B_E/E|=2(E-1)!\,\zeta(E)/(2\pi)^E$ and $A_E\ge|B_E/E|$ contradict that bound for large $t$ unless a prime $P>D$ divides $A_{E_t}$.

Now take $N=n_t P^{2\varphi(L)}$. The old classes and $N\bmod4$ are preserved because $P$ is coprime to $L$. For the new prime, $P^2\equiv1\bmod 2(P-1)$ because $P$ is odd. Thus $E(N)\equiv E_t\bmod(P-1)$, and Kummer gives $P\mid A_{E(N)}$. Multiplication introduced no other prime. Further multiples of the exponent $2\varphi(L)$ give infinitely many inputs with this same support. The same old-prime argument with $nQ^{Ht}$ supplies infinitely many rank-one inputs from a prime seed.

## Seeds and the return to the original sums

For the respective rows take the [Wolstenholme prime $16843$](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf), the [verified half-exponent cubic prime $1007400151$](half-cubic-prime-284759.md), and [Reinhart's Ankeny–Artin–Chowla prime $331914313984493$](https://arxiv.org/html/2410.21864v3#S1). In the third case the congruence of the class number and fundamental unit with $B_{(p-1)/2}$ in Reinhart's introduction identifies the requisite Bernoulli numerator. [Meštrović, Remark 14](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf#page=9) already gives the small rank-two seed $3737=37\cdot101$: $1868\equiv32\bmod36$ and $1868\equiv68\bmod100$, the respective irregular indices. A direct check gives $S_{1868}(3737)\equiv579\cdot3737^2\bmod3737^3$. Iterating the extension gives the asserted exact ranks.

For completeness, let $E=E(n)$, $r=\operatorname{rad}(n)$. At each $p\mid n$, Faulhaber's expansion gives $S_E(n)-nB_E\in n^2\mathbf Z_p$ when $E\ge4$ is even and $(E+1,n)=1$. Indeed, $(E+1)^{-1}$ is integral, the $n^2$ term is zero, and for $j\ge3$ the factor $n^jB_{E+1-j}$ is divisible locally by $n^2$ by von Staudt–Clausen. Here $(E+1,n)=1$ in all three rows: $d(E+1)=n-c+d$ differs from $n$ by $-2,-1,+1$, respectively. Thus $r\mid\operatorname{num}(B_E)$ gives $nr\mid S_E(n)$. For the two odd-exponent rows pair $i$ with $n-i$ and expand modulo $n^3$. The quadratic term contains the odd-power sum $S_{E-1}(n)\equiv0\bmod n$, hence

$$2 S_{E+1}(n)\equiv (E+1)n S_E(n)\pmod{n^3}.$$

Since $n$ is odd and $r\mid n$, this gives $n^2r\mid S_{E+1}(n)$. The even-exponent row already follows from the first comparison.

**Formal verification.** [WholeSupportMestrovic.lean](WholeSupportMestrovic.lean) checks all three implications on the original integer sums, including multiplicities in $n$. [SupportGrowthMestrovic.lean](SupportGrowthMestrovic.lean) checks the exact support and congruence-preserving induction step for any periodic local predicate. The fresh-prime argument using the $Q$-adic $L$-function is proved above on paper.

The [source archive](whole-support-mestrovic-lean.tar.gz) includes all seven Lean modules and a replay script. Extract it in an empty directory, then run `sh replay_whole_support_mestrovic.sh /path/to/formal-conjectures` with a built checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
