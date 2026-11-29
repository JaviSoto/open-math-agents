# A tame Frobenius extension at 3,664,249, and a small-degree census

Let $p=3\,664\,249$. The unique degree-eight subfield $K$ of $\mathbb Q(\zeta_p)$ has relative class number

$$h^-(K)=217\,718\,682\,833=59\,417\cdot p.$$

There is a Galois extension of $\mathbb Q$ with group $C_p\rtimes C_8$, with faithful action, ramified at the single **finite** prime $p$ and tamely there. It is cyclic and unramified of degree $p$ over $K$. The character-sum calculation for this example is independent of the irregular-prime tables.

The example is isolated in the following precise ranges:

* Among all abelian fields of prime conductor $p<2^{31}$ and degree at most eight, $K$ is the only field with class number divisible by its conductor. The same uniqueness holds through degree thirteen.
* Through degree 64 there are **28** such fields, over 23 conductors. In each case the $p$-part of the class number is exactly $p$.
* For $p<2^{31}$ and $2\le d\le64$, exactly **23 pairs** $(p,d)$ admit a tame Galois extension with group $C_p\rtimes C_d$, faithful action, unramified at every finite prime other than $p$. For each listed pair this extension is unique in a fixed algebraic closure of $\mathbb Q$.

These completeness statements use the published [Hart–Harvey–Ong survey](https://doi.org/10.1090/mcom/3211) of irregular pairs, Vandiver's conjecture and cyclotomic class numbers up to $2^{31}$. We reinterpret their data; we do not recompute their survey or assert that the octic example was absent from every class-number database.

## Which characters can contribute?

For $d\mid p-1$ let $K_d$ be the degree-$d$ subfield of $\mathbb Q(\zeta_p)$. Every abelian field over $\mathbb Q$ of conductor $p$ has this form. If $K_d$ is real, extension of ideals embeds the $p$-primary class group into that of the full real cyclotomic field: the composite of extension and norm raises a class to a power prime to $p$. Vandiver's conjecture, verified in the indicated range, therefore excludes a real contribution. The same reasoning applies to $K_d^+$ if $K_d$ is imaginary.

Let $k$ run over the irregular indices at $p$, and define

$$b(p,k)=\frac{p-1}{\gcd(k-1,p-1)}.$$

Then throughout this range

$$v_p h(K_d)=\#\{k:\ (p,k)\text{ irregular},\quad b(p,k)\mid d\}.$$

Here is the normalization. Write $\omega$ for the Teichmüller character. On the nonexceptional odd branch $\chi=\omega^{k-1}$ the [Kummer comparison](bacher-local-heights.md) identifies $p\mid B_{1,\chi}$ with $p\mid B_k$ for $2\le k\le p-3$. The valuations of the nonexceptional factors sum to $v_p h^-(\mathbb Q(\zeta_p))$ by the [relative class-number formula](https://pari.math.u-bordeaux.fr/dochtml/html/Galois_theory_and_class_field_theory.html#subcyclohminus). In the verified range this equals $i(p)$, the number of these positive valuations, so each is one. The character occurs in $K_d$ exactly when its order $b(p,k)$ divides $d$. In a proper subfield both the roots-of-unity factor and Hasse's unit index are prime to $p$. In the full cyclotomic field the one exceptional factor $B_{1,\omega^{-1}}$ has valuation $-1$, canceled by the factor $p$ in the number of roots of unity. This gives the formula, including at small conductors.

The [full list](cyclotomic-small-orders.txt) has columns $p,k,b$ followed by the census totals. All 23 conductors are distinct. Give each its degree $b$ and every multiple $d\le64$ of $b$ dividing $p-1$. The five additional fields occur at

$$
(p,d)=(631,42), (1201,48), (1040101,60), (3664249,24), (3664249,56).
$$

There is no row with $b<8$, and the only $b\le13$ row is $(3\,664\,249,1\,374\,094,8)$.

## The Galois extension

Suppose first that $G=C_p\rtimes C_d$ acts as in the statement, with $d\ge2$. The fixed field of $C_p$ is an abelian degree-$d$ extension ramified only at $p$. Its conductor is $p$: at $p$ it is tame, and a nontrivial extension of $\mathbb Q$ cannot be unramified at every finite prime. Hence its fixed field is $K_d$. The extension over $K_d$ is cyclic of degree $p$ and unramified at finite places, since tame inertia intersects $C_p$ trivially. An odd-degree Galois extension cannot ramify at a real place either. By the [Hilbert class field theorem](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/kedlaya.pdf), $p\mid h(K_d)$.

Conversely, for each of the 28 fields the unique cyclic unramified degree-$p$ extension is characteristic in its Hilbert class field and Galois over $\mathbb Q$. The conjugation action on its group $C_p$ agrees, by Artin reciprocity, with the action on the $p$-part of the class group, also $C_p$. At the **smallest** degree $b$ belonging to a conductor this action is faithful. Otherwise a nontrivial subgroup $H\subset\operatorname{Gal}(K_b/\mathbb Q)$ would fix the class group of order $p$ on this component. Extending its ideal norm back from $K_b^H$ raises each fixed class to $|H|$, coprime to $p$. The proper subfield would then have class number divisible by $p$, contrary to the census formula.

For degree a proper multiple of $b$, extension of ideals from $K_b$ already fills the order-$p$ class group component, by the same norm argument and the equality of its size. Thus the action factors through $\operatorname{Gal}(K_b/\mathbb Q)$ and cannot be faithful. Finally a lift $s$ of a generator of the faithful cyclic quotient satisfies $s^d\in C_p$, fixed by conjugation by $s$. The nontrivial action has no nonidentity fixed point, so $s^d=1$ and the extension is the claimed semidirect product. It is tame at $p$ because it is unramified over the tame field $K_b$. This proves uniqueness and both directions of the 23-pair classification.

## Direct calculation for the octic example

The integer $g=11$ is a primitive root modulo $p$; $p-1=2^3\cdot3\cdot7\cdot17\cdot1283$. Take the character $\chi(g)=z=\zeta_8$. Its four odd conjugates are all the odd characters of $K$. Directly summing $B_{1,\chi}=p^{-1}\sum_{a=1}^{p-1}a\chi(a)$ in $\mathbb Z[z]$ gives

$$B_{1,\chi}=-433+975z+191z^2+381z^3.$$

The resultant with $z^4+1$ is $1\,741\,749\,462\,664$. Here $w(K)=2$ since $K$ is a proper subfield of $\mathbb Q(\zeta_p)$. Its units are all real: for a unit $u$, Kronecker's theorem gives $u/\bar u\in\{\pm1\}$. At the totally ramified prime above $p$, conjugation acts trivially on the residue field, so $u/\bar u\equiv1$. As $p$ is odd it cannot be $-1$. The relative class-number formula therefore divides the resultant by eight, giving the displayed $h^-$. Its $p$-primary minus component alone has order $p$; Vandiver is not needed to exhibit the octic extension. Indeed conjugation acts as $-1$ on this component; as conjugation is the fourth power of a generator of $C_8$, that generator has action of order eight.

One defining polynomial is

$$\begin{aligned}
x^8+x^7+229016x^6-190483694x^5-100328731783x^4
&-106006109234859x^3\\
{}+51242697350518286x^2+11474792887062678840x
&+23282394894778391521664.
\end{aligned}$$

It is the polynomial of the Gaussian period $\eta_0=\sum_{a\in\langle g^8\rangle}\zeta_p^a$. The eight periods from the multiplicative cosets are linearly independent: a dependence gives a rational polynomial of degree at most $p-1$, with constant term zero, vanishing at $\zeta_p$; it must be the zero polynomial. Thus the period generates $K$. The [calculation](octic_conductor.py) counts solutions of $a+b=c$ in the cosets to obtain the integral multiplication matrix of $\eta_0$ and its characteristic polynomial. The field discriminant is $p^7$ by conductor–discriminant; the polynomial discriminant divided by $p^7$ is independently checked to be a nonzero square.

## Reproduction

The first run reads [the HHO archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2) with the previously published [authenticated streaming driver](bacher_prime_spectrum.py) and [digest check](missing_squareclasses.py). The second computes all 28 relative class numbers **without any irregular-index lookup**, using ordinary integer residue sums and exact cyclotomic resultants; it also checks the predicted individual $p$-adic embeddings. The octic calculation additionally reproduces the weighted moment from an independent half-character sum, classifying residues by exponentiation rather than by the primitive-root walk.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra cyclotomic_small_orders.cpp -o /tmp/cyclotomic_orders
python3 bacher_prime_spectrum.py twobillion.tar.bz2 /tmp/cyclotomic_orders --report cyclotomic-small-orders.txt
c++ -std=c++17 -O3 -Wall -Wextra cyclotomic_cosets.cpp -o /tmp/cyclotomic_cosets
uv run --with python-flint python cyclotomic_class_census.py cyclotomic-small-orders.txt /tmp/cyclotomic_cosets
uv run --with python-flint python octic_conductor.py
~~~

As a third independent check of the octic class number, PARI/GP 2.19.1 with a 128 MB PARI stack (`gp -q -f -s 128M`) returned:

~~~gp
p=3664249; subcyclohminus([p,[lift(Mod(11,p)^8)]])
%1 = [217718682833, 1]
~~~

The second output entry is Hasse's unit index. The arithmetic computations and class-field argument here are separate from the Lean proofs in the preceding Bacher notes.
