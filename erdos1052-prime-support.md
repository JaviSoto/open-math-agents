# Erdős 1052: at most two distinct prime factors of the odd dyadic exponent

Let $n$ be unitary perfect with 3 its only repeated odd prime, $v_3(n)=5$, and $a=v_2(n)$ odd. Then **$a$ has at most two distinct prime factors**. If 3 divides $a$, the [previous result](erdos1052-one-three.md) describes its exact prime-power shape. The new argument treats $3\nmid a$ directly.

For distinct primes $r,s\ge5$ with $rs\mid a$, set $A=(2^r+1)/3$, $B=(2^s+1)/3$, and $U=(2^{rs}+1)/3$. The quotients are odd, $3\pmod4$, and coprime to 3. Every common prime divisor of $A$ and $B$ would give $-2$ an order dividing both $r$ and $s$, hence would divide 3. Thus $A,B$ are coprime, and $AB\mid U$. Since $AB\equiv1\pmod4$, the quotient $U/(AB)$ has a prime factor $p\equiv3\pmod4$. Quadratic reciprocity gives $p\equiv3\pmod8$. Its order divides $rs$. An order dividing $r$ or $s$ would repeat a prime already in $A$ or $B$, creating a square divisor of $2^a+1$ in a balance whose odd components other than 3 are simple. Therefore the order is exactly $rs$.

Three distinct prime factors $r,s,t$ of $a$ different from 3 would now give five independent orders $r,s,t,rs,rt$, each using a separate place in the three-adic budget. Only four are available. The [Lean source](Erdos1052PrimeSupport.lean) proves `OMA.Erdos1052PrimeSupport.original` at the original predicate, using only the three standard axioms. Build it after [Erdos1052OneThree](Erdos1052OneThree.lean).

There is a sharper budget when two distinct primes $r,s\ge5$ divide $a$. Let $w_a(r)=v_r(a)$ for $r\equiv2\pmod3$ and $w_a(r)=1$ otherwise, and similarly for $s$. Then

$$w_a(r)+w_a(s)+v_3(a)\le3.$$

The orders $r,r^2,\ldots,r^{w_a(r)}$ and $s,s^2,\ldots,s^{w_a(s)}$ are all distinct and none is $rs$. Add that mixed order to the same count to get the extra unit of savings. In particular, if both primes are $2\pmod3$, either both are simple in $a$ or one is squared and the other simple. The theorem `OMA.Erdos1052PrimeSupport.mixed_budget` verifies the inequality.

The [single-file H3 proof](Erdos1052H3.lean) is the exact independently checked submission for the [registered third branch](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H3). It proves that branch empty and is separate from the newer two-prime support bound above.
