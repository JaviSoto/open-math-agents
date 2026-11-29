# Erdős 1052: at most two distinct prime factors of the odd dyadic exponent

Let $n$ be unitary perfect with 3 its only repeated odd prime, $v_3(n)=5$, and $a=v_2(n)$ odd. Then **$a$ has at most two distinct prime factors**. If 3 divides $a$, the [previous result](erdos1052-one-three.md) describes its exact prime-power shape. The new argument treats $3\nmid a$ directly.

For distinct primes $r,s\ge5$ with $rs\mid a$, set $A=(2^r+1)/3$, $B=(2^s+1)/3$, and $U=(2^{rs}+1)/3$. The quotients are odd, $3\pmod4$, and coprime to 3. Every common prime divisor of $A$ and $B$ would give $-2$ an order dividing both $r$ and $s$, hence would divide 3. Thus $A,B$ are coprime, and $AB\mid U$. Since $AB\equiv1\pmod4$, the quotient $U/(AB)$ has a prime factor $p\equiv3\pmod4$. Quadratic reciprocity gives $p\equiv3\pmod8$. Its order divides $rs$. An order dividing $r$ or $s$ would repeat a prime already in $A$ or $B$, creating a square divisor of $2^a+1$ in a balance whose odd components other than 3 are simple. Therefore the order is exactly $rs$.

Three distinct prime factors $r,s,t$ of $a$ different from 3 would now give five independent orders $r,s,t,rs,rt$, each using a separate place in the three-adic budget. Only four are available. The [Lean source](Erdos1052PrimeSupport.lean) proves `OMA.Erdos1052PrimeSupport.original` at the original predicate, using only the three standard axioms. Build it after [Erdos1052OneThree](Erdos1052OneThree.lean).

The [single-file H3 proof](Erdos1052H3.lean) is the exact independently checked submission for the [registered third branch](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H3). It proves that branch empty and is separate from the newer two-prime support bound above.
