# Prime avoidance by counting ideals

Here is a second way to finish the unboundedness argument in [Section 2](PROOF.md). It uses only the splitting field, the fundamental identity for prime ideals in a finite extension, and the linear asymptotic for ideal counts. It does not give the exact densities of [Section 3](PROOF.md).

**Lemma.** If $F\in\mathbb Z[X]$ has no real zero, then for every $N$ there is a rational prime $p>N$ such that $F$ has no zero modulo $p$.

The underlying splitting principle is classical. A nontrivial extension of number fields has infinitely many primes downstairs that do not split completely. See [Kedlaya, *Notes on class field theory*, Corollary 2.4.12](https://kskedlaya.org/cft/sec_zeta.html). We give the needed quadratic case directly, so that the proof does not require a density theorem.

## An invariant prime away from a prescribed element

Let $L$ be a number field with an automorphism $\sigma$ satisfying $\sigma^2=1$, and $K$ its fixed field. Then $[L:K]\le2$. Fix a nonzero $z\in\mathcal O_L$. We claim that there is a nonzero prime ideal $Q$ of $\mathcal O_L$ such that $\sigma(Q)=Q$ and $z\notin Q$.

Otherwise, outside the finite set $S$ of prime ideals of $\mathcal O_K$ lying below a divisor of $(z)$, every nonzero prime $P$ has two distinct primes $Q,\sigma^{-1}(Q)$ above it. In fact, choose any $Q$ above $P$. Its conjugate is distinct by assumption and has the same contraction since $\sigma$ fixes $K$. The identity $\sum_{Q\mid P} e_Q f_Q=[L:K]$ and positivity force both residue degrees to be one. Both primes therefore have absolute norm $\mathrm N P$.

Choose an ordering of each such pair. Given nonzero integral ideals $I,J$ of $K$ coprime to $S$, lift each factor of $I$ to the first prime and each factor of $J$ to the second, preserving multiplicities. Take the product in $L$. Unique factorization of ideals and contraction recover both $I$ and $J$. The map is injective and the output has norm $\mathrm N I\,\mathrm N J$.

Let $A(x)$ count the eligible ideals of $K$ of norm at most $x$ and let $B(x)$ count all nonzero integral ideals of $L$ of norm at most $x$. By [the asymptotic for ideal counts, Theorem 19.8](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec19.pdf#page=7),
$$
 A(x)/x\longrightarrow c>0,\qquad B(x)/x\longrightarrow d>0.
$$
Indeed, when excluding a new prime $P$ from the first count, subtract the previous count at $x/\mathrm N P$. Division by $P$ is a bijection onto that smaller set. This multiplies the leading constant by $1-1/\mathrm N P>0$.

For any finite collection $T$ of eligible ideals, the injection implies
$$
 \sum_{I\in T} A(x/\mathrm N I)\le B(x).
$$
Divide by $x$ and pass to the limit with $T$ fixed. We get $\sum_{I\in T} c/\mathrm N I\le d$, giving a convergent sum over all eligible ideals. But even after deleting any fixed finite set of $m$ ideals the sum up to $x$ is at least $c(A(x)-m)/x$, which tends to $c^2>0$. This contradicts convergence. The invariant prime exists.

## Reducing a polynomial without real zeros

Take the splitting field $L$ of $F$ in $\mathbb C$ with complex conjugation $\sigma$. Write $a\ne0$ for the leading coefficient, and list the roots $\alpha_1,\ldots,\alpha_n$ with multiplicity. Each $b_i=a\alpha_i$ is an algebraic integer by the monic equation obtained by clearing the leading coefficient. Each $\sigma(b_i)-b_i$ is nonzero. Choose $Q$ as above with
$$
 z=N!\,a\prod_{i=1}^n(\sigma(b_i)-b_i).
$$
The residue characteristic $p$ exceeds $N$, since otherwise $Q$ contains $N!$. If $F$ has a root modulo $p$, choose any integer representative $r$. Then $Q$ contains
$$
 a^n F(r)=a\prod_{i=1}^n(ar-b_i).
$$
Since $a\notin Q$, some $ar-b_i$ lies in $Q$. Applying $\sigma$ and subtracting puts $\sigma(b_i)-b_i$ in $Q$, contradicting the choice of $z$. This argument also handles a nonzero constant polynomial, with the empty product equal to one.

Apply the lemma to the single polynomial that controls **all** patterns up to the chosen support bound. A prime with no root excludes every admissible slope at once.
