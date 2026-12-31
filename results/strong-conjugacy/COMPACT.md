# Compact power closures and strong witnesses

[Problem 6.12 of Araújo, Kinyon, Konieczny and Malheiro, *Four Notions of Conjugacy for Abstract Semigroups*, arXiv:1503.00915v2, p. 33](https://arxiv.org/pdf/1503.00915v2#page=33) asks for natural classes where strong o-conjugacy equals o-conjugacy. The following class extends beyond epigroups.

**Theorem.** Let $S$ be a Hausdorff semigroup with separately continuous multiplication. Suppose that for every $x\in S$ the closure in $S$ of its positive powers is compact. Then $\sim_{so}=\sim_o$. If $S$ has an isolated zero then also $\sim_{sc}=\sim_c$. The assertion about c-conjugacy can fail in a compact metrizable topological monoid with a nonisolated zero.

In particular the first conclusion applies to compact Hausdorff topological semigroups and to profinite semigroups. It also holds for semigroups on which such a topology exists.

## The factor used by the witnesses

For $a,b\in S$ suppose $g,h\in S^1$ satisfy $ag=gb$ and $bh=ha$. This is o-conjugacy. Put $x=gh$, which commutes with $a$. If $x$ is an externally adjoined identity then $g=h=1$, and there is nothing to prove.

It suffices algebraically to have $e,t$ commuting with $a$ such that $e^2=e=xt$. Indeed, put
$$
                      u=eg,\qquad v=hte.
$$
Then $au=ub$, $bv=va$, and $uv=exte=e$. Since $eu=u$ and $ve=v$ this gives $uvu=u$ and $vuv=v$, as required. In particular, a topology-free sufficient condition is that for each $x$ the centre of its centralizer contains some $t$ with $xt$ idempotent.

Let $K$ be the closure of the positive powers of $x$. It lies in the centre of the centralizer of $x$, since each commutation equation with a fixed element defines a closed set. In particular any two elements of $K$ commute. It is also a subsemigroup. Indeed, multiplication by a power sends $K$ into $K$ by continuity, and fixing an arbitrary member of $K$ and taking closures a second time gives $KK\subseteq K$.

Here is the classical compact idempotent argument, included to identify the factor $t$. For the classical jointly continuous case see [Numakura, *On bicompact semigroups*, Lemmas 3 and 4](https://doi.org/10.18926/mjou/33720). Choose a minimal nonempty compact subsemigroup $M$ of $K$ by the chain intersection property and Zorn's lemma. For $z\in M$, $zM$ is another nonempty compact subsemigroup inside $M$, hence equals $M$. The set of $w\in M$ such that $zw=z$ is thus a nonempty closed subsemigroup, hence all of $M$. Taking $w=z$ gives an idempotent $e=z$. Now $xK$ is compact and contains every power of exponent at least two. By continuity, $ex^n\in xK$ for every $n\ge1$, and taking closures again gives $e=e^2\in xK$. We may therefore take $t\in K$ with $xt=e$. This proves the first conclusion.

For example, let $D$ be the nonnegative integers under addition with an absorbing point $\infty$, topologized by the one-point compactification of the discrete integers in $D$. The monoid $D\times G$ works for any discrete torsion group $G$, even infinite, since the powers project into a finite subgroup of $G$. It is not an epigroup, as the positive powers of $(1,1_G)$ have strictly increasing finite first coordinate and no element of positive finite first coordinate lies in a subgroup. Here o-conjugacy is exactly conjugacy of the group coordinates. Project the equations to $G$ for necessity and pair a group conjugator and its inverse with $\infty$ for sufficiency. Taking a nonabelian $G$ gives both distinct conjugate elements and pairs that are not conjugate.

## The role of zero

For c-conjugacy the initial $g,h$ also satisfy the admissibility conditions of [equation (1.3)](https://arxiv.org/pdf/1503.00915v2#page=2). If one of $a,b$ is zero both are zero and the identity witnesses work. Otherwise, for $za\ne0$, $z\in S^1$, the product $zag$ is nonzero and equals $zgb$. Thus it can next be multiplied by $h$ without vanishing, giving a left multiple of $a$ again. Iteration shows $za x^n g\ne0$ for every positive $n$. Likewise $wb h x^n\ne0$ whenever $wb\ne0$. When zero is isolated, nonzero elements form a closed set. Separate continuity therefore permits $n$th powers in these two tests to be replaced by any member of $K$. Using $e$ and $te$ respectively proves admissibility of $u,v$.

For necessity of a qualification, take the free monoid on two letters $p,q$ and adjoin an absorbing zero as its point at infinity. This is compact and metrizable, with jointly continuous product. Each word has only finitely many factorizations, so the inverse image of each isolated singleton is a finite set of isolated pairs and is closed as well as open. This also yields continuity for the cofinite neighbourhoods of zero. The words $pq,qp$ are c-conjugate via $p,q$, since no product of words vanishes. Neither witness in a strong admissible pair could be zero. Word length in $ghg=g$ would then force both witnesses to be empty words, which would force $pq=qp$. This proves the failure.
