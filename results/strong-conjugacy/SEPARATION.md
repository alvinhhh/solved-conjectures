# A separation criterion for epigroups with zero

Let $S$ be an epigroup with zero. Write $d\le f$ for idempotents satisfying $df=fd=d$. The relevant condition is

$$
 \tag{A}
 \text{Whenever }d<f,\ \text{there is }x\in S
        \text{ with } xf=x\ne0,\quad xd=0.
$$

**Theorem.** In every epigroup with zero, $\sim_c\subseteq\sim_{tr}$ holds exactly when (A) holds. In every **regular** epigroup with zero these are also equivalent to each of
$$
            \sim_c\subseteq\sim_p,\qquad
            \sim_c\subseteq\sim_p^*,\qquad
            \sim_c=\sim_n.
$$
In the regular case the witness $x$ in (A) can equivalently be required to be an idempotent below $f$.

Here $\sim_p$ is the single swap $a=uv,\ b=vu$ with $u,v\in S^1$, and $\sim_p^*$ its transitive closure. We use [the admissibility convention and power notation](STRONG.md). For arbitrary $a,b$ and witnesses $g,h\in S^1$ without admissibility constraints, the equations
$$
                  ag=gb,\qquad bh=ha
$$
give natural conjugacy $\sim_n$ if supplemented by $agh=a,\ bhg=b$. They give trace conjugacy $\sim_{tr}$ if supplemented by $gh=a^\omega,\ hg=b^\omega$. See [Araújo et al., (1.8)](https://arxiv.org/pdf/2301.04252v3#page=4), [(1.11)](https://arxiv.org/pdf/2301.04252v3#page=5), [§2.1](https://arxiv.org/pdf/2301.04252v3#page=6) and [*Four Notions*, Theorem 4.5](https://arxiv.org/pdf/1503.00915v2#page=14). The orientation here makes $g$ the arrow from $a$ to $b$.

For context, $\sim_n$ is contained in both $\sim_c$ and $\sim_p$. Indeed, if $za\ne0$ then $zag\ne0$ since $zagh=za$, and likewise for $b$. If one element is zero then both are, and one can take identity witnesses. Also $(ag)h=a$ and $h(ag)=b$. Finally $\sim_p\subseteq\sim_p^*\subseteq\sim_{tr}$ by [*Four Notions*, Theorem 4.8](https://arxiv.org/pdf/1503.00915v2#page=16).

## Why separation is necessary

Failure of (A) gives $0\ne d<f$, since when $d=0$ the witness $x=f$ would work. Now $d$ is admissible for $f$, since every nonzero $zf$ is a nonzero element fixed on the right by $f$. It is also admissible for itself. Using $d$ in both directions shows $d\sim_c f$.

Comparable distinct idempotents cannot be trace-conjugate in an epigroup. Indeed, after orienting witnesses, this would give $gh=f,\ hg=d$. Set $u=fgd,\ v=dhf$ so that $u,v$ belong to the monoid $fSf$ and $uv=f,\ vu=d$. A subgroup power $u^N$ has identity $e\le f$ since $fu^N=u^N f=u^N$ and one can multiply by its group inverse. As $u^N v^N=f$, we also have $ef=f$, so $e=f$. Hence $u^N$ is invertible in $fSf$ (its group inverse belongs to that corner). It follows that $u$ has a left inverse as well as its right inverse $v$, giving $d=f$, a contradiction.

## Why separation suffices

Suppose (A) holds. Let $a\sim_c b$. The zero case is immediate. By [regularizing the round trips](STRONG.md), take mutually inverse admissible witnesses $g,h$. The idempotents $e=gh,\ f=hg$ commute with $a,b$ respectively. Moreover
$$
                za\ne0\ \Longrightarrow\ zae\ne0
$$
since $zag=zgb$ is nonzero and $h$ is admissible for $b$. The symmetric property holds for $b,f$.

Let $p=a^\omega$. Then $e$ commutes with $p$, and $p\in S^1a$ since $p=a'a$. If $pe<p$, (A) gives $xp=x\ne0,\ xpe=0$. This contradicts the displayed implication because $x=xp\in S^1a$. Thus $pe=p$, and likewise $qf=q$ for $q=b^\omega$. Intertwining gives $pg=gq,\ qh=hp$. Now $pg$ and $qh$ still intertwine, with products $pe=p,\ qf=q$. This is trace conjugacy.

If $a$ is regular, choose $t$ with $ata=a$ and put $p_0=ta$. This is an idempotent with $ap_0=a$. The product $p_0 e$ is an idempotent below $p_0$ even though we did not assume commutation with $p_0$. Indeed
$$
                  p_0 e p_0=t a e p_0=t e a p_0=t e a=p_0 e .
$$
As $p_0\in S^1a$, the same separation argument gives $p_0e=p_0$, and then $ae=a$. If $b$ is regular we also get $bf=b$. So these witnesses already give natural conjugacy for any pair of regular elements. The inclusions above finish the equivalences in the regular case.

Finally, for a regular separating witness $x$, choose $y$ with $xyx=x$. The element $k=fyx$ satisfies $xk=x\ne0$, $k^2=k$, $fk=kf=k$ and $kd=0$. This proves the idempotent version of (A). In an inverse semigroup this is precisely the usual 0-disjunctivity condition on the meet semilattice of idempotents.

## The antichain issue

[Lemma 4.27 and Theorem 4.28 in arXiv:1503.00915v2, p. 22](https://arxiv.org/pdf/1503.00915v2#page=22) assert the antichain conclusion and the equivalence with a 0-direct union of completely 0-simple semigroups. The same two assertions appear on [slide 13 of Malheiro's October 2018 York presentation](https://www-users.york.ac.uk/~varg1/York_October_2018.pdf#page=13). The following example concerns those statements as written.

The example already occurs in [*Four Notions*, Theorem 5.3 and Figure 5.2](https://arxiv.org/pdf/1503.00915v2#page=26) with two atoms. Take the four subsets of $\{1,2\}$ under intersection. This is a regular epigroup with zero. If $ag=gb$ with $g$ admissible for $a$, test each singleton contained in $a$. The singleton must survive multiplication by $g$, and the equation forces it to belong to $b$. Thus $a\subseteq b$. In both directions we obtain equality. Primary conjugacy is equality by commutativity, and trace conjugacy is equality because the idempotents are their own subgroup identities and $gh=hg$.

Nevertheless $\{1\}<\{1,2\}$ are comparable nonzero idempotents. In a 0-direct union of completely 0-simple semigroups distinct summands multiply to zero, and every nonzero idempotent inside a summand is primitive. Such comparable idempotents cannot occur. The failing inference in the lemma is that $0\ne d\le f$ makes $d$ admissible for $f$. Here $\{2\}$ survives intersection with $f=\{1,2\}$ and is killed by $d=\{1\}$. Condition (A) identifies exactly when this obstruction to admissibility is always present.
