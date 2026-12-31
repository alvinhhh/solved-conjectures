# Coordinates from individual corners

Let $S$ be an epigroup. Use $M=S^1$, the left annihilator $L$ (empty throughout if there is no zero), and the commutator subspace $K$ of $\mathbb Q[S]$ as in [the general tests](PROOF.md). An idempotent $p\in M$ gives a local monoid $pMp$ with identity $p$.

For $u,v\in M$ impose the following condition.
$$
\tag{U}
 uvu=u,\quad vuv=v
 \quad\Longrightarrow\quad
 uv=vu=p\text{ and } ux=xu\text{ for all }x\in pMp .
$$
It says that no distinct idempotents are $\mathcal D$-related and **the units in each corner commute with its entire corner**. In particular the subgroups are abelian. For each $p^2=p$ and $w\in pMp$ form the fibre
$$
                  D_{p,w}=\{a\in S:ap=pa=w,\ L(a)=L(w)\}.
$$

**Theorem.** The following are exact tests.
* $\sim_c\cap\sim_{tr}$ is equality if and only if (U) holds and $a\mapsto a''$ is injective on every $D_{p,w}$.
* $\sim_c\cap\sim_p^*$ is equality if and only if (U) holds and $\langle D_{p,w}\rangle\cap K=0$ for every $p,w$.

Here $\langle D_{p,w}\rangle$ is the span of the basis vectors of the indicated elements. Thus one can test the two questions by using the same fibres and changing only the second coordinate.

## Proof

**Necessity of (U).** A violation of $uv=vu$ gives distinct idempotents in both relations, using the mutually inverse arrows as in [the general tests](PROOF.md). Now let $uv=vu=p$ and $x\in pMp$. For $y=vxu$, we have
$$
               (xu)v=x,\qquad v(xu)=y,\qquad xu=uy,\qquad yv=vx .
$$
The intertwiners are admissible since $xuv=x$ and $yvu=y$. Thus $x=y$ is necessary for either identity intersection, using the primary-to-trace inclusion on an epigroup. This gives $xu=ux$. When $x$ is a newly adjoined identity commutation is automatic.

**Reduction of c-conjugacy.** Assuming (U), two elements are c-conjugate if and only if they occur in one common $D_{p,w}$. Membership gives the witnesses $p,p$ directly. Conversely choose mutually inverse admissible witnesses $u,v$ for a c-pair $a,b$ by [regularizing the two round trips](https://github.com/alvinhhh/solved-conjectures/blob/main/results/strong-conjugacy/STRONG.md). This step uses the epigroup hypothesis. We include the details. If $xz=zy$, choose $N$ so both $x^N,y^N$ belong to subgroups. Multiply $x^N z=z y^N$ on the left by the group inverse of $x^N$ to obtain $x^\omega z=x^\omega z y^\omega$, since the right side of the multiplied equation is fixed by right multiplication by $y^\omega$. Using the group inverse of $y^N$ on the right of the original equation gives $z y^\omega=x^\omega z y^\omega$. Thus $x^\omega z=z y^\omega$. With $x'$ the inverse of the group part, $x'z=x'z y y'=x'x z y'=z y'$.

Now from admissible $g,h$ use $u=(gh)^\omega g,\ v=h(gh)'$, so $u=g(hg)^\omega$ and $v=(hg)'h$. The identities just proved show that $u,v$ intertwine $a,b$, since the round trips $gh,hg$ commute with $a,b$ respectively. The products are $(gh)^\omega$ and $(hg)^\omega$. Each power of $gh$ preserves the nonzero left multiples of $a$ because the two original witnesses do so in succession. A subgroup power then gives the same for $(gh)^\omega$ and hence $u$. Indeed a subgroup power factors through its group identity. Thus a nonzero $za$ gives $za(gh)^\omega=zauv\ne0$, forcing $zau\ne0$. Similarly $zb\ne0$ gives $zb(hg)^\omega=zbvu\ne0$, forcing $zbv\ne0$.

Now $p=uv=vu$ commutes with both $a,b$ by intertwining. Successive admissibility gives $L(a)=L(ap)$ and $L(b)=L(bp)$. Since $ap,bp\in pMp$ we have
$$
                     (ap)u=au=ub=u(bp)=(bp)u .
$$
Multiplying by $v$ yields $ap=bp$, as required.

Under (U), trace equivalence is exactly equality of group parts by [the proof for arbitrary semigroups](PROOF.md). Primary components correspond to basis vectors of $\mathbb Q[S]/K$. Applying these tests inside each common fibre proves the theorem.

## Canonical first coordinate with descending chain condition

Order idempotents by $p\le q$ if $pq=qp=p$. Suppose (U) holds. For $a\in S$ define
$$
        I(a)=\{p\in M:p^2=p,\ pa=ap,\ L(ap)=L(a)\}.
$$
This set contains $1$ and is downward directed. In fact for $p,q\in I(a)$ the idempotent $r=(pq)^\omega$ is in $I(a)$ and lies below both $p,q$.

To verify the order assertion, let $x=pq$, $y=qp$. We have $x^\omega p=p y^\omega$, using $xp=py$ and the subgroup-power identity from [the regularization proof](https://github.com/alvinhhh/solved-conjectures/blob/main/results/strong-conjugacy/STRONG.md). The elements $x^\omega p$ and $q x'$ have products $x^\omega$ and $y^\omega$ and are mutually inverse. Indeed $x^\omega p q x'=x^\omega$ and $q x'x^\omega p=q x'p=qp y'=y^\omega$, and the two factors are fixed on the left and right respectively by $x^\omega$. Thus $x^\omega=y^\omega$ by (U). As $p x^n=x^n=x^n q$ for $n>0$, multiplying a subgroup power by its group inverse gives $p r=r=r q$. Interchanging $p,q$ gives the other two equations.

The element $a$ commutes with $pq$ and hence with $r$. A nonzero $za$ gives $zap=zpa\ne0$ and then $zapq\ne0$. Iteration and the subgroup-power argument give $zar\ne0$. This proves directedness, with the annihilator test vacuous without zero.

Suppose now that idempotents satisfy the descending chain condition, as in every finite semigroup. Directedness makes the minimal member $p_a$ of $I(a)$ unique and least. Then
$$
                         a\sim_c b\quad\Longleftrightarrow\quad
                            a p_a=b p_b .
$$
Indeed if $a,b\in D_{p,w}$, their admissible commuting idempotents below $p$ coincide. For each $q\le p$, the tests on $a$ only use $aq=wq$, $qa=qw$ and $L(a)=L(w)$, and the same holds for $b$. Therefore $p_a=p_b$ and the compressions agree. Conversely $a\sim_c ap_a$ by the same fibre, and similarly for $b$.

Consequently, on finite epigroups satisfying (U), $a\mapsto (ap_a,a'')$ gives the two actual class labels for c and trace. For primary closure replace $a''$ by the image of $[a]$ in the vector-space quotient. This recovers all incidences, including the pairs of labels that never occur. For a [quadratic finite-table algorithm and matching query lower bounds](TABLE.md), it suffices to retain one mutual inverse per regular element and the sizes of the annihilators.
