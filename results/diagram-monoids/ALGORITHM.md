# Recognising a partial inner map from a table

For an arbitrary monoid $S$ set $D(s)=\{x:sx=x=xs\}$. We use the elementary maps

$$
\phi_{v,u}:D(vu)\longrightarrow D(uv),\qquad x\longmapsto uxv.
$$

The equations give the indicated range and inverse $\phi_{u,v}$. Products of partial maps in this note are in application order. For ordinary function composition read the product of $A$ then $B$ as $B\circ A$.

The restriction rule in [Endomorphism domains, §1](../endomorphism-domains/PROOF.md) works in every monoid. We recall it to obtain a bounded description, a first-order membership test, and a sharp example for the lengths needed to describe domains.

## 1. A list of tests

Put

$$
E(u,v,t)=\{x\in D(vu):uxv\in D(t)\}.
$$

This is a domain of a product of two generators. The partial identity there is the product of $\phi_{v,u}$, $\phi_{t,1}$, $\phi_{u,v}$ in that order. In particular $D(s)=E(1,s,1)$.

Use all triples $A=(u,v,L)$ with $u,v\in S$ and $L$ a finite list of tests. The map sends $x$ to $uxv$ on

$$
D(vu)\cap \bigcap_{c\in L} E(c).
$$

The empty list with $u=v=1$ names the identity. Every list gives a partial inner map by taking the partial identities followed by $\phi_{v,u}$. Conversely, to append $\phi_{g,h}$ to a word already in this form, append $E(u,v,gh)$ and replace $(u,v)$ by $(hu,vg)$. The new base condition follows from the old ones by the implication

$$
x\in D(vu),\quad uxv\in D(t)\quad\Longrightarrow\quad x\in D(vtu).
$$

Indeed, multiply each fixing equation for $uxv$ by $v$ on the left and $u$ on the right and simplify. The reverse implication without the old conditions need not hold.

For the product of $A$ then $B=(p,q,K)$ take the pair $(pu,vq)$, keep $L$, append $E(u,v,qp)$, and for every $E(a,b,t)$ in $K$ append

$$
E(u,v,ba),\qquad E(au,vb,t).
$$

Under the old base condition, the first of these enforces $uxv\in D(ba)$ and implies $x\in D(vbau)$. The second then enforces $a(uxv)b\in D(t)$. This proves the rule including the domain. In particular, the formula does not replace the word's domain by the possibly larger domain of a single sandwich map.

## 2. A finite membership test

Let $S$ now be finite, let $R\subseteq S^2$ be any relation and write $D=\{x:\exists y,\ (x,y)\in R\}$. The following conditions together are necessary and sufficient for $R$ to be the graph of a partial inner map.

1. There are $u,v\in S$ such that every $(x,y)\in R$ satisfies $x\in D(vu)$ and $y=uxv$.
2. For each $x\notin D$ there are $a,b,t\in S$ with $D\subseteq E(a,b,t)$ and $x\notin E(a,b,t)$.

For necessity, the base condition is itself the test $E(u,v,1)$, so any excluded point fails at least one test. For sufficiency take the pair from condition 1 and one test for each outsider from condition 2. Their intersection with $D(vu)$ is exactly $D$. This proves the claim even for empty $D$, and condition 1 rules out multivalued inputs. A word of at most $3(|S|-|D|)+1$ generators suffices.

These are first-order conditions using just multiplication and $R$. Fixed nested loops over table indices and rescans of the input use deterministic logarithmic workspace. For a separate time bound, given a random-access multiplication table and relation matrix of order $n$, store domain bits and the unique output for each domain point, rejecting collisions. Test all pairs against these outputs. For each of $n^3$ triples first check that it accepts every domain point, then mark every outsider it excludes if it passes. Check that every outsider is marked. This costs $O(n^4)$ table operations and $O(n)$ auxiliary words. The parameter is the size of the monoid, not the degree of a succinct diagram. The test concerns membership in the full partial inner monoid. For related questions with a supplied generating set and a different input model see [Fleischer, Stober, Thumm and Weiß, ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.156).

## 3. Length two is necessary for domains

Take a monoid with identity $1$, an upper left-zero band $\{v,u,t\}$, and three elements $a,b,c$ that are left zeros in the whole monoid. For products of an upper element with a lower element, use

| Left factor | $a$ | $b$ | $c$ |
|---|---|---|---|
| $v$ | $a$ | $b$ | $b$ |
| $u$ | $a$ | $c$ | $c$ |
| $t$ | $a$ | $c$ | $c$ |

Each row selects one representative of each of $\{a\}$ and $\{b,c\}$, so composing two actions keeps the outer one. This proves associativity in the only mixed case requiring a check. Every element is idempotent.

Here $\phi_{v,u}$ sends $(v,a,b)$ to $(u,a,c)$ on $D(vu)=D(v)=\{v,a,b\}$. The next map $\phi_{t,1}$ restricts the outputs to $D(t)=\{t,a,c\}$. Thus $E(u,v,t)=\{a,b\}$. The only elements fixing both $a$ and $b$ on both sides are $1$ and $v$. Each fixes $v$. No intersection of single-generator domains describes this two-step domain.

## 4. Seven is the smallest monoid order

Here is a separate proof of minimality. Call a set bad if it is not an intersection of sets $D(s)$, allowing the empty intersection. By §1 any bad word domain implies some bad $E=E(u,v,t)$. Write

$$
A=D(vu),\quad B=D(uv),\quad R(x)=uxv,\quad F=B\cap D(t).
$$

Then $R:A\to B$ is a semigroup isomorphism with inverse $y\mapsto vyu$ and $R(E)=F$. Multiplicativity uses $xvu=x$ on $A$. Neither $E$ nor $F$ is empty, and $E\ne F$ since $F$ is an intersection. Neither has an identity. In fact if $z$ is an identity of $E$ then $E\subseteq D(z)$. Conversely $x\in D(z)$ implies $x\in A$ since $z\in A$, and $R(z)$ fixes $R(x)$ on both sides. Since $R(z)\in D(t)$, this puts $R(x)\in D(t)$. Thus $E=D(z)$, impossible. An identity of $F$ transfers to $E$. In particular $|E\cup F|\ge3$.

Choose a common positive idempotent exponent $k$ and put $e=(vu)^k$, $f=(uv)^k$. If either is $1$ then $u,v$ are units by finiteness. Cancellation in the fixing equations now gives $E=A\cap D(vtu)$, impossible. Thus $e,f\ne1$ and $1\notin E\cup F$ since $E\subseteq D(e)$ and $F\subseteq D(f)$. Neither $u$ nor $v$ is $1$, as in either case $R$ is the identity on $A=B$. Also $t\ne1$ since $E\ne A$.

For $w\in E$ put $z=e$, and for $w\in F$ put $z=f$. In either case $z\notin SwS$. Indeed $z=rws$ would give $|zS|\le |wS|$ and $|Sz|\le|Sw|$, while $zw=w=wz$ gives inclusions in the other direction. Equality of both principal ideals makes $w$ a unit in $zSz$ by sandwiching its left and right inverses by $z$. A positive power of $w$ would be $z$, putting an identity in the same subsemigroup. Both $e$ and $f$ factor through each of $u,v,e,f$, since for instance $e=vfu(vu)^{k-1}$ and symmetrically for $f$. Hence all four lie outside $E\cup F$.

Also $t\notin F$ as it would be an identity. If $t\in E$ put $b=R(t)\in F$. Then $t=vbu$ and $tb=bt=b$. As above $tS=bS$ and $St=Sb$. Write $t=br$. This gives $t^2=tbr=br=t$ and hence $b^2=b$. It follows that $bt=b^2r=t$, so $t=b\in F$, a contradiction.

If $|S|\le6$, the five elements $u,v,e,f,t$ take at most two values outside $\{1\}\cup E\cup F$.

* For $e\ne f$ these values are $e,f$. If $t=f$ then $F=B$ and $E=A$. If $t=e$ then every $y\in F$ is fixed by both $e,f$, so $vyu=y$ and $E=F$.
* For $e=f$ and $u=e$, each $x\in A$ has $y=R(x)=xv$ and $y=ye=xvu=x$. If $v=e$ instead, $y=ux$ and $y=ey=vux=x$. This gives $E=F$. Otherwise $u=v$ is the only remaining value besides $e$. If $t=e$ then $F=B$. If $t=u=v$ then $vyu=y$ on $F$.

All possibilities contradict badness, proving the minimum among finite monoids.

The [list calculation and finite test](../../lean/DiagramForms.lean) and [seven-element obstruction](../../lean/DiagramNames.lean) are formalised. The word length count, resource bounds and §4 are written deductions. The independent check in [membership.py](membership.py) compares the finite test with direct generation on small tables.
