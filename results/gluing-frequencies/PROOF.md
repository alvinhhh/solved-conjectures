# How often is a gluing bland?

[Question and sources](README.md) · [General Lean theorem](../../lean/GlueGeneral.lean)

## The formula

Let $A,B$ be additive submonoids of $\mathbb N_0$. An atom is a positive element that cannot be written as a sum of two positive elements of the monoid. An admissible pair consists of positive non-atoms $x\in A$ and $y\in B$ with $\gcd(x,y)=1$. It gives the gluing

$$G=yA+xB.$$

Assume at least one admissible pair exists. We count **ordered pairs** $x,y<N$, with each admissible pair counted once. This is the square-cutoff convention used to compute the proportion in [Theorem 5.7](https://vadim.sdsu.edu/bckmopp.pdf#page=17). Different presentations of the same monoid can contribute separately.

Write $L_S(n)$ for the set of lengths of factorizations of $n$ into atoms of $S$. A gap is a difference between consecutive distinct lengths in such a set. Let $D_S$ be the largest gap, or zero if there are none. When $D_S>0$, define

$$\operatorname{LD}(S)=\inf_{n:\, |L_S(n)|>1}
\frac{|L_S(n)|-1}{\max L_S(n)-\min L_S(n)}.$$

The monoid is **bland** if this equals $1/D_S$, and **tasty** if it is greater. We will show that every admissible gluing has a positive maximum gap.

Let $a,b$ be the smallest and largest atoms of $A$ and $c,d$ those of $B$. Put $D=\max(D_A,D_B)$. For $D>0$ let $C$ mean that at least one factor with maximum gap $D$ is bland. For $t\ge 0$ put

$$H(t)=\begin{cases}
t/2 & 0\le t\le 1,\\
1-1/(2t)&t\ge 1.
\end{cases}$$

**Theorem.** The limiting proportion of bland gluings is

$$p=\begin{cases}
1 & D=0,\\
H(d/a)-H(c/b) & D>0\text{ and }C,\\
0 & D>0\text{ and }C\text{ fails}.
\end{cases}$$

The limiting tasty proportion is $1-p$. All four atom values refer to the original monoids, even if their atoms have a common divisor.

For example, a nonfree bland factor glued to itself gives tasty proportion $a/b$, since $H(b/a)-H(a/b)=1-a/b$. A tasty factor glued to itself gives tasty proportion one. A limiting proportion of zero alone gives no finiteness assertion.

## 1. Normalization

Every nonzero additive submonoid $S$ has the form $gS_0$ for $g>0$ and $S_0$ cofinite. To see this, choose the least positive difference $g$ between two elements $u,u+g$ of $S$. For $z=qg+r\in S$ with $0\le r<g$, both $qu+z$ and $q(u+g)$ belong to $S$, so their difference $r$ must vanish. Thus $S_0=\{t:gt\in S\}$ contains consecutive integers $u/g,u/g+1$. They generate a cofinite monoid, including the case $u=0$.

Dilation preserves atoms up to the same scale, and transports factorizations bijectively, so $L_{gS_0}(gn)=L_{S_0}(n)$. It preserves maximum gaps, length density and both designations. Write

$$A=gA_0,\qquad B=hB_0,\qquad x=gX,\qquad y=hY.$$

Admissibility gives $\gcd(g,h)=\gcd(X,Y)=1$ and gives admissibility of $X,Y$ in $A_0,B_0$. Moreover

$$yA+xB=gh(YA_0+XB_0).$$

We first prove a classification with both parameters large for cofinite factors. At the counting step we will retain the original square and the original coprimality condition. See [normalization and lengths](../../lean/GlueScaling.lean) and [transport of the classification](../../lean/GlueScaleRegion.lean).

## 2. A criterion for equality in the density bound

For now let $S$ be cofinite and let $H_0$ be an integer from which every integer belongs to $S$. Every positive element factors into atoms by descent. There are finitely many atoms since every $n\ge 2H_0+2$ splits as $(H_0+1)+(n-H_0-1)$. Let $M$ be the largest atom. A length at $n$ is at most $n$, so each length set is finite.

A finite nonempty set has all successive gaps at most $q$ exactly when any two of its elements can be joined in the set by steps of absolute size at most $q$. For $n\ge H_0+2M$, group factorizations by a chosen first atom $v$. Each group contributes $1+L_S(n-v)$. The groups for $v,w$ intersect because $n-v-w$ can be factored. Induction therefore bounds all gaps by the largest gap at degrees below $H_0+2M$, or zero if there is none. This proves existence of the maximum. Two distinct atoms $r,s$ give lengths $s,r$ at $rs$. Thus among cofinite factors, precisely $\mathbb N_0$ has no gaps.

Write $q=D_S>0$. Say a length set is a **witness** for $q$ if it has at least two elements and every two distinct elements differ by at least $q$. Since all successive gaps are at most $q$, each nontrivial length set has density at least $1/q$, with equality exactly at witnesses. We still have to exclude equality at an unattained infimum.

If there is no witness, choose a degree $m$ and lengths $u<v$ with $v-u<q$. They exist because some length set is nontrivial and each such set contains a short pair. For each $n\ge H_0+m$, take $k=\lfloor(n-H_0)/m\rfloor$ and fix a length $r$ at degree $n-km$. The $k+1$ lengths

$$r+ku+i(v-u),\qquad 0\le i\le k,$$

belong to $L_S(n)$. Between consecutive displayed lengths the sum of the deficits $q-\text{gap}$ is at least one, even when other lengths intervene. Hence, with $l=|L_S(n)|$ and $s=\max L_S(n)-\min L_S(n)$,

$$s+k\le q(l-1),\qquad s\le n\le k(H_0+2m).$$

For $n<H_0+m$ with two or more lengths the same inequalities hold with $k=1$ by using a short pair in that set. Every density in the infimum is therefore at least $(1+1/(H_0+2m))/q$. This proves that blandness is equivalent to existence of a witness.

[Finite gap bound](../../lean/GlueConductor.lean) · [Infimum argument](../../lean/GlueDensity.lean) · [Free factors](../../lean/GlueFree.lean)

## 3. How the length sets fit together

Let $A,B$ now be cofinite and $x,y$ admissible. The gluing $G$ is cofinite. Indeed, if $H_A,H_B$ are conductor bounds then all integers at least $yH_A+xH_B+(x-1)(y-1)$ are in $G$ by the two-generator Frobenius bound.

The atoms of $G$ are the disjoint union of $y$ times the atoms of $A$ and $x$ times those of $B$. To justify this, if $yu=yv+xw$ with $v\in A,w\in B$, coprimality gives $w=ky$ and $u=v+kx$. For an atom $u$ this forces $k=0$, because $x$ already splits in $A$. It follows by combining the two terms of any proposed decomposition of $yu$ that $yu$ remains an atom. The symmetric argument applies on the right and the same divisibility argument prevents overlap. These elements generate $G$, so there are no others. In particular $G$ has at least two atoms and hence $D_G>0$.

For fixed $n$, each solution of $n=yu+xv$ with $u\in A,v\in B$ contributes the set of sums $L_A(u)+L_B(v)$. Their union is $L_G(n)$. Successive solutions in order of increasing $u$ differ by $(x,-y)$. Indeed any two solutions differ by an integral multiple of this vector, and each intermediate first coordinate is obtained from the smaller first coordinate by adding copies of $x$. The same applies to the second coordinate from the opposite endpoint.

Two useful special cases follow.

* For $u<x$ we have $L_G(yu)=L_A(u)$. Likewise, for $v<y$ we have $L_G(xv)=L_B(v)$.
* At $xy$ exactly the two solutions $(x,0),(0,y)$ occur. Write $F=L_G(xy)=L_A(x)\cup L_B(y)$.

Adjacent solutions $(u,v+y)$ and $(u+x,v)$ contribute sets containing, respectively, $r+L_B(y)$ and $r+L_A(x)$ for any $r\in L_A(u)+L_B(v)$. In particular a length set with more than one solution contains a translate of $F$. Each of the individual sumsets is connected by steps at most $D$ by moving one summand at a time. Thus if the gaps of $F$ are at most $D$, these translates connect all adjacent sumsets and give $D_G\le D$.

[Factorizations and atoms](../../lean/GlueFibres.lean) · [Adjacent solutions and gap bounds](../../lean/GlueBounds.lean)

## 4. When both parameters are large

Suppose $D>0$. For all sufficiently large admissible $x,y$, we claim

$$G\text{ is bland}\quad\Longleftrightarrow\quad C
\text{ holds and every gap of }F\text{ is at most }D.$$

Choose a fixed degree $n$ exhibiting a gap of size $D$ in one of the factors, say $A$. For $x>n$ that gap survives at $yn$ in $G$, so $D_G\ge D$. For $x$ sufficiently large, $x-n\in A$ as well. Choosing any length there shows that $F$ contains a translate of $L_A(n)$. The analogous statements hold if the chosen gap is in $B$.

If $C$ holds, choose a fixed witness in a bland factor of maximum gap $D$. Its length set survives unchanged in $G$ once the corresponding parameter exceeds its degree. When the gaps of $F$ are at most $D$, Section 3 now gives $D_G=D$, so this witness makes $G$ bland.

Conversely, suppose $G$ is bland, and put $E=D_G$. Consider a witness for $E$ in $G$. If it comes from just one solution, its length set is a sum of two nonempty sets. At least one summand has two lengths. Fixing a length in the other summand embeds the first by translation, so it is separated by at least $E$. If there is more than one solution, the witness contains a translate of $F$, hence a translate of the fixed nontrivial factor length set chosen above. In either case a factor has a nontrivial length set separated by at least $E$. Therefore $E\le D$. As $E\ge D$, equality holds, that factor is bland with maximum gap $D$, and the gaps of $F=L_G(xy)$ are at most $D$. This proves the claim.

If $D=0$, both cofinite factors are $\mathbb N_0$. The parameters are coprime integers greater than one, so they are distinct. Now $F=\{x,y\}$, while all individual sumsets in Section 3 are singletons. The same connectivity argument bounds all gaps by $|x-y|$. The set $F$ attains that gap and is a witness. Every such gluing is bland.

[Witness argument](../../lean/GlueStability.lean) · [Classification](../../lean/GlueCriterion.lean)

## 5. Reduction to a region in the square

In the cofinite case the interval spanned by $L_A(x)$ has endpoints

$$x/b+O(1),\qquad x/a+O(1).$$

Indeed, every length lies between $x/b$ and $x/a$. For an atom $r$ equal to $a$ or $b$, write $x=kr+t$ with $H_A\le t<H_A+r$. Appending $k$ copies of $r$ to a factorization of $t$ gives a length within a constant of $x/r$. The analogous endpoints for $B$ are $y/d+O(1)$ and $y/c+O(1)$.

If the two intervals overlap, the union $F$ has all gaps at most $D$, since each set separately has that property. Indeed a gap larger than $D$ would split the union into two sides with neither set meeting both, forcing disjoint intervals. If the intervals are separated by more than $D$, the union has a gap larger than $D$. Outside fixed-width strips around $cx=by$ and $ay=dx$, the gap condition is therefore exactly

$$cx\le by,\qquad ay\le dx.$$

Return to $A=gA_0,B=hB_0$. Dividing the four extreme atoms by the respective contents and substituting $X=x/g$, $Y=y/h$ divides both sides of each inequality by $gh$. Thus the displayed test uses the **original** extremes and parameters. The exceptional strips still have bounded width. Among positive coprime points satisfying $g\mid x$ and $h\mid y$, admissibility is automatic once both coordinates are sufficiently large, by cofiniteness of the divided monoids and finiteness of their atom sets.

Fixed initial rows, columns and the two strips contain only $O(N)$ points of the square. The test describes proportions, and need not decide every individual pair near a line. For example, take $A=B=\langle 2,3\rangle$, $x=6k+1$, $y=4k$, $k\ge1$. These are coprime. Here $2x=3y+2$ falls outside the region, but $\min L_A(x)=2k+1$ and $\max L_B(y)=2k$. Each length set is an interval of integers, so their union has gaps one. The glued monoid is bland.

[Length endpoints](../../lean/GlueExtremes.lean) · [Strip estimates](../../lean/GlueStrip.lean) · [Exceptional count](../../lean/GluePerturb.lean)

## 6. Counting coprime points with prescribed divisors

Write $n=N-1$, and consider $1\le x,y\le n$ with $g\mid x,h\mid y$. The portion of the unit square below $y=tx$ has area $H(t)$ by integration of $\min(tx,1)$. Hence the region in Section 5, given by $(c/b)x\le y\le(d/a)x$, has area fraction $p_0=H(d/a)-H(c/b)$.

First count a rectangular grid of spacings $G,J\ge q>0$ without requiring coprimality. Set $r=\lfloor n/G\rfloor$, $s=\lfloor n/J\rfloor$ and $\alpha=G/J$. For $0\le t\le 1$, the number of points in column $i$ below $y=tx$ differs from $t\alpha i$ by at most two with either endpoint convention, since $t\alpha i\le n/J<s+1$. The sum of these targets differs from $t rs/2$ by

$$\frac{tr}{2}\big(\alpha(r+1)-s\big),$$

which lies between zero and $n/q$ since $\alpha(r+1)>n/J$ and $\alpha r\le n/J$. Thus the error relative to $H(t)rs$ is at most $3n/q$. Transposing and taking the complement proves the same estimate for $t>1$. Subtract the strict lower half-plane from the weak upper one. The resulting region count differs from $p_0rs$ by at most $6n/q$.

Now enforce coprimality using $\mathbf 1_{\gcd(x,y)=1}=\sum_{q\mid x,\,q\mid y}\mu(q)$, where $\mu$ is the Möbius function. In the term indexed by $q$, the spacings are $\operatorname{lcm}(g,q)$ and $\operatorname{lcm}(h,q)$. Each is at least $q$. If $P_n$ counts all coprime points on the original grid and $W_n$ those in the region, summing the errors gives

$$|W_n-p_0P_n|\le 6n\sum_{q=1}^{n}1/q\le 6n(1+\log n).$$

It remains to bound the denominator below. For $g=h=1$, discarding all pairs divisible by a common integer $q\ge2$ removes at most $n^2\sum_{q\ge2}q^{-2}\le 3n^2/4$ points. For the last inequality separate $q=2$ and compare the tail with the integral from 2 to infinity.

Adjoin the prime factors of $g,h$ one at a time. To replace a first spacing $g_0$ by $pg_0$ with $p$ prime and $p\nmid h_0$, send each existing coprime point to

$$\begin{cases}
(px,y)&p\nmid y,\\
(px,y+h_0x)&p\mid y.
\end{cases}$$

The second coordinate is still a multiple of $h_0$ and coprime to $x$. In the second case $p$ divides neither $h_0$ nor $x$, so that coordinate is coprime to $p$ as well. Both branches are injective and enlarge the square by at most a fixed factor. The second spacing is handled by transposition. Because $\gcd(g,h)=1$, these steps give $P_n\ge c_0 n^2$ for some $c_0>0$ and all sufficiently large $n$. The same argument permits repeated prime factors.

Therefore $W_n/P_n\to p_0$. The $O(N)$ exceptions from Section 5 have zero limiting weight. For $D>0$ and $C$ true the bland fraction tends to $p_0$. For $D>0$ and $C$ false only the exceptions can be bland. The case $D=0$ was settled in Section 4. Every admissible gluing is either bland or tasty, proving the complementary formula.

[Primitive points](../../lean/Wedge.lean) · [Divisibility conditions](../../lean/ScaledWedge.lean) · [Limits for cofinite factors](../../lean/GlueFrequency.lean) · [General theorem](../../lean/GlueGeneral.lean)
