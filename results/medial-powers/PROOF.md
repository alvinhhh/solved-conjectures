# Powers of the distances from a point in the medial triangle

Take $a=BC\ge b=CA\ge c=AB$ in a nondegenerate triangle and put
$d=(b+c)/2$. For a point $P$ in the **closed** triangle spanned by the
three side midpoints, all $x,y,z>0$ and all real $p\ge1$, we prove

$$
x\,PA^p+y\,PB^p+z\,PC^p
<\max(x,y)d^p+\max(y,z)a^p.
$$

This includes [Zeng, Fei and Yang, Conjecture 5, printed p. 51](https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/download/56/43/212#page=10),
which asks for interior points and positive integer powers.

## The geometry

Write $u=PA$, $v=PB$, $w=PC$. The key estimates are

$$
u\le d,\qquad v,w\le a,\qquad u+v+w<d+a.
$$

Distances to fixed points are convex, so it suffices to check each
estimate at the three midpoints. Write $m_a,m_b,m_c$ for the median
lengths. The triangle inequality applied to the half-sum of two
nonparallel side vectors gives $m_a<(b+c)/2$, and cyclically.

| Position of $P$ | $u$ | $v$ | $w$ | Strict upper bound on the sum |
|---|---|---|---|---|
| Midpoint of $BC$ | $m_a$ | $a/2$ | $a/2$ | $d+a$ |
| Midpoint of $CA$ | $b/2$ | $m_b$ | $b/2$ | $b+(a+c)/2$ |
| Midpoint of $AB$ | $c/2$ | $c/2$ | $m_c$ | $c+(a+b)/2$ |

The last column is at most $d+a$ because $a\ge b,c$. Each strict bound
remains strict under the convex combination giving $P$.

## Passing to powers

More generally let $u,v,w\in[0,a]$ have sum strictly below $d+a$, with
$0<d\le a$. Then for $p\ge1$,

$$
u^p+v^p+w^p<d^p+a^p.
$$

To see this, the sum of the excesses $(t-d)_+=\max(t-d,0)$ for
$t=u,v,w$ is at most $a-d$. With at most one positive excess this
follows from the individual cap. With at least two, subtract at least
$2d$ from a sum of at most $d+a$.

If $a=d$, use $t^p\le d^{p-1}t$ directly. Otherwise the two chords of
$t^p$ on $[0,d]$ and $[d,a]$ give

$$
t^p\le d^{p-1}t+
\frac{a^p-a d^{p-1}}{a-d}(t-d)_+.
$$

The second coefficient is nonnegative, and the first is positive.
Summing and using the strict sum bound gives the claim, since the
right side at the two bounds totals
$d^{p-1}(d+a)+(a^p-a d^{p-1})=d^p+a^p$.

## Inserting the weights

Let $M=\max(x,y)$, $N=\max(y,z)$ and $S=u^p+v^p+w^p$.

If $M\ge N$, use $u\le d$ to get

$$
xu^p+yv^p+zw^p\le NS+(M-N)u^p < Md^p+Na^p.
$$

If $N\ge M$, use $w\le a$ to get

$$
xu^p+yv^p+zw^p\le MS+(N-M)w^p < Md^p+Na^p.
$$

In both cases the smaller weight maximum is positive, so the strict
inequality for $S$ survives. This proves the conjecture.

[The exact region for simultaneous validity](REGION.md) describes how
far one can move beyond the medial triangle.
