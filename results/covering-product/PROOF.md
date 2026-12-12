# A product inequality for the covering function

[Question and sources](README.md) · [Lean theorem](../../lean/CoverProduct.lean)

For a positive integer $k$, let $X_k=\mathbb Z/k\mathbb Z$ and $D_k=\{d:d\mid k,\ d>1\}$, with positive divisors throughout. From each of any number of **distinct** moduli in $D_k$, choose one congruence class. Let $r(k)$ be the maximum number of points of $X_k$ in their union. Write

$$
\rho(k)=\frac{r(k)}k,\qquad c(k)=1+\rho(k),\qquad S_k=\sum_{d\in D_k}\frac1d.
$$

One may choose a class for every modulus when taking the maximum, since adding unused moduli cannot shrink a union. Call such a choice a full system.

**Theorem.** For all coprime positive integers $m,n$,

$$
c(mn)\le c(m)c(n).
$$

Equality holds exactly when $m=1$ or $n=1$.

The difficulty is that a class modulo $de$ fixes two coordinates. Many choices of $d$ can give different classes modulo the same $e$ on a single row. We select one of them on each row, use one system per column to recover the pure classes, and bound the remaining cost by a count of repeated incidences.

## Two estimates for a single period

Fix $k$ and write $S=S_k$, $v=\rho(k)$. If $q$ is the fraction covered by **any** full system, then

$$
\frac{S}{1+S}\le q\le v. \tag{1}
$$

Indeed, translate all residues by a common shift that takes each chosen prime class to zero modulo its prime. Such a shift exists by the Chinese remainder theorem on the distinct prime divisors of $k$. Every missed residue after the shift is coprime to $k$, so there are at most $\varphi(k)$ misses. Also,

$$
(1+S)\varphi(k)
=\sum_{d\mid k}\frac{\varphi(k)}d
\le\sum_{d\mid k}\varphi(k/d)=k.
$$

For the inequality, a unit modulo $k$ reduces to a unit modulo $k/d$, with at most $d$ preimages per residue. The final identity counts residues modulo $k$ by their gcd with $k$. This proves the lower bound, and the upper bound follows from the definition of $v$.

A greedy choice gives the second estimate

$$
(1-v)S\le v-\frac{v^2}{2}. \tag{2}
$$

Process the moduli in any order. If a fraction $z$ is already covered, the $d$ classes of the next modulus partition the uncovered points among them. Choose one that increases the covered fraction by $\delta\ge(1-z)/d$. At every step $0\le z\le z+\delta\le v$. Put $F(z)=(1-v)z+z^2/2$. Then

$$
F(z+\delta)-F(z)
\ge(1-v+z)\delta
\ge\frac{1-v+z(v-z)}{d}
\ge\frac{1-v}{d}.
$$

Sum these inequalities, starting from zero. Since $F$ is increasing on $[0,v]$, the final potential is at most $F(v)=v-v^2/2$, as claimed.

## One system on each row and column

Set $a=\rho(m)$, $b=\rho(n)$, $S=S_m$, $T=S_n$. We prove that

$$
\rho(mn)\le a+b+\frac{S^2}{1+S}T. \tag{3}
$$

Fix any full system modulo $mn$. Coprimality identifies $X_{mn}$ with $X_m\times X_n$. Every divisor of $mn$ factors uniquely as $de$ with $d\mid m$, $e\mid n$. Denote the chosen residue for $de>1$ by $f(de)$. Its class consists of the pairs satisfying both

$$
x\equiv f(de)\pmod d,\qquad y\equiv f(de)\pmod e.
$$

Call a class pure if $d=1$ or $e=1$, and mixed otherwise.

**Rows.** Fix $x\in X_m$. For each $e\in D_n$, call $d\in D_m$ active when $x\equiv f(de)\pmod d$. If any $d$ is active, pick one of them. Otherwise use $d=1$. On this row take the single class $f(de)\pmod e$ for that choice of $d$. These classes cover at most $r(n)$ points on the row.

**Columns.** Fix $y\in X_n$. If some pure class $f(e)\pmod e$ with $e\in D_n$ covers $y$, choose one such $e$ for this column. Otherwise choose $e=1$. On the column use the classes $f(de)\pmod d$ for all $d\in D_m$, with this same $e$. These cover at most $r(m)$ points.

The rows and columns together cover every point in a pure class. Indeed, if $y$ is covered by a pure second-coordinate class, consider the $e$ chosen for its column. An active $d$ puts $(x,y)$ in that column's system. If there is none, the row uses the pure class $f(e)\pmod e$ and covers $(x,y)$. If $y$ is in no pure second-coordinate class, its column uses $e=1$ and thus contains all pure first-coordinate hits.

**Discarded classes.** For each fixed $e\in D_n$, let $q_e$ be the fraction of $x$ for which at least one $d$ is active. The first-coordinate classes $f(de)\pmod d$ form a full system on $X_m$, so $q_e\ge S/(1+S)$ by (1). The number of active pairs $(x,d)$ is exactly $\sum_{d\in D_m}m/d=mS$. We used one pair on each of the $mq_e$ active rows. Each of the remaining $m(S-q_e)$ pairs can account for at most $n/e$ points on its row. These pairs include every mixed hit missed by the selections.

The total number of covered points is therefore at most

$$
m r(n)+n r(m)+\sum_{e\in D_n}m(S-q_e)\frac{n}{e}
\le mn\left(b+a+\frac{S^2}{1+S}T\right).
$$

We have only used upper bounds on unions, so any overlaps in this count are harmless. Maximizing proves (3).

## Strictness and equality

We have $c(1)=1$. For $m,n>1$ each factor has a positive covered fraction, since a singleton is available. Relabel the factors so $0<a\le b$. If $(1+a)(1+b)>2$, then $c(mn)\le2$ gives strict inequality. Otherwise

$$
(1+a)^2\le2<(10/7)^2,\qquad
1-b\ge\frac{2a}{1+a}>0.
$$

In particular $7a<3$. By (1), $S/(1+S)\le a$ and hence $(1-a)S\le a$. By (2), $T\le b(2-b)/(2(1-b))$. Together these give

$$
(1-a)ST\le aT
\le\frac{ab}{2}\left(1+\frac1{1-b}\right)
\le b\frac{1+3a}{4}
<b(1-a).
$$

Thus $ST<b$ and $S^2T/(1+S)\le aST<ab$. Substitution in (3) gives $c(mn)<1+a+b+ab=c(m)c(n)$ for all nonunit factors. This also settles the boundary $(1+a)(1+b)=2$.
