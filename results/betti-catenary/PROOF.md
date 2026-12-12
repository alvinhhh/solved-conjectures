# A Betti element with unequal catenary degrees

[Question and verification](README.md) · [Formal statement](../../lean/BettiAnswer.lean)

The example is $S=\langle 4,6,7,9\rangle$ and $x=18$. It disproves [Conjecture 2 of Cyrusian, Domat, Ren and Ward](https://vadim.sdsu.edu/reu/2023-3.pdf#page=30) even for the support size alone.

## Which two degrees?

Write $Z(x)$ for the nonnegative integer factorizations of $x$ in the minimal generators. Let $L$ denote the length at parameter $p$, as on [page 5](https://vadim.sdsu.edu/reu/2023-3.pdf#page=5). At zero it counts nonzero coordinates. For $0<p\le 1$ it sums their $p$th powers. For $1<p<\infty$ it takes the $p$th root of that sum. At infinity it takes the largest coordinate.

For $u,v\in Z(x)$ let $g$ be their coordinatewise minimum. Give the edge $uv$ in the complete graph on $Z(x)$ the two weights from [pages 15–16](https://vadim.sdsu.edu/reu/2023-3.pdf#page=15),

$$
w(u,v)=\max\{L(u),L(v)\}-L(g),\qquad
s(u,v)=\max\{L(u-g),L(v-g)\}.
$$

For either weight delete edges in descending order until the graph first disconnects. The weight $d$ of that deletion equals the least threshold for which the edges of weight at most the threshold connect all vertices. Indeed the graph just before the deletion is contained in the graph of weights $\le d$, and the graph just after it contains every edge of weight $<d$. This also proves independence of the tie order. The thresholds for $w$ and $s$ are $c_p(x)$ and $c'_p(x)$, respectively.

## The four vertices

The integers $6,7,8,9$ lie in $S$, so addition of $4$ gives all integers from $6$ onward. A sum of two or more generators up to $9$ can only be $8$, so the four generators are minimal.

In the equation $4u+6v+7y+9z=18$, the case $z=2$ gives just the pure factorization and $z=1$ would require making $9$ from $4,6,7$. For $z=0$ the coordinate $y$ is even. The case $y=2$ leaves $4$ and $y=0$ gives $2u+3v=9$. Thus the entire fiber consists of

$$
A=(0,3,0,0),\quad B=(3,1,0,0),\quad
C=(1,0,2,0),\quad D=(0,0,0,2).
$$

In the [graph of shared supports](https://vadim.sdsu.edu/reu/2023-3.pdf#page=7) the only edges are $AB$ and $BC$. The isolated vertex $D$ makes $18$ a Betti element. The degree calculation still uses the complete graph.

## Exact weights and cuts

Put $a=L(A)$, $b=L(C)$ and $t=L(B)$. We always have $L(D)\le\min(a,b)$ and $t\ge\max(a,b)$. On $AB$ the common part is one copy of $6$, and on $BC$ it is one copy of $4$. On the other edges it vanishes. This gives the table

| Edge | $w$ | $s$ |
|---|---|---|
| $AB$ | $t-1$ | $a$ |
| $BC$ | $t-1$ | $b$ |
| $AC$ | $\max(a,b)$ | $\max(a,b)$ |
| $AD$ | $a$ | $a$ |
| $BD$ | $t$ | $t$ |
| $CD$ | $b$ | $b$ |

In particular, on $BC$ the first residual vector is $(2,1,0,0)$. It still has two nonzero coordinates although subtracting the two support sizes gives only one.

We claim $t-1\le\min(a,b)$.

* For $0\le p\le1$ we have $t-1=a=3^p$ and $b=2^p+1$. The inequality follows from $3^p\le 2^p+1$, strict below $1$.
* For $1<p<\infty$ the triangle inequality applied to $(3,1)=(2,1)+(1,0)$ and $(3,1)=(3,0)+(0,1)$ gives both bounds. Here $a=3$ and $b=(2^p+1)^{1/p}<3$.
* For $p=\infty$ the values are $t=a=3$ and $b=2$.

The two strict power comparisons also follow by writing $3^p=2\cdot 3^{p-1}+3^{p-1}$ and comparing each copy of $3^{p-1}$ with $2^{p-1}$ or $1$.

The edges $AB,BC$ and the cheaper of $AD,CD$ connect all four vertices. For $w$ their largest weight is $\min(a,b)$, and the cut isolating $D$ requires at least this much. For $s$ their largest weight is $\max(a,b)$. The cuts isolating $A$ and $C$ require at least $a$ and $b$, respectively. Hence

$$
\boxed{c_p(18)=\min(a,b),\qquad c'_p(18)=\max(a,b).}
$$

They coincide exactly at $p=1$. In particular the support degrees are $1$ and $2$. At $p=1$ the two weights agree for any semigroup because removing a common vector subtracts its ordinary length.

## Scope

The statement is about a single Betti element. [Theorem 2.3.17](https://vadim.sdsu.edu/reu/2023-3.pdf#page=16) compares the suprema over the whole semigroup. Equality of those suprema permits different values here.

The formula on [page 56](https://vadim.sdsu.edu/reu/2023-3.pdf#page=56) for the unprimed infinity distance instead takes the absolute difference of the two maxima. Under that convention the four maxima are $3,3,2,2$, so the two level sets are joined at threshold $1$ and disconnected below it. The primed infinity distance is unchanged, as the maximum absolute coordinate difference equals the larger residual maximum. The pair would then be $(1,3)$. All preceding formulas and the Lean theorem use the definitions on pages 15–16.
