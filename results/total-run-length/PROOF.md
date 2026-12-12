# Why two equal letters maximize normalized total run length

[Question, references and verification](README.md) · [Lean theorem](../../lean/RunAnswer.lean)

Let $w$ have length $n>0$. Number the letters from $0$ to $n-1$ and write $w[a:b]$ for the factor in the half-open interval $[a,b)$. A period $p>0$ means equal letters at every pair of positions distance $p$ apart in the interval. A **run** is an interval of least period $p$, length $L\ge 2p$, admitting no one-letter extension to either side with period $p$ inside the word. Write $r_p$ for the number of such occurrences of period $p$. Total run length is the sum of $L$ over all runs.

**Theorem.** We have $2\operatorname{TRL}(w)\le n^2$, with equality if and only if $n=2$ and $w[0]=w[1]$.

We split a run of period $p\ge2$ into a charge of $2p-1$ and one unit per occurrence of a square of length $2p$ within it. We bound the charges using distinct boundaries of the word and the square counts using distinct starting positions at each rank of root length.

## Periodicity and packing

Inside a $p$-periodic interval, a letter depends only on its position modulo $p$. A block of $p$ consecutive letters of a run of least period $p$ thus has no cyclic symmetry by a shift $0<j<p$. Such a symmetry would make $j$ a period of the run. Call a block with no such symmetry *primitive*. In particular it cannot have both periods $j$ and $p-j$, since those give the two pieces of the cyclic equality.

Two different period-$p$ runs cannot share $p$ consecutive positions. Their common block would determine all the same residue values, making the union $p$-periodic against maximality. Hence their starts are at least $p+1$ apart. Since the final run uses at least $2p$ letters, for $1\le p\le\lfloor n/2\rfloor$ we get

$$
r_p\le c_p=\left\lfloor\frac{n+2}{p+1}\right\rfloor-1.
$$

Indeed, $2p+(r_p-1)(p+1)\le n$ when $r_p>0$, and $c_p\ge0$ throughout this range.

## A separate boundary for each long-period run

Order the finitely many letters occurring in the word. Let $S_i=w[i:n]$ be the suffix beginning at $i$, including the empty suffix $S_n$. Use either lexicographic order on these suffixes or the reverse of that entire order. In both orders a common prefix cancels from a comparison, and all suffixes with a given prefix form an interval. Suffixes at different positions are distinct by length.

For a run $[a,b)$ of period $p\ge2$, choose the order for which $S_{a+p}<S_a$. By periodicity and cancellation we have $S_{i+p}<S_i$ for $a\le i\le b-p$. Mark the position $i$ where $S_i$ is least on the **inclusive** range $a,\ldots,a+p$. Thus

$$
a<i\le a+p\le b-p\le n-p .
$$

We claim $S_i<S_{i+j}$ for every $0<j<p$. Suppose $S_{i+j}<S_i$ and put $k=p-j$. Minimality gives $i+j>a+p$, so $a<i-k<i$. Then

$$
S_{i-k}> S_i > S_{i+j}.
$$

The outer suffixes agree for $k$ letters since they begin $p$ apart and $i+j+k=i+p\le b$. Thus $S_i$ has this same prefix. Cancelling it from the first comparison gives $S_i>S_{i+k}$. Applying the same reasoning to $k$ in place of $j$ shows that $S_i$ and $S_{i+k}$ agree for $j$ letters. The agreements of lengths $k$ and $j$ give both periods $j$ and $k$ of $w[i:i+p]$, contradicting primitivity.

The comparison $S_i<S_{i+1}$ now determines the chosen order from $i$ alone. The first positive distance from $i$ to a smaller suffix in this order is $p$. Two runs marking $i$ therefore have equal periods and share a full $p$-block, so coincide. Also $w[i-1]\ne w[i]$. Equality would let us cancel the first letter in $S_{i-1}>S_i$ and deduce $S_i>S_{i+1}$.

Let $E$ count the boundaries $i$ with $w[i-1]=w[i]$. These are disjoint from all the run marks. A period-one run contributes $L-1$ such boundaries, distinct across these runs, and $L\le2(L-1)$. Thus the total length from period one is at most $2E$.

## Square windows at one start

Each run of period $p\ge2$ and length $L$ contributes $L-2p+1$ windows of the form $XX$ with $|X|=p$ and $X$ primitive. No pair (start, period) can be counted twice by the overlap argument. Let $S$ count all these windows. We have

$$
\operatorname{TRL}(w)\le S+2E+\sum_{p=2}^{\lfloor n/2\rfloor}(2p-1)r_p .
$$

Fix a start and renumber it as position zero. Suppose $a<b$ are two root lengths with roots $A,B$. Write $x=b-a$. Then $A$ has period $x$. Indeed, for $t+x<a$ the two squares give $w[t]=w[b+t]=w[x+t]$. If $x\ge a$ this assertion is vacuous. The case $b=a+1$ would make $A$ constant, impossible since $a\ge2$. Also $b=2a$ would give $B=AA$. Hence the second smallest root length, when present, is at least five.

For three root lengths $a<b<c$ we prove $a+b\le c$. Suppose otherwise. Write $y=c-b<a$ and $z=a-y>0$. The preceding comparison for $b,c$ shows $B$ has period $y$, so $A$ does too. For $0\le t<x$ with $t+z<a$, we have

$$
w[t]=w[a+t]=w[z+t].
$$

The first equality uses the square $AA$, and the second uses period $y$ in $B$, since $a+t<b$. For an arbitrary $t$ with $t+z<a$, subtract the same multiple of $x$ from $t$ and $t+z$ to bring the first index into $[0,x)$. The period $x$ of $A$ preserves both letters. This proves period $z$ throughout $A$, contradicting the complementary periods $y,z$. This is the needed case of the Three Squares Lemma.

At each start the increasing root lengths are consequently bounded below by $2,5,7,12,\ldots$, with the term of rank $3+i$ at least $7+5i$. Indeed each term from the third onward is at least the sum of its two predecessors, and the second is at least five. Put $[u]_+=\max(0,u)$. A rank with root length at least $f$ has at most $[n+1-2f]_+$ possible starts. Hence

$$
S\le [n-3]_++[n-9]_++\sum_{i\ge0}[n-13-10i]_+ .
$$

For $t\ge0$ we have $20[t-5]_++[t-10]_+^2\le t^2$. For $t\le5$ this is immediate, for $5\le t\le10$ the difference is $(10-t)^2$, and for $t\ge10$ equality holds. Apply this at $t=[n-8-10i]_+$ and telescope. Thus

$$
20S\le T=20([n-3]_++[n-9]_+)+[n-8]_+^2 .
$$

## Charging the marked boundaries

Set $N=n+2$, $h=\lfloor N/7\rfloor$ and $H=\max(2,2h-3)$. At each boundary $i=1,\ldots,n-1$ allow a charge of $\min(H,\max(2,2d-1))$, where $d=n-i$ is its distance from the end. This covers two units at each equal-letter boundary. At the mark of a period-$p$ run we have $d\ge p$, so this covers at least $\min(H,2p-1)$ units. The marks are all distinct. Pay any excess separately using the bound $r_p\le c_p$. With

$$
A=\sum_{d=1}^{n-1}\min(H,\max(2,2d-1)),\qquad
D=\sum_{p=2}^{\lfloor n/2\rfloor}c_p[2p-1-H]_+ ,
$$

we obtain $20\operatorname{TRL}(w)\le 20(A+D)+T$. It remains to compare this expression with $10n^2$.

## Small cases and equality

For $n=1,\ldots,32$ the integer differences $10n^2-20(A+D)-T$ from the displayed sums are, in order,

```text
 10    0   10    0   30   20   70   60
169   56  181  144  185   84  281   76
309  100  229  176  461   44  285  224
341  156  509   80  469  236  381  304
```

The [integer checker](verify.py) reproduces this list, and [Lean checks the finite inequalities](../../lean/RunSmall.lean) by kernel reduction. At length four a period-two run must occupy the entire word with two distinct letters alternating. It is the only run. Otherwise the only runs are disjoint constant intervals. In either case $\operatorname{TRL}\le4<8$. At length two the only possible run consists of two equal letters, exactly the claimed equality case.

## Strict inequality from length 33 onward

Now $h\ge5$. Put $h=5+x$ and $N=7h+r$, so $x\ge0$, $0\le r\le6$, $n=33+7x+r$ and $H=7+2x$. The $d=1$ term in $A$ is two. Starting at $d=2+i$, the shortfall from $H$ is $2[h-3-i]_+$. All the positive terms are present, giving

$$
A=2+(n-2)H-(h-3)(h-2)
=213+106x+7r+13x^2+2xr .
$$

In $D$ put $j=p+1$. Positive excess occurs precisely for $j>h$, when it is $2(j-h)$. For these $j$ we have $7j>N$. Thus $\lfloor N/j\rfloor-1$ counts the integers $k=2,\ldots,6$ with $kj\le N$. At fixed $k$, summing $2(j-h)$ from $j=h+1$ through $\lfloor N/k\rfloor$ gives $d_k(d_k+1)$ for $d_k=\lfloor N/k\rfloor-h$. These upper limits lie between $h$ and $\lfloor n/2\rfloor+1$. Consequently

$$
D=\sum_{k=2}^6 d_k(d_k+1),\qquad
3600D\le\sum_{k=2}^6 \frac{3600}{k^2}\,t_k(t_k+k),
\quad t_k=(7-k)h+r .
$$

Here $0\le kd_k\le t_k$, and each $k^2$ divides 3600. Substituting $T=20(54+14x+2r)+(25+7x+r)^2$, direct expansion gives

$$
\begin{aligned}
1800n^2-3600A-180T
-\sum_{k=2}^6\frac{3600}{k^2}t_k(t_k+k)
&=1711+2050x+979x^2\\
&\quad+1154xr+(149r+344)(6-r).
\end{aligned}
$$

Every term on the right is nonnegative and the constant is positive. The left is at most $180(10n^2-20(A+D)-T)$. This proves strict inequality for every $n\ge33$ and completes the theorem.

## The maximum over words

Only equality of letters matters. A length-$n$ word uses at most $n$ distinct letters, so it can be relabeled in a fixed alphabet of size $n$ without changing its runs. The unrestricted maximum at fixed $n$ therefore exists by finiteness. The word-level strict inequality gives $\tau(n)/n^2<1/2$ for every positive $n\ne2$. Two equal letters give $\tau(2)/4=1/2$.
