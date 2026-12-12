# Which infinity gaps occur infinitely often?

[Question and sources](README.md) · [Lean statement](../../lean/NormAnswer.lean)

The argument uses two facts about a compound sequence. The first replacement factor divides every generator after the first, and a fixed trade replaces that many copies of the smallest generator. The first fact supplies recurring gaps. The second bounds all sufficiently late gaps, even for lists of generators outside this family.

## Notation and generators

For an increasing list of positive generators, a factorization of $x$ is a nonnegative integer vector whose weighted sum is $x$. Its length is its largest coordinate. Write $L(x)$ for the set of these lengths. Two distinct lengths $p<q$ are adjacent if none lies strictly between them. A gap $q-p$ recurs if it occurs for infinitely many different $x$.

Use the [definition on pages 57–58](https://vadim.sdsu.edu/reu/2023-3.pdf#page=57) with $m\ge1$ replacements. Thus $1<a_i<b_i$ and $\gcd(a_i,b_j)=1$ for $1\le j\le i\le m$. Write

$$
g_i=\left(\prod_{j=1}^i b_j\right)\left(\prod_{j=i+1}^m a_j\right)
\quad(0\le i\le m),\qquad h=b_1.
$$

The identities $b_i g_{i-1}=a_i g_i$ give strict increase. For $i>0$, divide $g_0,\dots,g_i$ by their common factor $\prod_{j>i}a_j$. The first $i$ quotients are divisible by $a_i$, whereas the last one is coprime to it. Thus no generator is redundant. For any prime dividing $g_0$, let $j$ be the last index with that prime dividing $a_j$. Then it misses $g_j$. The collective gcd is therefore one. This gives a numerical semigroup since the residues generated modulo $g_0$ fill the finite cyclic group, and adding $g_0$ to one representative per residue covers every sufficiently large integer.

Put $a=g_0$, $b=g_1$ and write $w_i=g_i$ for $1\le i\le m$. Then

$$
h\mid w_i,\qquad \gcd(a,h)=1,\qquad ha=a_1 b.
$$

## Every gap from 1 through $h$ recurs

Fix $1\le d\le h$ and take arbitrarily large integers $t$ with $t(b-a)\ge d$. Put $n=tb-d$ and $x=nb$. Two factorizations of $x$ are

$$
(0,n,0,\ldots,0),\qquad (tb,n-ta,0,\ldots,0).
$$

They have lengths $n$ and $n+d$. A larger length than $n$ can only come from the first coordinate, since every other generator is at least $b$. That coordinate must be divisible by $h$ because $h\mid x$ and $a$ is coprime to $h$. As $n+d=tb$ is a multiple of $h$ and $d\le h$, no intermediate length is possible. These witnesses have unbounded $x$.

## A general upper bound

Now assume only that $a>0$, all $w_i>a$, and some fixed nonnegative integer vector $v$ satisfies

$$
\sum_i w_i v_i=ac,\qquad c\ge1.
$$

Each $v_i\le c$. Set

$$
W=\sum_i w_i,\quad B=W^2,\quad P=a^2+W+B+(B+1)c.
$$

We show that any adjacent lengths $p<q$ with $p\ge P$ have $q-p\le c$. It suffices to find some length in $(p,p+c]$.

### When the weight is close to the maximum at length $p$

Suppose $(a+W)p\le x+B$. Take a factorization $(u,z)$ of length $p$, displaying the first coordinate separately. Then

$$
a(p-u)+\sum_i w_i(p-z_i)=(a+W)p-x\le B.
$$

Each individual shortage is at most $B$. Set $s=\lfloor(p-u)/c\rfloor+1$. We have $s\le B+1$ and $p<u+sc\le p+c$. Moreover

$$
s v_i\le (B+1)c\le p-B\le z_i.
$$

Thus $(u+sc,z-sv)$ is a factorization of length $u+sc$.

### When there is more room

Suppose $(a+W)p>x+B$. Start with a factorization of length $q$. We first arrange for the first coordinate to exceed $p$. If a later coordinate $i$ equals $q$, trade $ak$ copies there for $w_i k$ copies of $a$, where $k=\lfloor p/a\rfloor$. This is affordable since $ak\le p<q$. It adds at least $(a+1)k>p$ to the first coordinate because $k\ge a$ exceeds the remainder on division of $p$ by $a$.

While the first coordinate exceeds $p+c$, replace $c$ copies of $a$ by $v$. This leaves a first coordinate $r$ in $(p,p+c]$. The remaining coordinates $z$ have total weight

$$
\sum_i w_i z_i=x-ar<Wp-B=W(p-W).
$$

If $z_i>p$, some $z_j<p-W$ by this weight bound. Exchange $w_j$ copies of generator $w_i$ for $w_i$ copies of generator $w_j$. Both weights are at most $W$, so the donor can pay and the recipient stays below $p$. Each exchange strictly decreases $\sum_i\max(0,z_i-p)$. When it reaches zero, the factorization has length $r$.

In both cases adjacency forces $q\le p+c$. Finally $x\le(a+W)p$ for every factorization of length $p$, so the bound applies to all gaps whenever $x\ge(a+W)P$.

## Applying the bound

Choose $c=h$ and $v=(a_1,0,\ldots,0)$ using $ha=a_1b$. Only finitely many $x$ can have any gap larger than $h$. Combined with the witnesses above, the exact set of recurring gaps is

$$
\boxed{\{1,2,\ldots,b_1\}}.
$$

The cutoff is sufficient and can be far from optimal. For example, $a_1=a_2=2$, $b_1=3$, $b_2=7$ give the generators $4,6,21$. At $56$ the length set is $\{2,6,8,11,14\}$. The gap $4$ occurs, even though the only recurring gaps are $1,2,3$.
