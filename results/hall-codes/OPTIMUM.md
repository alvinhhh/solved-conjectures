# Which subgroup series gives the exact count?

[Counterexample](CHAINS.md) · [Digit count](COUNT.md) · [Codes by series](DISTRIBUTION.md)

[Wang, Serra, Xu and Zhou, Lemma 5.2](https://arxiv.org/pdf/2403.02205v1#page=22)
claims uniqueness of a longest admissible subgroup series. A replacement
is possible. **One series uniquely maximizes the exponent in Theorem 1.4,
and its bound is exact.** With full period groups this series is longest,
although other longest series can give strictly smaller bounds.

We give the full list of series, the attainable lengths and a test for
uniqueness at maximum length. The argument works for any finite abelian
factor of order prime to $p$. Only in the cyclic case do we identify
the exponent with the expression in [Theorem 1.4](https://arxiv.org/pdf/2403.02205v1#page=6).

## Setting and conventions

Let $G=P\times Q$, where $P=\mathbb Z/p^a$, $p$ is prime, $|Q|=n$
and $p\nmid n$. Let $0\in A\subseteq G$ generate $G$ and have size
$p^\ell$ with $1\le\ell\le a$. Write $m=p^{a-\ell}n>1$.
For a closed neighborhood take $A=S\cup\{0\}$. We do not require
symmetry for the subgroup assertions.

Write $A/H$ for the image in $G/H$ and $\operatorname{Per}(X)$ for
the group of translations preserving $X$. We use the full period groups
as in [Definition 1.1 and the preceding convention](https://arxiv.org/pdf/2403.02205v1#page=4).
Thus a series of length $2t$, $t\ge1$, has the form

$$
 H_0<H_1<\cdots<H_{2t-1}\le H_{2t}=G,
 \qquad H_0=\operatorname{Per}(A).
$$

For $j=1,\ldots,t$, projection from $H_{2j-2}$ to $H_{2j-1}$ is
injective on the respective images of $A$, and
$\operatorname{Per}(A/H_{2j-1})=H_{2j}/H_{2j-1}$. At the last odd
stage the image is the whole quotient. These are (T1)–(T3), since the
difference condition means injectivity and the image of a surjection
between finite sets has the same size as its domain exactly in the
injective case. The possible last equality is excluded here. It would
force the preceding injection to map a generating set containing zero
in a nontrivial quotient onto a singleton.

## Description by a sequence of subgroups

A series exists exactly under the [digit criterion](COUNT.md). Projection
of $A$ to $P$ must be injective and there must be exactly $\ell$ positions
at which two projected elements can first differ. Write these positions
as $0=\alpha_1<\cdots<\alpha_\ell$, starting with the lowest digit.
Generation and $0\in A$ force position zero to occur.

For $1\le r\le\ell$ define

$$
 L_r=\langle y-y':(x,y),(x',y')\in A,\ x\equiv x'\pmod{p^{\alpha_r}}\rangle,
 \quad g_r=\alpha_r-r+1,\quad q_r=[Q:L_r],\quad K_r=p^{g_r}q_r .
$$

Here subscripts on $L$ are ranks in the ordered list of active positions.
Adjoin $\alpha_{\ell+1}=a$, $L_{\ell+1}=0$, $g_{\ell+1}=a-\ell$,
$q_{\ell+1}=n$, $K_{\ell+1}=m$. The $g_r$ are nondecreasing and
$L_r\ge L_{r+1}$. Also $L_1=Q$ by generation, so $K_1=1$.

Choose subgroups

$$
 Q=D_1\ge D_2\ge\cdots\ge D_{\ell+1}=0,\quad
 L_r\le D_r,\qquad F_r=p^{g_r}[Q:D_r].                         \tag{1}
$$

Group consecutive equal values of $F$ into maximal blocks. In the
terminal block $F=m$. Let $s$ be the number of ranks before that block,
so $1\le s\le\ell$. Start at $H_0=p^{a-(\ell-s)}P\times 0$.
Read the other blocks in **decreasing** order of rank. For each block
$[u,v]$ append the following two subgroups:

$$
 H_{2j-1}=p^{\alpha_v+1}P\times D_u,\qquad
 H_{2j}=p^{\alpha_u}P\times D_u.                               \tag{2}
$$

At every strict increase $F_{r-1}<F_r$, including entry into the
terminal block, impose

$$
       g_{r-1}<g_r\quad\text{or}\quad L_{r-1}\not\le D_r.       \tag{3}
$$

This is a bijection between the choices (1), (3) and the admissible
series. In particular the choice $D_r=L_r$ gives the canonical series
$F=K$. When $Q$ is cyclic, write $d_r=[Q:D_r]$. The choices (1) reduce
to $d_r\mid q_r$, $d_r\mid d_{r+1}$, $d_{\ell+1}=n$, and (3) becomes
$F_r\nmid K_{r-1}$ at each strict increase.

### Proof

All subgroups split into their $P$ and $Q$ components by coprimality.
Every periodic projection divides the current image size by its kernel
order. These orders therefore are powers of $p$, and the periodic
projections can change only the $P$ component. This includes the
projection to $H_0$.

Read a series backwards, starting at the one point of $G/G$. Each
intermediate image is a graph over its occupied $P$ prefixes. Lifting
a periodic projection restores all choices of its discarded high
digits, keeping the label in the current quotient of $Q$. Lifting an
injection restores exactly one point above each point downstairs.
Because the shorter $P$ prefix already identifies the point downstairs,
only single choices are restored at those extra positions. This proves
the graph assertion by induction all the way back to $A$. There are
exactly $\ell$ positions of full branching, since the total number of
points is $p^\ell$. This proves necessity of the digit criterion.

Conversely the criterion forces every occupied prefix to have all $p$
continuations at an active digit and one at any other digit, by the
count in [COUNT.md](COUNT.md). Keeping a prefix of length $b$ and
taking labels modulo $D\le Q$ gives a graph precisely when differences
of labels at a common prefix of length $b$ all belong to $D$.
Consequently a periodic step can remove consecutive active positions
$\alpha_u,\ldots,\alpha_v$ at fixed $D$ exactly when $L_u\le D$.
A step between such blocks removes only intervening free digits and
can enlarge $D$. It is a strict injection exactly when there is a gap
in the active positions or $D$ enlarges. These are exactly the changes
of $F$. Before the first injection the subgroup of $Q$ is zero, which
accounts for the terminal block. The lowest block starts at position 0
with $D_1=Q$, so the last odd image is full.

The stabilizer of any such image is a $p$-group because its order
divides the image size. In the cyclic primary quotient the stabilizer
extends one digit farther precisely when the next lower position is
active and the labels there still agree modulo the current $D$.
At a block start $r>1$ these two conditions mean $g_r=g_{r-1}$ and
$L_{r-1}\le D_r$. Excluding their conjunction gives (3), including
the initial stabilizer when its block consists solely of the endpoint.
In particular the terminal block coincides with that of $K$.
Every removed digit and the accompanying subgroup of $Q$ can be
recovered from the series. This proves both directions and uniqueness
of the encoding.

## Lengths and uniqueness

Let $b=\min\{r:K_r=m\}$. For the ordinary blocks put

$$
 B=\{r:2\le r<b,\ K_{r-1}<K_r\},\qquad
 J=\{r:2\le r<b,\ g_{r-1}<g_r\}.
$$

The possible sets of cuts between ordinary blocks are exactly
$J\subseteq C\subseteq B$. Indeed a gap forces a cut and (3) excludes
a cut inside a constant block of $K$. Conversely assign to every chosen
ordinary block the subgroup $L_u$ of its first rank $u$, and to the
terminal block the zero subgroup. This realizes the cuts and gives
every integer $1+|J|\le t\le1+|B|$. The canonical series is longest.

For a longest series take all the cuts in $B$. Conditions (1), (3)
on the resulting blocks describe every choice. **Uniqueness** holds
exactly when, for every $r\in B$,

* $L_r=L_{r-1}$ across a gap, and
* $[L_{r-1}:L_r]$ is prime without a gap.

At the first departure from the canonical values, the preceding
subgroup is $L_{r-1}$. A gap permits keeping that subgroup if it is
larger than $L_r$. Otherwise a departure requires a strictly intermediate
subgroup. A finite nontrivial abelian quotient has a proper nontrivial
subgroup exactly when its order is composite. Any such departure can
be followed by canonical choices on all subsequent blocks. This proves
the test. For the [example of order 72](CHAINS.md), $K=(1,4,8)$,
the last entry being the endpoint. There is no gap and the first
quotient has order four.

## The exponent and a sharp choice

Set $h_{-1}=\ell$, $h_j=\log_p|A/H_{2j}|$ and
$\kappa_j=[G:H_{2j}]/p^{h_j}$ for $0\le j\le t$. Then $h_0=s$,
$\kappa_0=m$, $h_t=0$ and $\kappa_t=1$. For an ordinary block $[u,v]$,
$h_{j-1}=v$, $h_j=u-1$ and $\kappa_j=F_u$, by (2).
In the cyclic case the odd and even indices are
$p^{h_{j-1}}\kappa_j$ and $p^{h_j}\kappa_j$ respectively, in the
notation of [Construction 5.1](https://arxiv.org/pdf/2403.02205v1#page=22).

Use the decreasing $h$ convention of [Theorem 1.4](https://arxiv.org/pdf/2403.02205v1#page=6).
The order ratio at a periodic step is $p^{h_{j-1}-h_j}$, as follows
from the two indices, reversing the sign printed in Construction 5.1(v).
The exponent of the lower bound, evaluated on the chosen series, is

$$
 E_H=\sum_{j=0}^t(h_{j-1}-h_j)\kappa_j-\ell
     =\sum_{r=1}^{\ell}F_r-\ell
     \le \sum_{r=1}^{\ell}K_r-\ell.                           \tag{4}
$$

The first sum includes the initial contribution $(\ell-s)m$ for periodic
$A$ and the last contribution $h_{t-1}$. Equality forces $F_r=K_r$
at every rank, hence $D_r=L_r$ by containment and equality of orders.
By [the exact count](COUNT.md), the right side is $\log_p N_0$.
This proves the bound for every series, with equality for exactly one.
For cyclic $G$ the count agrees with [Hu et al., §5](https://arxiv.org/pdf/2611.22849v1).
The purpose here is to identify the maximizing series and handle the
other possible choices.

If a period subgroup is required only to preserve the set, (1) and
(2) still describe the series, dropping (3). A periodic $A$ must
still start at a nonzero $H_0$, so one keeps the condition
$K_\ell=m\Rightarrow F_\ell=m$. If only the initial period group must
be full, one instead keeps its whole terminal block. These variants
have the same unique optimizer in (4), which can now be shorter than a
longest series. The length and uniqueness test above uses full periods.

[Codes by series](DISTRIBUTION.md) counts the codes giving each series
when both full stabilizers are used in alternation. This is a separate
count from the lower bound associated to a fixed choice of subgroups.
