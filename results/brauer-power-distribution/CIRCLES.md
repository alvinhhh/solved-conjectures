# Circle increments and a positive walk representation

Use the notation of [the profile count](PROOF.md) and
[the rank process](BRIDGE.md). In particular $b_j=(e_{j+1}-e_j)-(e_j-e_{j-1})$ measures the increase
in newly formed circles per layer, starting from the identity $D^0$. The total $d=\sum_{j\ge1} b_j$
is the eventual number of circles formed per additional copy.

**Theorem.** Jointly with the convergence in (8), the entire
sequence $(b_1,b_2,\ldots)$ converges to a sequence of independent
Poisson variables of respective means
$$
                  \mu_j=\tfrac12\log\frac{(j+1)^2}{j(j+2)}
                  \qquad(j\ge1).                                \tag{11}
$$
The limiting sequence is independent of the three bridge statistics.
The sequence space here is the countable discrete space of finitely
supported sequences of nonnegative integers. In particular the law
of the sequence alone converges in total variation and
$d\Rightarrow\operatorname{Poisson}(\tfrac12\log 2)$.

Moreover, for any fixed $m$, we may include in this joint limit the
numbers of stable permutation cycles of lengths $1,\ldots,m$.
Their limits are independent Poisson variables with means $1/\ell$
for lengths $\ell$, independent also of the bridge statistics and
the circle sequence.

## Components

Close corresponding points in the two rows of a diagram by joining
each top point to the bottom point of the same label. The diagram
is a set of connected components on disjoint sets of labels.
This is the closure used for classical Brauer cycle types, as in
[Shalile, Definitions 2.1 and 3.1](https://arxiv.org/pdf/0911.5271).
Here we use only its connected components. In every stack all
connections stay within their own sets of labels. Thus rank drops
and circle counts are additive, and stable permutation types
combine by multiset union.

Write $Q=Q(z;t_0,t_1,\ldots)$ for the peak-marked Dyck series in
(9), $Q_j$ for its restriction to height at most $j$, and $Q_0=1$.
We retain a marker $v$ for $d$ and arbitrary cycle weights $y_\ell$.
The same proof as (9), with initial permutation series as in (2)
and prefactor $(1-T)^{-v/2}$, gives
$$
 F=Q^{v/2}\exp\left(\sum_{\ell\ge1} y_\ell (zQ)^\ell/\ell\right).
$$
The logarithm is the exponential series for a single connected
component, by unique labelled decomposition. The two summands in
the logarithm show that a component has either stable rank zero
and $d=1$, or one stable cycle of positive length and $d=0$.
This interpretation also follows by reading the coefficients of
the independent markers, which count actual components and
involve no cancellation between different types.

For a component of stable rank zero, the last-term condition of
(1) now forces $b_J=1$ with all other entries zero. Restricting to
$J\le j$ amounts to using $Q_j$ throughout. Thus the contribution
of one such component with $J=j$ is
$$
                  A_j=\tfrac12\log(Q_j/Q_{j-1}).
$$
With variables $v_j$ for the separate $b_j$ and $y_\ell=y^\ell$
we obtain the exact factorization
$$
 F=G\,H,\qquad
 G=\exp\left(\sum_{j\ge1}v_j A_j\right),\qquad
 H=\frac{1}{1-yzQ}=1+yzW.                                      \tag{12}
$$
All coefficients are nonnegative. The factor $G$ counts precisely
the subdiagram consisting of the components of stable rank zero.
The remaining components have the power statistics of an empty
walk, or one extra horizontal step followed by the folded return
walk of (10). This asserts equality of weighted counts by statistics.
No choice of a bijection between individual diagrams and walks
is necessary.

## The small subdiagram

Set the markers to one and put $C_n=(2n-1)!!/n!$. At $z=1/2$ one
has $Q_j=2(j+1)/(j+2)$ by the recurrence $Q_j=1/(1-z^2Q_{j-1})$.
Consequently $A_j(1/2)=\mu_j$, $\sum_j\mu_j=\tfrac12\log 2$,
and $G(1/2)=\sqrt2$. The coefficients $H_a=[z^a]H$ are $H_0=1$
and $H_a=\binom{a-1}{\lfloor(a-1)/2\rfloor}$ for $a\ge1$.

Let $E_n$ be the subdiagram counted by $G$, relabelled in the
increasing order of its labels. For every fixed such labelled
diagram $E$ of size $k$ including the empty one, (12) gives
$$
 \Pr(E_n=E)=\frac{H_{n-k}}{k!\, C_n}
    \ \longrightarrow\ \frac{2^{-k}}{\sqrt2\,k!}.               \tag{13}
$$
Indeed the label set can be chosen in $\binom nk$ ways and the
remaining part in $(n-k)!\,H_{n-k}$ ways. The limit follows from
Stirling's formula. The limiting masses sum to $G(1/2)/\sqrt2=1$.
Pointwise convergence on this countable space therefore gives
total variation convergence, by first restricting to a finite set
of arbitrarily large limiting probability.

The probability generating function of the limiting $b_j$'s is
$G(1/2;v_1,v_2,\ldots)/\sqrt2=\exp(\sum_j\mu_j(v_j-1))$.
This proves the assertion about their distribution, including
finite support almost surely.

## Independence

Condition on any fixed $E_n=E$. For $n>k$ the remaining rank and
circle statistics
have exactly the law of a uniform length-$(n-k-1)$ folded return
with one additional horizontal step. That step adds one to the
stable rank and to every residual length. Taking the union with
$E$ adds at most $k$ to any power rank and changes the maximum
pruning depth by at most $k$. The positive index differs from the
depth by at most one. After scaling all these changes vanish.
The time and height scale factors $\sqrt{(n-k-1)/n}$ tend to one,
which preserves local uniform convergence on positive times.
The walk limit proved before the final section of [the bridge
argument](BRIDGE.md) thus holds conditionally for every fixed
$E$, with the same law. Truncation to a finite set in (13) proves
joint convergence and independence. This also gives a proof of
the transfer from walks to diagrams in (8) using positive weights.

Finally, by (1), conditional on the rank and circle profiles, the
stable type is that of a uniform permutation on $S_n$ letters.
For such a permutation on $s$ letters, the generating function of
the first $m$ cycle counts is
$$
 [u^s]\frac{1}{1-u}
          \exp\left(\sum_{\ell=1}^m (y_\ell-1)u^\ell/\ell\right).
$$
It tends to the exponential evaluated at $u=1$, by absolute
convergence. Since $S_n\to\infty$ in probability by (7), the
conditional generating functions at $0\le y_\ell\le1$ tend in
mean to this same constant. Testing also against any bounded
continuous function of the rank and circle profiles gives the
claimed final independence.
