# Deciding committee stability at every fixed pair of rational quotas

[Question and verification](README.md) · [Lean statements](../../lean/StabilityComplexity.lean) · [Exact checks](verify.py)

## 1. Result and conventions

Scriven and Kohli ask about the complexity of committee stability in the [first research direction on page 25](https://arxiv.org/pdf/2611.02325v2#page=25), with particular interest in the vicinity of $(1/2,1/2)$. We use [Definition 10](https://arxiv.org/pdf/2611.02325v2#page=11). All $n\ge1$ voters submit strict linear orders over the same $m$ candidates. The orders are listed explicitly. The committee size $1\le k\le m$ is part of the input. Throughout the classification $p,r\in(0,1]$ are **fixed rational numbers**.

Write

$$
a=\lceil pn\rceil,\qquad b=\lceil rk\rceil,\qquad d=k-b+1.
$$

An outsider $c$ blocks a committee $W$ if some $a$ voters all rank $c$ above every member of the **same** $d$-subset of $W$. Indeed $d=\lfloor k(1-r)\rfloor+1$, and one may shrink the two witnessing sets independently. For a fixed voter group, a defender is a winner whom at least one voter in that group ranks above $c$. The group blocks precisely when there are fewer than $b$ distinct defenders. A committee is stable if no outsider blocks.

**Theorem.** Under polynomial-time many-one reductions, existence of a stable size-$k$ committee has the following classification.

| Fixed parameters | Decision complexity |
|---|---|
| $0<p\le r<1$ | $\Sigma_2^{\mathrm P}$-complete |
| $0<r<p\le1$ | In $\mathrm P$ |
| $r=1$ and $1/2<p<1$ | $\mathrm{NP}$-complete |
| $r=1$ and either $p\le1/2$ or $p=1$ | In $\mathrm P$ |

In particular the **unrestricted** problem at $p=r=1/2$ is $\Sigma_2^{\mathrm P}$-complete. At that same point, if $m=k+1$, existence is polynomial-time decidable even though *checking a specified committee* is $\mathrm{coNP}$-complete.

Membership in $\Sigma_2^{\mathrm P}$ follows by guessing the committee and universally ruling out polynomial-size blocking witnesses. Checking a given committee is in $\mathrm{coNP}$. When $r=1$ one can check each winner against each outsider by direct comparison counts.

The proof for $p>r$ gives a constant cutoff beyond which the answer is always yes. The complexity claim there is about decision. The proof uses a fixed point, and we do not require an efficient procedure to compute it.

## 2. The universal region for large committees

The large-committee conclusion already follows from [Song, Nguyen and Lin, Theorem 2](https://arxiv.org/pdf/2506.22133#page=3). Fix $r<\alpha<p$ and set $t=\lceil rk\rceil$. They give a $(t,\alpha)$-undominated set of size at most $\delta(t)t/\alpha$, where $\delta(t)\to1$. If needed, repeat each ballot equally often to have at least $t$ voters. The size bound is below $k$ for large $k$, so extend the set arbitrarily to size $k$. For each outsider, at most an $\alpha$ fraction of voters have fewer than $t$ winners above it. Each member of a blocking group would have to be such a voter, which rules out a block. The fraction is unchanged on removing the repetitions. Enumeration for the remaining bounded sizes then gives polynomial decision.

For an explicit cutoff we give a direct proof, using a fixed point and dependent rounding as in that earlier work. Scriven and Kohli already handle $p=1$ for all $r$ in their Theorem 4.

Let $g=p-r>0$. We prove that every profile admits a stable committee if

$$
k>\frac{27}{g^3}.
$$

Set $\tau=r+g/3$ and $s=r+2g/3$. In the compact convex set

$$
B=\{x\in[0,1]^m:\ \sum_c x_c=k\}
$$

let $M_i(c)$ denote the $x$-mass of voter $i$'s prefix through and including $c$, divided by $k$. Let $h$ equal one up to $\tau$, decrease linearly to zero on $[\tau,s]$, and be zero thereafter. Define

$$
f_c(x)=\frac1n\sum_i h(M_i(c)).
$$

For a fixed voter the terms with positive weight lie in a prefix of mass at most $sk$. Thus $x\cdot f(x)\le sk$.

Apply Brouwer's fixed-point theorem to the continuous map $x\mapsto\operatorname{proj}_B(x+f(x))$, using Euclidean projection. At a fixed point, $f(x)\cdot(y-x)\le0$ for all $y\in B$, by taking the one-sided derivative of the squared distance along the segment from $x$ to $y$. If $x_c<1$ and $x_j>0$ for a distinct $j$, a small transfer from $j$ to $c$ gives $f_j(x)\ge f_c(x)$. Averaging over $j$ with weights $x_j/k$ shows $f_c(x)\le s$. Consequently

$$
x_c<1 \quad\Longrightarrow\quad
|\{i:M_i(c)\le\tau\}|\le sn. \tag{1}
$$

Round $x$ to an integral vector $Y$ by the standard pairwise dependent-rounding step, as in [Gandhi, Khuller, Parthasarathy and Srinivasan](https://doi.org/10.1145/1147954.1147956). Here is the full property needed. Choose two fractional coordinates and vary them by $+z,-z$ over their maximal feasible interval. Choose one endpoint randomly so the conditional mean of $z$ is zero. Some additional coordinate becomes integral. The sum stays equal to $k$, so a lone fractional coordinate cannot remain. Initially integral coordinates never move.

Each coordinate preserves its expectation. The expected product of any two distinct coordinates cannot increase. This is clear by linearity if at most one moves, and if both move the conditional change in the product is $-\mathbb E[z^2]$. Thus the count $Y(P)$ in any fixed prefix $P$ has mean $x(P)$ and variance at most $\sum_{j\in P}x_j(1-x_j)\le k$.

For each voter consider just **one** prefix, the shortest with mass at least $\tau k$. Call the voter bad if the rounded count there is less than $rk$. Chebyshev's inequality gives

$$
\Pr(i\text{ is bad})\le\frac{1}{(\tau-r)^2k}
=\frac{9}{g^2 k}<\frac g3=p-s.
$$

Some outcome has fewer than $(p-s)n$ bad voters. In this one outcome consider any unelected $c$. Its fractional coordinate was less than one. By (1), apart from at most $sn$ voters, the chosen prefix ends at or before $c$. Each of these voters who is good has at least $b$ winners **strictly** above $c$, since $c$ was not elected. Fewer than $pn$ voters can lack those $b$ defenders. Every qualifying group therefore has a voter with at least $b$ defenders, simultaneously for every outsider.

For $k$ below or at the cutoff, enumerate all committees and all $d$-subsets of each. For a given outsider and subset count the votes witnessing the comparison. Since $p,r$ are fixed the exponent is bounded by a constant.

## 3. A quantified choice of graph labels

For the lower bound start with the second-level truth problem

$$
\exists X\ \forall Y\ \Phi(X,Y)
$$

with $\Phi$ in disjunctive normal form. Equivalently we seek an assignment to $X$ for which the CNF $F=\neg\Phi$ has no satisfying extension. To see hardness directly, start with a polynomial-time predicate in an existential-universal definition of $\Sigma_2^{\mathrm P}$. Build its polynomial-size Boolean circuit on the two witnesses, fixing the instance. Introduce a variable per gate, encode each gate's truth table by constant-size clauses, and require the output to be false. For fixed $X$, satisfiability over the second witness and gate variables is exactly the existence of a counterexample to the universal quantifier. This gives the required CNF. An unused variable and tautological clauses may be added to keep the number of layers at least two.

Make a graph with one layer per variable in $X$ and one per clause of $F$. A variable layer contains its two possible truth labels, interpreted as opposite literals. A clause layer contains a separate label for each literal occurrence in the clause. Connect two labels exactly when they lie in different layers and their literals are consistent. Write $K$ for the number of layers.

The **classes** in the election have a different role from the layers. Each variable pair is a two-element class. Every clause occurrence is a singleton class. A choice of one label from each class keeps every clause occurrence and encodes an assignment to $X$. A $K$-clique among the kept labels chooses one consistent literal from each clause together with the assigned values of $X$. This is equivalent to a satisfying extension, since a consistent family of literals extends to an assignment. Thus we seek a choice avoiding a $K$-clique.

### Encoding cliques by common rows

For a graph on $q$ labels, make one row per edge forbidding its two endpoints. Add $q-\deg(v)$ further rows forbidding only $v$ for each label $v$. Finally add $q^2+1$ rows forbidding nothing. A label is allowed on all other rows. With $N_0$ rows in total, a set $S$ of $K$ labels has exactly

$$
N_0-qK+|E(S)|
$$

common allowed rows. Each selected column has $q$ forbidden incidences. The only double counts are its internal edges, each counted twice. Duplicate every row once and put

$$
N=2N_0,\qquad L=2\left(N_0-qK+\binom K2\right).
$$

Then $N$ is even, $1\le L\le N$, and at least $K$ chosen labels are commonly allowed by at least $L$ rows if and only if the chosen graph contains a $K$-clique. For the forward implication take any $K$ of the common labels.

## 4. The election for $0<p\le r<1$

The construction has one candidate per base label, a set of auxiliary candidates arranged in a circle, and a distinguished candidate $c$. The circular orders will ensure that no auxiliary candidate or $c$ can be elected.

### Sizes

Take $k$ large enough that $b\ge3$, $b-1$ is at least the number of graph classes, and $d>K$ exceeds the number of two-element classes. Add singleton filler classes to make **exactly $k$ base classes**. Fix a padding set $P$ of $d-K$ filler names, including a distinguished filler $e$. There are enough fillers since $k-(b-1)=d$.

Choose an even number $u$ of circular candidates and a voter count $n\ge ku+N$ so that

$$
u>8(k+N+1)/r,\quad
a=(b-1)u+\delta,\quad N<\delta\le (u+N)/2. \tag{2}
$$

Here and below all sizes are polynomial in the graph size for fixed $p,r$.

* If $p=r=h/\ell$ in lowest terms, choose $k$ in the residue class $hk\equiv1\pmod\ell$. Take $u$ an even multiple of $\ell$, and $n=ku+N$. Then $\delta=u/\ell+\lceil pN\rceil$. For $\ell=2$ the upper bound in (2) is exact, since $N$ is even. For $\ell>2$ the coefficient of $u$ is strictly below $1/2$, so both inequalities hold for sufficiently large $u$.
* If $p<r$, increase $k$ until $b-1>pk$. Take $u$ a multiple of four and $\delta=u/4$. For $A=(b-1)u+\delta$ put $n=\lfloor A/p\rfloor$. Since $A-p<pn\le A$ and $p<1$, the ceiling is $A$. Increasing $u$ gives $n\ge ku+N$.

One may take $k$ linear in the number of labels plus one and then $u$ linear in $k+N+1$, with constants depending on the fixed pair.

### Ballots

Order the $k$ base classes cyclically, and independently order the $u$ auxiliary names cyclically. Write $U_j$ for the entire auxiliary circle read from position $j$.

1. Make $ku$ ordinary ballots, one per pair $(i,j)$ of starting positions. Each ballot lists base class $i$, then $U_j$, then $c$, then the other base classes cyclically after $i$. In every two-element class use one internal order for half the $j$'s and its reverse for the other half, for each $i$.
2. On exactly $\delta-L$ ordinary ballots with leading class $\{e\}$, move $c$ alone to the very front. This is feasible by (2).
3. For each of the $N$ rows, put the auxiliary names first, then all base labels except $P$ and the graph labels allowed on that row, then $c$, then those excepted base labels.
4. On the remaining $n-ku-N$ ballots list the singleton base classes first, the two-element classes next, then all auxiliary names and finally $c$.

Unspecified orders within a block can be fixed arbitrarily. All ballots are strict permutations.

## 5. Why the election works

Call a committee **ordinary** if it selects one label from every base class and no other names.

### Ordinary committees

First consider an ordinary $W$ and any $d$ of its members, denoted by $D$. These represent $d$ distinct classes. An auxiliary outsider beats all of $D$ on exactly $(k-d)u=(b-1)u$ ordinary ballots, since the leading class must avoid them. The data votes add at most $N$, and the remaining ballots add none. This is below $a$.

An outsider $y$ from a base class must be the unchosen member of a pair. If its class is absent from $D$, at most $k-d=b-1$ starting classes place $y$ above $D$, since a ballot starting in a target class fails. If $D$ includes its classmate, avoid the other $d-1$ classes, leaving at most $b$ possible starts, and at most half the $u$ internal orders at each start favor $y$. Thus the ordinary ballots contribute at most $\max((b-1)u,bu/2)=(b-1)u$. The extra ballots in step 4 cannot help, because fewer than $d$ winners belong to two-element classes. The data votes again add at most $N$.

For $c$ the ordinary-ballot count before step 2 is exactly $(b-1)u$. It increases by $\delta-L$ precisely when $e\in D$. Since $N<\delta$, blocking requires $e\in D$ and at least $L$ data rows. On those rows the common lower names consist of $P$ and commonly allowed graph labels. At least $K$ such labels are therefore needed. Conversely, if $W$ contains a $K$-clique then $P$ together with that clique is a $d$-set meeting the required counts. This proves

$$
W\text{ ordinary}\quad\Longrightarrow\quad
\bigl(W\text{ stable}\iff W\text{ contains no }K\text{-clique}\bigr).
$$

### Committees using a class twice

If all $k$ winners are base names but the committee is not ordinary, choose $d$ winners including both members of a repeated class. This is possible since $d>K\ge2$. At most $d-1$ starting classes are forbidden, so any auxiliary outsider beats the set on at least $bu>a$ ballots.

### Committees containing auxiliary names or $c$

Let $x$ count the elected auxiliary names, and let $z$ equal one if $c$ is elected and zero otherwise. Assume $x+z>0$.

If $x+z\le b$, there are at least $d-1$ base winners. Fix any $d-1$ of them.

* For $z=0$ choose an elected auxiliary name immediately preceded on the circle by an omitted one $v$. This is possible since $0<x\le k<u$. The outsider $v$ beats the chosen auxiliary and those base winners on at least $b(u-1)$ ordinary ballots. There are at least $b$ starting classes avoiding the targets, and all but one auxiliary rotation work. The margin over $a$ is at least $u-\delta-b>0$.
* For $z=1$ use $c$ as the last target. Any omitted auxiliary name beats these $d$ winners on at least $bu-(\delta-L)$ ordinary votes and all $N$ data votes. The margin is at least $u-2\delta+L+N\ge L$.

It remains to consider $x+z>b$. Here $x\ge b$. Put

$$
j=x-b+1.
$$

Use as targets all $k-x-z$ elected base names, $c$ if elected, and $j$ of the $x$ elected auxiliary names. This gives $d$ targets. The following observation lets a single outsider beat the auxiliary targets on enough rotations.

**Circular spacing.** There is an omitted auxiliary name $v$ followed by a run of $j$ consecutive *elected* names in the induced cyclic order, the last at forward distance

$$
D\le 1+(j-1)u/x
$$

from $v$. The first elected name is immediately after $v$ on the full circle. Indeed, among the $x$ spans from an elected name to the $(j-1)$st next elected name, the total is $(j-1)u$ by counting gaps. Take a shortest span. While the position immediately before its first name is elected, shift the span one elected name to the left. The first endpoint moves one step and the last moves back at least one step, so the length cannot increase. This stops since $x<u$. The preceding omitted name now supplies the extra step. This includes $j=1$, when every span is zero.

Exactly $u-D$ rotations put $v$ before all $j$ targets. The excluded starts are precisely the positions strictly after $v$ through the last target, including the latter. Since $j-1=x-b$, we have $u-D\ge bu/x-1$. At least $x+z$ leading base classes are unused by the targets. Moving $c$ in step 2 can hurt this count only if $z=1$. The number of supporting ordinary ballots is therefore at least

$$
(x+z)(bu/x-1)-z(\delta-L).
$$

For $z=0$ the excess over $a$ is at least $u-\delta-x>0$. For $z=1$ it is at least

$$
u-2\delta+L+\frac{bu}{x}-(x+1)
\ \ge\ -N+L+ru-(k+1)>0,
$$

by (2), $x\le k$ and $b\ge rk$. This proves that the only stable committees are the ordinary ones avoiding a $K$-clique. Sections 3–5 give the claimed $\Sigma_2^{\mathrm P}$ lower bound, including the exact diagonal.

## 6. When a single winner suffices for a block

For $r=1$ a challenger needs only one common target. Make an arc $v\to w$ if at least $pn$ voters rank $v$ above $w$. Stability says exactly that each selected candidate brings along all its predecessors, as in [Scriven and Kohli, Theorem 6](https://arxiv.org/pdf/2611.02325v2#page=15). For $p\le1/2$ at least one direction holds on every pair. The strongly connected components are then totally ordered in the acyclic condensation. It suffices to test prefix sizes. For $p=1$ any one voter's top $k$ works. These polynomial regions are already in the paper.

For fixed $1/2<p<1$ we adapt the use of indivisible blocks and precedence constraints in [Aziz et al., Theorem 3 of the extended version](https://arxiv.org/pdf/1701.08023#page=14). They treat weak Gehrlein stability, where the threshold for an incoming arc is a **strict majority**, varying with electorate size as a fraction. Here it is a fixed rational fraction above one half. We realize a two-level system of constraints at that threshold.

Start from the [CLIQUE problem](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) on a simple graph with $q$ vertices, $M$ edges and target $2\le K\le q$. Assume $M\ge\binom K2$, since instances failing this are immediate no instances. We want one block per vertex and one per edge, with arcs from each vertex to its incident edges only.

Choose a sufficiently large even multiple $n_0$ of the denominator of $p$. Put $\beta=(2p-1)n_0-2$, nonnegative and even, with $pn_0-1>n_0/2$ and $n_0-\beta\ge4M$. This needs only $O_p(M+1)$ votes. In $\beta$ votes put all vertex blocks above all edge blocks, reversing the order within each level on half. Use the remaining votes in pairs. For each incidence $v\to e$ take a McGarvey pair

$$
v,\ e,\ R\qquad\text{and}\qquad R^{\rm rev},\ v,\ e,
$$

where $R$ lists all other blocks. The pair agrees only on the prescribed comparison. Fill unused pairs with fully reversed orders. A vertex is above a nonincident edge on $n_0/2+\beta/2=pn_0-1$ votes and above an incident edge on exactly $pn_0$ votes. Within a level every comparison splits evenly. Thus the required arcs, and only those, occur between blocks.

Choose an integer $J\ge1/(1-p)$. Expand each edge into $J$ candidates and each vertex into $(M+1)J$ candidates. Repeat each ballot $(M+1)J$ times, cycling each block through all its internal rotations equally often. Every immediate cyclic successor is below its predecessor on a fraction at least $1-1/J\ge p$ of votes. Hence each block is strongly connected, and comparisons between blocks are unchanged.

Set the committee size to

$$
J\left(K(M+1)+\binom K2\right).
$$

Every block is entirely selected or entirely omitted. Since at most $M$ edge blocks can be selected, division by $M+1$ after removing the factor $J$ forces exactly $K$ vertex blocks and $\binom K2$ edge blocks. Each selected edge needs both endpoints, so the vertices form a clique. Conversely a clique supplies such a closed set. This proves $\mathrm{NP}$-completeness.

## 7. One omission and the distinction between existence and verification

Suppose $m=k+1$. The committee omitting $c$ can be blocked only by voters ranking $c$ among their top $m-d=b$ names. Let $E_c$ be that set of voters. If $|E_c|<a$, omit $c$ and the result is stable. Otherwise, if

$$
nb\le ma,
$$

the identity $\sum_c |E_c|=nb$ forces $|E_c|=a$ for every $c$. Now each omission has only one possible blocking coalition. Intersect the lower sets of its voters and test whether at least $d$ names remain. This is polynomial. In particular, $p=r=1/2$ gives $2b\le k+1=m$ and $2a\ge n$. For fixed $p>r$, the inequality also holds for all large $k$. For the remaining bounded committee sizes one can enumerate the committees and their subsets.

For any fixed $0<p,r<1$, checking a **specified** committee is $\mathrm{coNP}$-complete even when $m=k+1$. Use the rows of Section 3 for a CLIQUE instance on $q$ vertices with $2\le K\le q$. Instances outside this range are decided immediately. Choose $k$ large enough that $d\ge K$ and $k\ge q+d-K$. Include the $q$ graph labels, $d-K$ padding names and any necessary filler in the given committee. Only $c$ is outside. Take $n$ with $a\ge N$ and $n-a\ge N$. There are $a-L$ ballots putting $c$ first, $N$ data ballots putting precisely the padding and allowed graph labels below $c$, and the rest put $c$ last. Thus $c$ blocks exactly when the graph contains a $K$-clique.

For fixed $0<p<r<1$, even **existence** with one omission is $\mathrm{coNP}$-complete. The complement has a polynomial certificate with a block for each of the $m$ possible omissions. In the preceding construction make $(b-1)/k>p$, possible for large $k$. Choose $n$ polynomially large so that

$$
\left\lfloor\frac{n-N}{k}\right\rfloor(b-1)\ge a.
$$

For example one can first ensure $(b-1)/k\ge(p+r)/2$ and then take $n$ a sufficiently large constant times $k+N$. Distribute the $n-N$ ballots with $c$ first or last evenly among cyclic rotations of a fixed order of the other $k$ names. For each such name $y$, at least $a$ voters put it among the first $b-1$ in that rotation. The union of its possible predecessors on these votes is contained in its $b-2$ immediate cyclic predecessors together with $c$. Thus if $y$ is omitted there are fewer than $b$ defenders. Only $c$ can be omitted, and that omission is stable exactly for the no instances of CLIQUE.

### The exact diagonal for one omission

Let $p=r=h/\ell<1$ in lowest terms. For **each fixed residue class** of $k$ modulo $\ell$, one-omission existence is in $\mathrm P$ when $b\le p(k+1)$, and $\mathrm{coNP}$-complete when $b>p(k+1)$. The sign is constant on a residue class. Without restricting $k$, this gives $\mathrm P$ for $h=\ell-1$ and $\mathrm{coNP}$-completeness for $h\le\ell-2$. Indeed $b-pk\le1-1/\ell$, with equality at $hk\equiv1\pmod\ell$.

The easy case follows from $nb\le ma$. For the other case, again reduce the complement of CLIQUE, adding an isolated graph vertex so $q>K$. Use the same rows with parameters $N,L$. Choose $k$ in the required residue class with $m=k+1\ge\ell(q+2)$. Partition the candidates into $\ell$ cyclically indexed blocks of sizes

$$
\left\lfloor\frac{(i+1)m}{\ell}\right\rfloor-
\left\lfloor\frac{im}{\ell}\right\rfloor,\qquad 0\le i<\ell.
$$

By telescoping, every window of $h$ consecutive blocks has size $b-1$ or $b$, since $b-1<pm<b$. The window sizes average $pm$. Rotate the indexing so $B_1,\ldots,B_h$ have total size $b-1$. Write $b-\epsilon$ for the size of the window ending at $B_0$, where $\epsilon\in\{0,1\}$.

Put $c$ in $B_0$, with exactly $q-K-\epsilon$ names following it inside that block. Put the $q$ graph labels in $B_1$. Fix an internal order of every block. Consider the ballot reading all blocks from $B_{1-h}$ cyclically. The candidates below $c$ on it form the set

$$
S=(\text{tail after }c\text{ in }B_0)\ \cup\ B_1\cup\cdots\cup B_{\ell-h}.
$$

Its size is $q-K-\epsilon+m-b+\epsilon=d+q-K$. Thus $S$ contains all graph labels and $d-K$ other names.

Take $t=N+L+1$ copies of every cyclic block start. Then $n=\ell t$ and $a=ht$. Call a start active if its first $h$ blocks include $B_0$. Every active start puts $c$ above $S$.

* Move $c$ to the bottom on all inactive votes and on $L$ active votes.
* Use $N$ copies of the inactive start $B_1$ for data. Put the forbidden graph labels first, then $c$, then the rest of $B_1$, followed by the later blocks in cyclic order with $c$ removed from $B_0$.

For $y\ne c$ in $B_i$, take the $a$ votes whose first $h$ original blocks include $B_i$. All possible predecessors of $y$ are in the window ending at $B_i$, apart from a possible promotion of $c$ on data ballots. Those ballots matter only for $1\le i\le h$. When $i<h$, the window already contains $B_0$. When $i=h$, its size is $b-1$ by construction, leaving room for $c$. In all cases removing $y$ from the resulting set leaves at most $b-1$ possible defenders. Every omission other than $c$ is blocked.

A block against omission of $c$ requires at least $L$ data ballots. It must also use a surviving ballot with start $B_{1-h}$, as all other active starts and the data together supply only $(h-1)t+N<a$ votes. Its common targets therefore lie in $S$, within which data ballots exclude precisely the forbidden graph labels. The test again requires at least $K$ commonly allowed graph labels. Conversely a clique together with the $d-K$ other names in $S$ gives $d$ targets on all $a-L$ remaining active ballots and $L$ data ballots. Thus a stable omission exists exactly when there is no clique.

For completeness, on the boundary $r=1$ one simply tests every omission by pairwise comparisons, and $p=1$ always admits a stable omission. This finishes the one-omission classification.
