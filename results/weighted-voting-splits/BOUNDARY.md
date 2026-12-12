# A strict majority when the quota exceeds the outside weight

[Main proof](PROOF.md) · [Statement and sources](README.md)

Let $m$ labelled outsiders have weight one, and let the other voters, called marked, have positive integer weights totalling $B$. The total weight is $W=m+B$. Write $U$ for the probability that an outsider is pivotal in a uniform order. We prove

$$
m<T\le B\quad\Longrightarrow\quad
U\le\frac{W-1}{2W}.
$$

Thus the marked voters receive at least $(W+1)/(2W)$ of the power. Marked voters of weight one are allowed throughout.

## 1. A bound on permutation cycles

Consider a different random object, a uniform permutation written as disjoint cycles. Its labels consist of $m-1$ units and $r$ marked labels, with total marked weight $A\le m$ and $m\ge1$. We claim that for every $s\ge m$ the expected number of cycles whose labels have total weight $s$ is at most $1/m$.

We can assume $s\le m-1+A$. Let $t=m-1+A-s$, so $0\le t<A$. Use $[a]=1+x+\cdots+x^{a-1}$, taking $[0]=0$. For the marked weights $b_i$ define

$$
P(y)=\sum_{\ell\ge0}P_\ell(x)y^\ell
=\frac{\prod_i(1+y[b_i])-x^A}{1-x+y}.
$$

The empty list gives zero. Adjoining a weight $a$ to a list of total $C$ with polynomial $Q$ gives

$$
P=(1+y[a])Q+x^C[a].
$$

This proves polynomiality, nonnegative coefficients and $P_0=[A]$. We need the following coefficientwise inequality for $\ell\ge1$,

$$
\ell P_\ell\le A P_{\ell-1}.
$$

Induct on the list. For $\ell=1$, use $P_1=Q_1+[a]Q_0\le C[C]+a[A]\le A[A]$. Here every coefficient of $[a][C]$ is at most $a$ and its support lies below $A$.

For $j\ge1$, the definition gives $(1-x)Q_j+Q_{j-1}\ge0$. Thus the coefficient at $h-1$ of $Q_j$ is at most the sum of the coefficients at $h$ of $Q_j$ and $Q_{j-1}$. Coefficients at negative indices are zero. Iterate the inequality over $0,\ldots,a-1$ shifts and add. Each shifted coefficient of $Q_{j-1}$ occurs at most $a$ times, giving

$$
[a]Q_j\le aQ_j+a[a]Q_{j-1}.
$$

Now for $\ell\ge2$, apply this bound with $j=\ell-1$ and the inductive hypothesis at $\ell$ and $\ell-1$,

$$
\begin{aligned}
\ell P_\ell
&=\ell Q_\ell+(\ell-1)[a]Q_{\ell-1}+[a]Q_{\ell-1}\\
&\le C Q_{\ell-1}+C[a]Q_{\ell-2}+aQ_{\ell-1}+a[a]Q_{\ell-2}\\
&=A P_{\ell-1}.
\end{aligned}
$$

It remains to identify the cycle count. A fixed set of $k>0$ labels forms a cycle with probability $(k-1)!(D-k)!/D!$ for $D=m-1+r$. This counts cyclic orders on the set and permutations off it. The same number equals $\int_0^1q^{D-k}(1-q)^{k-1}\,dq$. Mark the complement of the cycle with $x$. By linearity of expectation our expected count is

$$
\int_0^1 [x^t]\left((1-q+qx)^{m-1}\prod_i(1-q+qx^{b_i})\right)\frac{dq}{1-q}.
$$

Take the coefficient before integrating. In particular the empty cycle is excluded. Set $u=q(1-x)$. The marked product equals $x^A+(1-q)(1-x)P(-u)$. The $x^A$ term vanishes at degree $t$ before division by $1-q$. The remaining integral is

$$
[x^t]\int_0^{1-x}(1-u)^{m-1} P(-u)\,du.
$$

This is polynomial integration. Extending the upper limit to one adds a multiple of $x^m$, as follows by putting $1-u=xv$ on the extra interval. Since $t<A\le m$, this does not affect the coefficient.

Write $z^{\overline j}=z(z+1)\cdots(z+j-1)$, with empty product one. Integrate each monomial. The expected count multiplied by $m$ is

$$
\sum_{\ell\ge0}(-1)^\ell
\frac{\ell! [x^t]P_\ell}{(m+1)^{\overline\ell}}.
$$

Its first term is one and successive magnitudes do not increase, by the coefficient inequality and $A\le m$. Pairing the negative terms with the following positive terms proves the claim.

## 2. From a cycle to a pivotal rank

Return to a uniform voting order, now of $m$ units and the $r$ marked labels of total $A\le m$. There are $N=m+r$ voters. Let $R$ be the pivot's rank from one at quota $h$, and let $E$ denote the event that a unit pivots. Put $G(h)=\mathbb E[\mathbf 1_E R/(N+1)]$ for $1\le h\le A$, and $G(h)=0$ for $h\le0$.

On $E$ the successors have weight $m+A-h\ge m$, so $R<N$. We claim

$$
\mathbb E\left[\mathbf 1_E\frac{N}{N-R}\right]\le1,
$$

taking the integrand as zero off $E$. Fix a candidate unit and a set of predecessors of weight $h-1$. The probability of exactly this set before the unit is $(R-1)!(N-R)!/N!$. Multiplication by $N/(N-R)$ gives

$$
\frac{(R-1)!(N-R-1)!}{(N-1)!}.
$$

This is the probability that the successor set is a cycle in a uniform permutation of the other $N-1$ labels. The possible successor sets are exactly the sets of weight $m+A-h$. The preceding bound on the expected number of cycles therefore gives at most $1/m$ per candidate. Sum over the $m$ units. Since $R(N-R)\le N^2/4$, we obtain

$$
G(h)\le\frac{N}{4(N+1)}.
$$

## 3. Induction on the voting game

Induct on $(W,B)$ in lexicographic order. When $m=0$ the claim holds. Write $M=m+1$, and suppose first that $M<T<B$. For a fixed subset of $i$ of the $n$ marked voters, of weight $w$, let $u=T-w$ and $v=M-u$. The probability that a unit pivots with exactly this marked predecessor set is

$$
\frac{u^{\overline i} v^{\overline{n-i}}}{M^{\overline n}}
$$

if $u,v>0$, and zero otherwise. Indeed there are $u-1$ preceding units. Choose the pivot from the $m$ units, choose those predecessors from the others, and order both sides independently.

Choose a marked voter uniformly and transfer one unit of its weight to a fresh outsider. Retain any zero-weight dummy for counting and delete it afterwards. The total weight stays fixed, the marked total decreases by one, and $m+1<T\le B-1$. Each previously positive contribution has expected new value divided by old value equal to

$$
\frac{1+\big(i^2/u+(n-i)^2/v\big)/n}{1+n/M}\ge1.
$$

Choosing a marked predecessor increases $u$ by one. Choosing a marked successor increases $v$ by one. The inequality is Cauchy–Schwarz with $u+v=M$. Additional contributions are nonnegative. Thus the original $U$ is at most the average of its successors, all bounded by induction with the same $W$.

The two remaining quotas $T=B$ and $T=M$ correspond under reversal. Take $T=M$. If every marked weight is at most $B-M$, condition on the last voter. The other voters can still reach $M$ and their marked total is at least $M$. The order on those voters is uniform, and their total weight is smaller. Apply induction and use that $(W-1)/(2W)$ increases with $W$.

Otherwise choose a marked weight $L>B-M$. The remaining marked total $A=B-L$ is at most $m$. Remove that voter and reinsert it uniformly in one of the $N+1$ slots among the other $N=m+r$ voters. Its contribution when it precedes a pivotal unit is $G(M-L)$, because a rank-$R$ pivot leaves $R$ insertion slots before it. A nonpositive shifted quota gives no such contribution. When the voter follows a pivotal unit, reverse the entire order to quota $B$. The resulting contribution is $G(B-L)=G(A)$. Both arguments are at most $A$.

Summing the two bounds and using $N+1\le W$ gives

$$
U\le\frac{N}{2(N+1)}\le\frac{W-1}{2W}.
$$

This completes the induction.

## Formal proof

The [coefficient inequality](../../lean/Coeff.lean) and [alternating estimate](../../lean/Telescope.lean) use exact rational sequences. [PivotExpansion](../../lean/PivotExpansion.lean) expands the same coefficients by marked subsets using finite differences, which gives the rank inequality without integration. The [insertion](../../lean/PivotSplit.lean), [interior transfer](../../lean/PivotInterior.lean) and [final induction](../../lean/PivotBound.lean) then bound the probability in every admissible game.
