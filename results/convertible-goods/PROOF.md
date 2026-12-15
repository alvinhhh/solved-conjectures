# Logarithmically many conversions for a fixed number of agents

[Question and scope](README.md) · [Finite checks](verify.py)

Let $F_n(\alpha)$ be the worst-case minimum number of goods that must be converted to obtain an envy-free allocation among $n\ge2$ agents. The goods form an arbitrary finite set. Values are nonnegative and additive. An unconverted good is assigned whole. A converted good may be shared arbitrarily, and each fraction $x$ of good $g$ has value $\alpha x v_i(g)$ to agent $i$, where $0<\alpha\le1$. All goods must be allocated. Envy-freeness means each agent weakly prefers her own bundle to every other bundle under these effective values.

**Theorem.** For each fixed $n\ge2$,

$$F_n(\alpha)=\Theta_n(1+\log(1/\alpha)).$$

An explicit upper bound for $n\ge3$ is $n-1+\lceil1024n^4\ln(n/\alpha)\rceil$. For two agents the leading constant is sharp. With $z=\log_2(1/\alpha)$,

$$F_2(\alpha)=z+O(\log(z+2))\quad(\alpha\downarrow0).$$

These bounds resolve the dependence on the conversion rate for each fixed population in [Luan, Li and Bei, §6](https://arxiv.org/pdf/2612.18418v1#page=8). They leave open the optimal joint dependence on $n,\alpha$ and the exact finite two-agent function.

## Lower bound

Use the geometric instance of [Luan, Li and Bei, Theorem 10 and Appendix B.4](https://arxiv.org/pdf/2612.18418v1#page=7). For $\alpha<1$, put $\gamma=1-(1-\alpha)/n$ and choose

$$m=\left\lceil\frac{\ln(1/\alpha)}{-\ln\gamma}\right\rceil-1.$$

Every agent values good $r$ at $\gamma^{r-1}/n$ for $1\le r\le m$. If $r$ is the first unconverted good, the total effective value is at most the discounted value of all goods plus the recovered fraction on the tail starting at $r$. This is

$$\alpha\frac{1-\gamma^m}{1-\alpha}+\gamma^{r-1}-\gamma^m
=\gamma^{r-1}+\frac{\alpha-\gamma^m}{1-\alpha}<\gamma^{r-1}.$$

Identical values require equal shares, yet good $r$ alone exceeds one share. Thus all $m$ conversions are necessary. In particular $m\ge\ln(1/\alpha)/[-\ln(1-1/n)]-1$, giving $m\ge z-1$ when $n=2$. A single identical positive good always requires one conversion, even at $\alpha=1$.

## Two agents

Let $K$ be any positive integer with $2^K>1+K/\alpha$. Reserve a most valuable good for the first agent and normalize its value to one. If there are no goods or the first agent values everything at zero, the second can take everything.

While at least $K$ other goods remain, consider the $2^K$ subset sums on any $K$ of them. They lie in $[0,K]$. Two distinct subsets have sums differing by at most $\alpha$, by partitioning into buckets with index $\lfloor s/\alpha\rfloor$. Cancel their intersection. Remove only the two disjoint differences, at least one nonempty, placing the larger on the currently poorer side of a two-way division. The absolute imbalance becomes the absolute difference of two numbers in $[0,\alpha]$, so it stays at most $\alpha$.

Convert the reserve and the fewer than $K$ unused goods. Split the latter equally. The converted reserve of value $\alpha$ can remove the entire remaining imbalance by a suitable split. Let the second agent choose. The number converted is at most $K$. For $z\ge1$ one may take $K=\lceil z+\log_2(z+1)+2\rceil$, since $2^{K-z}\ge4(z+1)>K+2^{-z}$. Together with the lower bound this proves the leading constant.

## Three or more agents

First assume all values are strictly positive. With fewer than $n$ goods convert everything and divide equally. Otherwise apply [Luan, Li and Bei, Definition 7 and Lemma 9](https://arxiv.org/pdf/2612.18418v1#page=6) at the auxiliary rate **one**. This gives distinct reserve goods $h_i$ and positive rescalings of each agent's values, written $w_i$, such that

* every nonreserve good has $w_i(g)\le1$ for every $i$,
* $w_i(h_i)=q_i\ge1$ and $w_j(h_i)\le q_i$ for every $j$.

Rescaling preserves envy comparisons. Actual conversions still use the specified $\alpha$.

### Extracting disjoint groups

Put $\delta=\alpha/(2n^3)$ and $c_n=2-1/(16n^3)$. Choose $K$ so that

$$2^K>3c_n^K(K+1)(1+K/\delta)^n.$$

For example, set $u=\ln(n/\alpha)$ and $K=\lceil1024n^4u\rceil$. Then $u>1$, $K\le1025n^4u$ and $\ln(1+K/\delta)\le\ln(2051n^7u/\alpha)\le16u$. Also $\ln(K+1)\le16u$ and $\ln3\le u$. Hence the logarithm of the factor $3(K+1)(1+K/\delta)^n$ is below $32nu$, whereas $K\ln(2/c_n)\ge K/(32n^3)\ge32nu$.

Take any $K$ unused nonreserve goods. Group their subsets by cardinality and by all $n$ integers $\lfloor w_i(S)/\delta\rfloor$. There are at most $(K+1)(1+K/\delta)^n$ groups. One group therefore contains more than $3c_n^K$ subsets. By [Bucić, He and Lee, Theorem 1](https://arxiv.org/pdf/2610.26686v1#page=2) it contains $n$ distinct sets whose pairwise intersections are the same core. Removing that core from the sets gives $n$ disjoint **nonempty** petals, since the sets have equal cardinality. In every coordinate the petal sums differ by at most $\delta$, because the same core value was removed.

Make the petals one batch and remove only their union from the unused goods. Repeat until fewer than $K$ nonreserve goods remain. These leftovers will be converted and divided equally.

### Keeping the errors independent of the number of batches

Each batch has $n$ cyclic shifts assigning its petals to $n$ bundle positions. Introduce a probability vector on the shifts of each batch. Require each position, in each agent's coordinate, to have expected total value exactly one $n$th of the value of all petals. Uniform shifts are feasible.

With $b$ batches this bounded polytope has $b$ probability-sum equations, $n^2$ balance equations and nonnegativity. At a vertex there are at most $b+n^2$ positive variables. Otherwise the corresponding columns are linearly dependent and a small perturbation in either direction preserves feasibility. Every batch uses at least one positive variable, so at most $n^2$ batches use more than one. For each such batch select any supported shift. In any coordinate and position the change is at most $\delta$, as all petal values of that batch lie in an interval of length at most $\delta$.

Thus every integral position differs from its coordinate average by at most $n^2\delta$. Any two positions differ by at most $2n^2\delta=\alpha/n$ in every coordinate, regardless of how many batches were removed. With no batches the same bound holds trivially.

### Paying the remaining envy

Assign positions to agents to maximize the sum of the recipients' normalized values. Write $I_i$ for the resulting bundle of agent $i$. Give arc $i\to j$ length $w_i(I_j)-w_i(I_i)$. No directed cycle has positive length, since reassigning along it would improve the sum. Each arc has length at most $\alpha/n$. Let $s_i$ be the maximum length of any walk starting at $i$, including the empty walk. Removing nonpositive cycles reduces the search to simple paths. Consequently $0\le s_i\le(n-1)\alpha/n$ and prepending one arc gives

$$w_i(I_i)+s_i\ge w_i(I_j)+s_j.$$

Now use the subsidy implementation of [Luan, Li and Bei, Lemma 8](https://arxiv.org/pdf/2612.18418v1#page=6). Convert each $h_i$, give fraction $s_i/(\alpha q_i)\le1$ to $i$, and distribute the remainder of each reserve equally among all agents. The targeted part gives $i$ exactly $s_i$ and is worth at most $s_i$ to any other agent. The equal portions of reserves and leftovers add the same value to every position in any fixed coordinate. The displayed inequalities therefore give envy-freeness. Only the $n$ reserve goods and at most $K-1$ leftovers were converted.

Finally, for nonnegative values add a common positive perturbation tending to zero. A subsequence fixes the converted set and the discrete assignments, since the instance is finite. On a further subsequence the fractional assignments converge by compactness. All feasibility and envy inequalities pass to the limit, as in [Luan, Li and Bei, Lemma 2](https://arxiv.org/pdf/2612.18418v1#page=4). This completes the proof.
