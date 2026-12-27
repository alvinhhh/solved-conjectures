# Minimum mean when three coupons are omitted

In [Zderzhikov and Shabanov, §8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38), consider the $(7,3)$ problem. On every draw, an independent triple is sampled from the same arbitrary distribution on the 35 triples, and its **complement** is collected. Write $T$ for the first draw by which all seven coupons have appeared.

**Theorem.** Up to permutation there is a unique law minimizing $\mathbb E T$. It puts probability $x$ on a triple $A$ and $y=(1-x)/4$ on each of the four triples in the complement. The parameter $x$ is the unique minimizer on $(0,1)$ of
$$
 M(x)=1+\frac{x}{1-x}+
 (1-x)\left(\frac1{1-y}+\frac3{1-3y}-\frac3{1-2y}\right).
$$
Numerically $x=0.48752131\ldots$ and $M(x)=2.96926816\ldots$.

## The comparison value

With the indicated law, failure after $n\ge1$ draws requires either all draws to be $A$, or all to lie in its complement without having used all four triples there. In the latter case the labels are the four points, each point labeling the triple that excludes it. Thus failure has probability
$$
 x^n+c_n(1-x)^n,\qquad c_n=4(3/4)^n-6(1/2)^n+4(1/4)^n.
$$
Summing from $n=1$ and adding the initial 1 gives $M$. This function is strictly convex on $(0,1)$, since every summand is convex and the $n=2$ summand is strictly convex. It is continuous at 0 and tends to infinity at 1. Also $M(0)=25/3$ and direct substitution gives
$$
 M(49/100)<297/100.
$$
This proves the claimed uniqueness of the parameter within the family. It remains to show that every global minimizer belongs to that family.

## A bound on the common derivative

Write $p_i$ and $q_{ij}$ for the probabilities of omitting point $i$ and of omitting both $i,j$. A minimum exists on the probability simplex since the mean is a sum of nonnegative continuous failure probabilities, hence lower semicontinuous. It is finite by the comparison above. Fix a minimizing law $w$. In particular $m=\max_i p_i<1$.

For a triple $A$, let $S_n(A)$ be the probability that some point of $A$ is omitted in all of $n$ independent draws. Set $S_0(A)=1$. In a neighborhood of $w$, the mean is the sum of the homogeneous polynomials in the masses obtained by weighting each ordered failing sequence by the product of its entries, including the constant for $n=0$. The partial derivative with respect to the mass of $A$ is
$$
 G(A)=\sum_{n\ge0}(n+1)S_n(A).
$$
Indeed one of $n+1$ positions is fixed to $A$. The other entries must omit some common point of $A$. To justify differentiation, take a neighborhood where every sum of absolute masses through a point is bounded by a common $r<1$. The absolute sums in degree $n$ and for the derivative in degree $n+1$ are bounded by $7r^n$ and $3(n+1)r^n$ respectively.

Transferring mass between any two positive triples shows that $G(A)$ is a constant $K$ on the support. The crucial inequality is
$$
 S_{i+j}(A)\le S_i(A)S_j(A).
$$
The common point must survive both independent parts. Consequently on each positive triple
$$
 K=\sum_{i,j\ge0}S_{i+j}(A)\le \left(\sum_{j\ge0}S_j(A)\right)^2.
$$
Averaging the square roots over the first draw gives
$$
 \sqrt K\le \mathbb E T-1<197/100. \tag{1}
$$

## The point most often omitted

Fix $i$ with $p_i=m$ and let $D=\{j\ne i:q_{ij}>0\}$, $t=|D|$. Clearly $m\ge3/7$, $t\ge2$ and $\sum_{j\in D}q_{ij}=2m$. For each $j\in D$ some support triple contains both $i$ and $j$. Counting just these two possible common points in the series for $G$ yields
$$
 K\ge \frac1{(1-m)^2}+\frac1{(1-p_j)^2}-\frac1{(1-q_{ij})^2}.
$$
In particular $L=K-(1-m)^{-2}\ge0$. For $0\le q\le m$ put
$$
 f(q)=1-\frac{1-q}{\sqrt{1+L(1-q)^2}}.
$$
Then $p_j\le f(q_{ij})$, and $f'(q)=(1+L(1-q)^2)^{-3/2}$ is increasing. Thus $f$ lies below the chord joining its endpoint values $1-1/\sqrt{1+L}$ and $1-1/\sqrt K$. Summing the chord gives
$$
 3=\sum_j p_j\le(7-t)m+2(1-1/\sqrt K)+(t-2)(1-1/\sqrt{1+L}).
$$
Here $1-1/\sqrt{1+L}<m$, since $1+L\le 1+(197/100)^2-(7/4)^2<(7/4)^2$. If $t\ge3$, the right hand side is therefore at most its value for $t=3$. Put $u=1-m$ and $v=1/\sqrt{1+L}$. We obtain
$$
 4u+v+2/\sqrt K\le4,\qquad u^{-2}+v^{-2}=1+K. \tag{2}
$$
Hölder applied to $(4u)^{2/3}(u^{-2})^{1/3}+v^{2/3}(v^{-2})^{1/3}$ gives
$$
 4u+v\ \ge\ \frac{(4^{2/3}+1)^{3/2}}{\sqrt{1+K}}.
$$
This contradicts (2). For an exact check, $(1259/500)^3<16$ and
$$
 (1+1259/500)^3>
 \left(4-\frac{200}{197}\right)^2
 \left(1+(197/100)^2\right).
$$

Hence $t=2$. The only triple through $i$ is $A=\{i\}\cup D$, of mass $m$. Its other points cannot appear elsewhere since their marginals are at most $m$. Every other positive triple is in the complement.

## Equality on the four points

Conditional on using only the complement, the success event after $n$ draws is that all four labels occur. For fixed total mass this probability is maximized by uniform labels. In fact, averaging the weights of any two labels cannot decrease the probability. Condition on the positions assigned to that pair and all other labels. If the other labels are present and the pair has $j\ge2$ positions, its conditional success probability is $1-z^j-(1-z)^j$ for the fraction $z$ assigned to the first label. This is maximal at $z=1/2$. Repeatedly averaging the largest and smallest weights converges to equal weights, since each operation decreases the sum of squares by half the squared range. At $n=4$ uniform weights are uniquely best by the product inequality. Both sides have positive mass, so equality of means forces all four weights equal. The strict convexity already proved gives the result.
