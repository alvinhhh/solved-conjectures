# A sharper constant from a minimum weight basis

In the notation of [ENTROPY](ENTROPY.md), one has the finite bound
$$
                   \log_2\frac{g}{2t}
                      \le\left(1+\frac dg\right)\frac{w^2}{4g^2}.
                                                                       \tag{1}
$$
In particular, in every sufficiently large degree the number of noncenters satisfies
$$
                   b\ge (1-o(1))d\sqrt{\log_2 d} .
$$
The argument uses the retained blocks, the count of distinct rows and the joint support estimate from ENTROPY. It replaces the individual coordinate estimates with one estimate for their total weight.

Let $Z$ be uniform on the $M$ distinct rows of $P$, $a_j=\mathbb E(1+Z_j)$ and $V=\operatorname{im}P$ as there. Let $r=\dim V$ and $Q=w^2/(4g^2)$. We have $r\le Q$ and $\sum_j a_j\le dw/g$. Order all coordinates by nondecreasing $a_j$, breaking ties arbitrarily. Retain a coordinate if its restriction to $V$ is linearly independent of those retained previously. This yields a basis of $V^*$ indexed by a set $I$.

For a threshold $s\ge0$ let $S_s=\{j:a_j>s\}$. After all coordinates outside $S_s$ have been processed, the subspace where those coordinates vanish has dimension exactly $|I\cap S_s|$, by the greedy rule and rank-nullity. Its joint support lies inside $S_s$. Thus
$$
               |I\cap S_s|\le\frac{|S_s|^2}{4g^2}\le\frac{Q}{w}|S_s|.
$$
Integrating the counts over $s\ge0$ gives
$$
                      \sum_{j\in I}a_j\le\frac{Q}{w}\sum_j a_j
                                            \le Qd/g .                  \tag{2}
$$

The nonnegative integer vectors $(1+Z_j)_{j\in I}$ distinguish the $M$ rows. Give a vector $(n_j)_{j\in I}$ probability $2^{-r-\sum_j n_j}$, a probability distribution since $\sum_{n\ge0}2^{-1-n}=1$. The probabilities of the $M$ distinct vectors sum to at most one. The arithmetic-geometric mean inequality and (2) give
$$
             \log_2 M\le r+\sum_{j\in I}a_j\le Q(1+d/g).
$$
Now $M\ge g/(2t)$ proves (1). With $t=\lceil\sqrt d\log d\rceil$, $g/d\to1$ and $w\le b$, inequality (1) yields the stated asymptotic bound. The case $b>2d\sqrt{\log d}$ omitted in the reduction of ENTROPY already satisfies it, since $2\sqrt{\log 2}>1$.
