# The relations in Remark 6

[Question and source conventions](README.md) · [Lean conclusion](../../lean/MallardAnswer.lean) · [Finite checks](verify.py)

Fix $n\ge2$ and pairwise coprime odd integers $q_i\ge3$ in any order. Put
$$
P=\prod_{i=1}^n q_i,\qquad s_i=P/q_i,\qquad F=(n-1)P-\sum_i s_i .
$$
For the report take $q_1,\ldots,q_n$ to be the first $n$ odd primes in descending order. We use the displayed formula for $F$ in [equation (6)](https://vadim.sdsu.edu/reu/2023-3.pdf#page=21). Its Frobenius interpretation is unnecessary for the proof.

Write $(u,k)$ for a factorization of $2\sum_i s_i u_i+Fk$, with $u\in\mathbb N_0^n$ and $k\in\mathbb N_0$. Let $e_i$ be the $i$th unit vector. Fix **one** coordinate $c$. The proposed relations, with the indices interpreted as in [Example 2.5.3](https://vadim.sdsu.edu/reu/2023-3.pdf#page=26), are

$$
\begin{aligned}
(0,4)&\sim\left((q_j-2)_{j=1}^n+(n-2)q_c e_c,\ 0\right),\\
(e_i,2)&\sim\left(\sum_{j\ne i}(q_j-1)e_j,\ 0\right) &&(1\le i\le n),\\
(q_i e_i,0)&\sim(q_{i+1} e_{i+1},0) &&(1\le i<n).
\end{aligned}
$$

A step uses either direction and adds the same nonnegative vector to both sides. A presentation connects precisely the pairs of equal weight. Minimality means that deleting any single relation destroys that property.

**Theorem.** This list is a minimal presentation if and only if $n\ge3$. This holds for each choice of $c$ separately.

## Generation for three or more factors

We have $3s_i\le P$ and $n\ge3$, so $\sum s_i\le nP/3 < (n-1)P$. Also $F$ is odd by parity. Every displayed move preserves weight by $q_i s_i=P$. If $\sum_i s_i u_i=F$, adding $\sum_i s_i$ and reducing modulo each $q_i$ would give $q_i\mid u_i+1$. Indeed $s_i$ is invertible modulo $q_i$ and all other $s_j$ vanish there. This forces $\sum s_i(u_i+1)\ge nP$, contradicting its value $(n-1)P$.

Among factorizations reachable from a given one, minimize $k$, and subject to that minimize $\sum_i (i-1)s_i u_i$. The result satisfies

- $k\le3$ by the first move.
- If $k\ge2$, then $u=0$ by the second group of moves.
- For $i>1$ one has $u_i<q_i$. Otherwise shifting a whole packet to coordinate $i-1$ decreases the second quantity by $P$.

Two such reduced factorizations of equal weight have the same parity of $k$. If the two counts differ by two, the factorization with larger $k$ uses no older generators, and the other represents $F$ using the $s_i$, which was excluded. Thus $k$ is the same. Reducing the equality of the remaining weights modulo each $q_i$ shows that corresponding coordinates agree modulo $q_i$. The bounds make the coordinates with $i>1$ equal. Equality of weights fixes the remaining coordinate. Every equal-weight pair therefore reaches the same reduced factorization.

## Minimality

The vectors $(0,4)$ and $(e_i,2)$ each allow only the indicated move. In particular the opposite sides of the first two groups of moves have at least two nonzero older coordinates, and whole packets require at least three units on one axis.

Starting at a pure packet $(q_i e_i,0)$, the first two types cannot apply in either direction, by the same support observation and the zero last coordinate. A packet move must consume the whole packet and leave another pure packet. These are exactly the vertices of a path, so removing the edge from $i$ to $i+1$ disconnects its endpoints.

## The two-factor boundary

When $n=2$ the packet edge can be replaced by
$$
(q_1e_1,0)\ \sim\ (e_1+e_2,2)\ \sim\ (q_2e_2,0)
$$
using the two middle relations with one extra older unit. This argument concerns redundancy alone. For the first two odd primes, $(q_1,q_2)=(5,3)$, it gives the explicit path at weight 30 for the generators $6,10,7$.
