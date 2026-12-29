# Attainment at the boundary by subdivided expanders

The strict inequality in the [linear cutoff](SHARP.md) cannot be replaced by a weak one. In fact there are arbitrarily large connected simple graphs with
$$
 5n=16(k-1),\qquad \frac{\varphi(G)}{2m}=\frac{104}{105}+o(1).
$$
Here $n,m$ are the numbers of vertices and edges, $k=m-n+1$, and $\varphi(G)$ is the largest directed mean hitting time of a simple random walk.

Take connected $d$-regular graphs $F$ of orders $N\to\infty$ with $d=7$, girth tending to infinity and nontrivial adjacency eigenvalues of absolute value at most $6$. Existence follows, for example, from [Paredes, *Spectrum preserving short cycle removal on regular graphs*, Theorem 1.10](https://arxiv.org/pdf/2002.07211#page=5) with $\epsilon=1$. Replace each edge by a three-edge path with two fresh internal vertices. Then
$$
 n=(d+1)N=8N,\qquad m=3dN/2,\qquad k-1=5N/2.
$$

## Hitting times on the regular graph

Let $J(x,y)$ denote the mean hitting time in $F$, $P$ its transition matrix and $\Pi$ the matrix with all entries $1/N$. Put
$$
 Z=\sum_{j\ge0}(P^j-\Pi).
$$
The spectral hypothesis bounds the operator norm of the summand by $(6/7)^j$, including at $j=0$. Since $(I-P)Z=I-\Pi$, the first-step equations give
$$
 J(x,y)=N(Z_{yy}-Z_{xy}).
$$

For every fixed $T$ and all sufficiently large graphs in the sequence, the radius-$T$ neighborhoods are trees, so the probabilities of walks of at most $T$ steps returning to the root or ending at a specified neighbor are the same as on the infinite $d$-regular tree. On that tree the probability of ever reaching a fixed vertex from a neighbor is $1/(d-1)$, by the biased distance walk with inward probability $1/d$. For example the chance to hit distance zero before distance $R$, from one, is $((d-1)^{-1}-(d-1)^{-R})/(1-(d-1)^{-R})$. Thus the expected visit counts from the target and from a neighbor are respectively $(d-1)/(d-2)$ and $1/(d-2)$, by summing successive returns.

First truncating at $T$, then taking $N$ large and finally $T$ large proves uniformly
$$
 Z_{yy}=\frac65+o(1),\qquad Z_{xy}=\frac15+o(1)\quad(x\sim y).
$$
For arbitrary $x,y$, the initial $T+1$ summands total at least $-(T+1)/N$ and the remaining tail is uniformly small. If the distance tends to infinity, every fixed initial sum is eventually exactly $-(T+1)/N$. Hence
$$
 \max_{x,y} J(x,y)\le(6/5+o(1))N,\quad
 J(x,y)=(1+o(1))N\ (x\sim y),\quad
 J(x,y)=(6/5+o(1))N\ (\operatorname{dist}(x,y)\to\infty).
$$

## Eliminating the two new vertices per edge

Fix a target $y$ in the subdivided graph. Let $h(z)=H(z,y)$ there. The unnormalized graph Laplacian satisfies $\Delta h=\deg-2m\,\mathbf1_y$ by the first-step equations and cancellation. On an ordinary subdivided edge $u,a,b,v$ with neither internal vertex the target,
$$
 h(a)=\frac{2h(u)+h(v)}3+2,\qquad h(b)=\frac{h(u)+2h(v)}3+2 .
$$
If $a=y$, subtract $4m/3$ in the first formula and $2m/3$ in the second. These identities follow by solving the two degree-two equations. Every internal start is therefore bounded by two plus the maximum over original starts.

If $y$ is an original vertex, substitution gives $\Delta_F h=9d\,\mathbf1-6m\,\mathbf1_y$ on the original vertices, so $h(x)=9J(x,y)$ there. For an internal target orient its path so $a=y$. Substitution now gives
$$
 \Delta_F h=9d\,\mathbf1-4m\,\mathbf1_u-2m\,\mathbf1_v.
$$
Since $\Delta_F J(\cdot,z)=d\,\mathbf1-dN\,\mathbf1_z$, this determines $h$ up to a constant on the original vertices. The condition $h(a)=0$ fixes it, giving
$$
 h(x)=6J(x,u)+3J(x,v)+\frac{4m}3-2-2(J(u,v)+J(v,u)).
$$

For original targets the largest time is at most $(54/5+o(1))N$. For internal targets it is at most
$$
 \left(\frac{54}5+14-4+o(1)\right)N=\left(\frac{104}5+o(1)\right)N.
$$
The latter value is attained to leading order by an original vertex whose distances in $F$ from $u,v$ tend to infinity. Such vertices exist since fixed-radius balls have bounded size. Divide by $2m=21N$ to obtain the claimed ratio.
