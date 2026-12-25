# When the balanced clique–path–biclique construction misses the minimum

## Answer

Let $\lambda(G)$ denote the second smallest eigenvalue of the normalized Laplacian. Over graphs of order $n$ for which $G$ and $\bar G$ are both connected, let $F_n$ minimize $\max(\lambda(G),\lambda(\bar G))$ and $S_n$ minimize $\lambda(G)+\lambda(\bar G)$.

[Sun, Zhang and Das, §5, Problem 2](https://arxiv.org/pdf/2612.39064v1#page=20) ask for the extremizers and in particular whether their constructions are the only ones for large $n$. **The answer to the latter question is no for both objectives.** In fact most orders force a change in the construction for the maximum, and at least half do so asymptotically for the sum.

Write $H(k,\ell,b)$ for their whole family. Join a vertex of $K_k$ to a vertex of $K_{b,b}$ by a path with $\ell$ new internal vertices, where $k,b\ge2$ and $\ell\ge1$. Call an order successful for an objective when **some** member of this family attains its minimum.

**Theorem.** Among orders $n\le N$ the number of successes is

* $O(N^{7/8})$ for the maximum,
* at most $N/2+O(N^{3/4})$ for the sum.

The bound also applies if complements are included, by symmetry. In particular infinitely many orders fail for both objectives at once. The full characterization is open here.

The two obstructions differ. For the sum an almost optimal choice of the number of vertices outside the biclique has a parity constraint. Unbalancing the two parts by one removes it. For the maximum one can add or remove a single edge unless the two spectral gaps are very close. That forces two integer parameters into narrow ranges.

## Setup

Allow also $H(k,\ell;a,b)$ with biclique parts $A,B$ of sizes $a,b\ge2$, $|a-b|\le1$. Put $T=A\cup B$, $O=V\setminus T$, $m=k+\ell$ and $n=m+a+b$. Label the path $p,v_1,\ldots,v_\ell,q$ with $p$ in the clique and $q\in A$. Write $K'=K_k\setminus\{p\}$ for the other clique vertices. These graphs and their complements are connected. For example, in the complement all edges between $O$ and $T$ are present except $v_\ell q$.

Use $\lambda=\lambda(H)$ and $\bar\lambda=\lambda(\bar H)$. For the graph in use, let $d_i$ be its degrees. The variational formula from [§2 of the paper](https://arxiv.org/pdf/2612.39064v1) is
$$
\lambda(G)=\min_{f\ \mathrm{nonconstant}}\frac{E(f)}{Q(f)},\qquad
 E(f)=\sum_{ij\in E(G)}(f_i-f_j)^2,\qquad Q(f)=\min_z\sum_i d_i(f_i-z)^2 .
$$
Count each edge once. The minimizing center is the degree-weighted mean. Define the rooted quantity
$$
\Lambda(k,\ell)=\min_{f\ne0\text{ on }O}
 \frac{E_{H[O]}(f)+f(v_\ell)^2}{\sum_{i\in O}d_i f_i^2},
$$
using degrees in $H$. This depends only on $k,\ell$. Constants $C,c>0$ may change between estimates.

## 1. Restricting the possible sizes

For $a=b$, with $w=\ell+2b$, we have
$$
\bar\lambda\ge\frac{\min(w,m)-4}{n-1},\qquad
\bar\lambda\ge\min\left(\frac12,\frac{k-2}{n-1}\right). \tag{1}
$$

For the first inequality, center at the ordinary mean. The denominator is at most $n-1$ times the centered squared norm. For the ordinary Laplacians $L(\bar H)=nI-J-L(H)$, where $J$ is the all-ones matrix. Before the path edges are added the norm of $L(H)$ is $\max(k,2b)$, and the path contributes at most four.

For the second, put $R=V\setminus K_k$, let $z$ be the ordinary mean on $R$, and let $Z=\sum_R(f-z)^2$. In $\bar H$ each vertex of $K'$ has neighborhood $R$, while $p$ has neighborhood $R\setminus\{v_1\}$. Using $(x-y)^2\ge x^2/2-y^2$ on the latter edges gives
$$
 E\ge w\sum_{K'}(f-z)^2+(k-2)Z+\tfrac12(w-1)(f_p-z)^2 .
$$
The corresponding upper bound for $Q$ has coefficients $w,n-1,w-1$. This proves (1). Consequently $\max(\lambda,\bar\lambda)=O(n^{-3/4})$ forces $m=O(n^{1/4})$. The alternative $w=O(n^{1/4})$ makes the second lower bound at least $1/2$ eventually.

## 2. Approximating the two gaps

Uniformly for $m\le Cn^{1/4}$, including the two unequal part sizes, we claim
$$
\bar\lambda=2m/n+O(m^2/n^2),\qquad
\Lambda(1-C/n)\le\lambda\le\Lambda(1+Cm^2/n^2). \tag{2}
$$

**Complement.** Use the trial values $1,-1,0$ on $A,B,O$. Then $E\le m(n-m)$, while $Q\ge(n-m)(n/2-3)-O(1)$ since the degrees on $T$ are at least $n/2-3$ and $|a-b|\le1$.

For the lower bound take ordinary means $\alpha,\beta$ on $A,B$, and put $\gamma=(\alpha+\beta)/2$, $\delta=(\alpha-\beta)/2$,
$$
V_0=\sum_A(f-\alpha)^2+\sum_B(f-\beta)^2,\qquad W=\sum_O(f-\gamma)^2 .
$$
Each part induces a clique in the complement. With $x=f_o-\gamma$, the contribution from all possible edges from $o$ to $T$ is at least $a(x-\delta)^2+b(x+\delta)^2\ge(n-m-1)(x^2+\delta^2)$. The missing edge at $o=v_\ell$ costs at most $3(x^2+\delta^2+V_0)$. Thus
$$
\begin{aligned}
E&\ge(\min(a,b)-3)V_0+[m(n-m-1)-3]\delta^2+(n-m-4)W,\\
Q&\le\tfrac12(n+m)[V_0+(n-m)\delta^2]+nW .
\end{aligned}
$$
The second line uses center $\gamma$. The ratios for $V_0,W$ tend to one. The remaining ratio is $2m/n-O(m^2/n^2)$.

**Original graph.** Extend a rooted minimizer by zero on $T$. Centering loses at most a fraction $\mathrm{vol}(O)/\mathrm{vol}(H)=O(m^2/n^2)$ of its denominator by Cauchy–Schwarz.

Conversely subtract the mean on $T$ weighted by its internal degrees $d_i^T$, giving $g$. As $\lambda(K_{a,b})=1$, its internal energy $E_T$ is at least $\sum_Td_i^Tg_i^2$. With $\kappa=d_q^T/2\ge(n-m-1)/4$, completing the square gives
$$
(g(v_\ell)-g(q))^2+E_T/2\ge \frac{\kappa}{1+\kappa}g(v_\ell)^2 .
$$
The other half of $E_T$ dominates $\sum_T d_i g_i^2/4$. Since $Q\le\sum_Vd_i g_i^2$, the quotient is at least $\min(\kappa\Lambda/(1+\kappa),1/4)$. The next estimate gives $\Lambda\le1/6$, proving (2).

**Root bounds.** We use
$$
\frac1{(\ell+1)(k^2+k+\ell)}\le\Lambda(k,\ell)\le
\frac1{(\ell+1)(k^2-k+1)} . \tag{3}
$$
For the upper bound take value one on the clique and decrease linearly to zero along the path. For the lower bound split the energy into path energy $E_P$ including the root edge and clique energy $E_K$. At distance $j$ along the path from the root, $f^2\le jE_P$. Thus internal path vertices contribute at most $\ell(\ell+1)E_P$ to the denominator. Since $\sum_{K_k}(f_u-f_p)^2\le E_K$, the clique contributes at most
$$
(1+\epsilon)k^2(\ell+1)E_P+(1+1/\epsilon)kE_K .
$$
Take $\epsilon=1/(k(\ell+1)-1)$ and use $\epsilon k^2\le k$.

Choosing $k=2\ell$ with $\ell=(n/24)^{1/4}+O(1)$ of the same parity as $n$ now gives
$$
F_n\le54^{1/4}n^{-3/4}(1+Cn^{-1/4}),\qquad S_n\le2F_n .
$$
Indeed the leading estimates $1/(4\ell^3)$ and $6\ell/n$ agree at that scale. Any successful balanced member therefore has $cn^{1/4}\le m\le Cn^{1/4}$ by (1)–(3). For it
$$
\lambda=\Lambda(k,\ell)+O(n^{-7/4}),\qquad
\bar\lambda=2m/n+O(n^{-3/2}). \tag{4}
$$

## 3. The sum and a parity obstruction

Work on an integer interval $[L,N]$ with $L\ge N/2$ and $N$ sufficiently large. For each successful order $n$ select a minimizing balanced member with parameter $m_n$. Necessarily $m_n\equiv n\bmod 2$. Write $g(m)=\min_{k+\ell=m}\Lambda(k,\ell)$ over valid parameters.

For any two successful orders $n,j$ in this interval,
$$
g(m_n)+2m_n/n\le g(m_j)+2m_j/n+\epsilon,\qquad
\epsilon=C N^{-3/2}. \tag{5}
$$
Indeed, choose parameters realizing $g(m_j)$ and split $n-m_j$ as evenly as possible into two parts. Both part sizes are large. This competitor has sum at most the right side with half the error if $C$ is large, by (2) and $g(m_j)=O(N^{-3/4})$. The balanced minimizer at $n$ has sum at least the left side minus the other half, by (4).

Take the smallest odd integer $D>\epsilon N^2$. For successful $x<y$ with $y-x\ge D$, adding (5) in both directions gives
$$
(m_x-m_y)(1/x-1/y)\le\epsilon .
$$
The second factor is strictly greater than $\epsilon$, so $m_x\le m_y$ by integrality.

Now map each successful $x$ to the two integers $x+D(m_x+i)$ for $i=0,1$. These images are disjoint. A collision for $x<y$ would force $y-x$ to be a positive multiple of $D$, so $m_x\le m_y$. The only possibility is $m_x=m_y$, $y-x=D$, contradicting parity. All images lie between $L$ and $N+D(1+\max m_x)$. As $D=O(N^{1/2})$, the interval has at most
$$
 (N-L+1)/2+O(N^{3/4})
$$
successes. The estimate is immediate if there are none. Summing over disjoint dyadic intervals proves the sum assertion.

## 4. A nonvanishing property for the complement

Assume $a=b$ and $m\asymp n^{1/4}$. We prove that for all sufficiently large $n$, a centered eigenfunction $y$ for $\bar\lambda$ has a **nonzero common value on $K'$**. This is what makes an edge insertion strictly improve its quotient.

Let $r=1-\bar\lambda>0$. For every vertex,
$$
 r\bar d_i y_i=\sum_{j\in N_{\bar H}(i)}y_j .
$$
The vertices of $K'$ have the same neighbors. The vertices of $A\setminus\{q\}$ have the same closed neighborhood, so adding $y_i$ to both sides gives the same right side and the same positive coefficient on the left. The same holds for $B$. Write $\alpha,\beta$ for the last two common values.

Suppose $y$ vanishes on $K'$. Its neighborhood equation gives $\sum_{v_i}y+\sum_T y=0$, so the total over all vertices is $\epsilon=y_p$. Put $\sigma=\sum_i y(v_i)$, $\tau=y(v_\ell)$, $K=r(n-3)+1$ and $R=r(b+m-1)+1$. The equations at $p$ and along the path give
$$
 y(v_1)=-r(n-1-k)\epsilon,\qquad
 Ky(v_i)=\epsilon-y(v_{i-1})-y(v_{i+1})
$$
with $v_0=p,v_{\ell+1}=q$. The first coefficient has magnitude at least $K/2$ for large $n$. Inductively $|y(v_{i+1})|\ge(K-2)|y(v_i)|$ for $1\le i\le\ell$, since both $|\epsilon|$ and $|y(v_{i-1})|$ are at most $|y(v_i)|$.

If $y_q=0$, these inequalities force every path value and $\epsilon$ to vanish. The equation $(R-r)y_q=\epsilon-b\beta-\tau$ gives $\beta=0$, then $R\alpha=\epsilon-b\beta$ gives $\alpha=0$, an impossibility. Scale to $y_q=1$. The growth estimate and the last path equation give
$$
\epsilon=O(K^{-2}),\qquad \tau=-1/K+O(K^{-2}),\qquad
\sigma=-1/K+O(K^{-2}).
$$

The remaining equations are
$$
R\alpha=\epsilon-b\beta,\quad R-r=\epsilon-b\beta-\tau,\quad
R\beta=\epsilon-(b-1)\alpha-1,\quad
(b-1)\alpha+1+b\beta+\sigma=0 .
$$
Writing $\rho=R-b$, they imply
$$
\alpha=1-(r-\tau)/R,\qquad \rho\beta=\epsilon+\sigma,\qquad
(1+\rho)\alpha=1+\epsilon+\sigma.
$$
Since $K,R\asymp b$, first $\alpha=1+O(1/b)$, then $\beta=-1+O(1/b)$ from the last equation of the preceding system. Hence $\rho=1/K+O(b^{-2})$ and $\alpha=1-2/K+O(b^{-2})$. Comparison with the first expression for $\alpha$ gives $2R=rK+O(1)$.

But $R=b+O(1/b)$ and $r=(R-1)/(b+m-1)=1-m/b+O(m^2/b^2)$. Substituting into $rK=r^2(2b+m-3)+r$ gives
$$
 rK-2R=-3m-2+O(m^2/b)+O(1/b) .
$$
This is unbounded in magnitude. The contradiction proves the nonvanishing assertion.

## 5. Two one-edge competitors

Suppose a balanced member attains $F_n$ for large $n$. We show
$$
-Cn^{-3/2}\le\bar\lambda-\lambda\le Cn^{-5/4}. \tag{6}
$$

If an edge joins two vertices with the same value in a trial function, adding that edge leaves the energy unchanged. If their common value differs from the old minimizing center, $Q$ strictly increases. Indeed, at the old center the added terms are positive, and at any different center the old terms already exceed the old minimum. In the other direction, deleting an edge cannot increase energy. For a function of range one it decreases $Q$ by at most two, by evaluating at the new minimizing center, still inside the range.

**If $\bar\lambda>\lambda$**, delete an edge within $K'$ from $H$, adding it to $\bar H$. Here $k$ grows without bound by (3), (4) and $m=O(n^{1/4})$. The complement gap strictly decreases by §4. For an eigenfunction of $H$ of range one, the energy is at least $1/(\ell+5)$ by Cauchy–Schwarz on a path between the extrema. Thus $Q=E/\lambda\ge cn^{1/2}$. After deletion the gap is at most $\lambda(1+Cn^{-1/2})\le\lambda+Cn^{-5/4}$. Both graphs remain connected. If the upper bound of (6) failed, both new gaps would be below the old maximum.

**If $\lambda>\bar\lambda$**, add an edge inside $A\setminus\{q\}$ to $H$. A centered eigenfunction is constant on these vertices and constant on $B$ by equality of their respective neighborhoods and $\lambda<1$. If the former value were zero, its eigen-equation would force the value on $B$ to vanish. The equations on $B$, at $q$, then along the path force zero on $q$, all internal vertices and $p$. The remaining clique values are equal by the closed-neighborhood equation, hence zero by the equation at $p$. Thus adding the edge strictly decreases $\lambda$.

The complement has diameter at most three since it contains the complete cut between $O$ and $T$ except one edge. The deleted edge is internal to $T$, so this cut still ensures connectivity. A range-one eigenfunction before deletion has $E\ge1/3$ and $Q\ge cn^{3/4}$. Its new quotient is at most $\bar\lambda+Cn^{-3/2}$. This proves the other side of (6).

## 6. Counting successes for the maximum

By (4) and (6), every successful order satisfies
$$
 |2m/n-\Lambda(k,\ell)|\le Cn^{-5/4}.
$$
For fixed $(k,\ell)$ two such orders $n,n'$ are both comparable to $m^4$, so $2m|1/n-1/n'|\le Cm^{-5}$. Hence $|n-n'|\le Cm^2$ and there are $O(m^2)$ orders for each pair.

Moreover (4), the bounds on $m$ and the upper benchmark in §2 give
$$
(2m/n)^3\Lambda\le F_n^4(1+Cn^{-3/4})\le 54 n^{-3}(1+C/m).
$$
Inserting (3) and expanding gives $4m^3\le27\ell(m-\ell)^2+Cm^2$. Now
$$
4m^3-27\ell(m-\ell)^2=(3\ell-m)^2(4m-3\ell).
$$
The final factor is at least $m$. Thus only $O(\sqrt m)$ choices of $\ell$ work at each $m$. Summing $O(m^{5/2})$ over $m\le CN^{1/4}$ gives $O(N^{7/8})$ as claimed.

## Scope and related work

The benchmark and graph family come from [Sun, Zhang and Das, §4](https://arxiv.org/abs/2612.39064). Scott Schubr’s [third edition](https://doi.org/10.5281/zenodo.25104995) already gives the leading constant for the maximum. His [fourth edition](https://doi.org/10.5281/zenodo.25610893) uses bicliques with possibly unequal sides. The accompanying `construct.out` includes $(k,\ell)=(5,2)$ at order 1000 and $(9,4)$ at order 10000, both with odd $a+b$. We use the parity difference to prove an asymptotic obstruction, and one-edge comparisons for the maximum. No earlier proof of the two counts was located in a bounded search. Priority is unconfirmed.

The theorem concerns the balanced $K_{b,b}$ family in the question. It does not classify the true minimizers, or rule out the enlarged family for the sum. The [verification notes](README.md#verification) separate the formal estimates and optional exact examples from the written spectral argument.
