# A sign change in the real continuation of committee coverage

[Burns, equation (60)](https://arxiv.org/pdf/1908.04810v1#page=27) gives the probability that $n$ independent uniform $k$-subsets of $[m]$ cover an independent query of the same size. Consider the real interpolation
$$
p_{m,k}(r)=\sum_{i=0}^k(-1)^i\binom ki
   \left(\frac{\binom{m-i}k}{\binom mk}\right)^r,\qquad r\ge1,
$$
with $0^r=0$. The [discussion of efficiency and Corollary 27](https://arxiv.org/pdf/1908.04810v1#page=34) makes a continuous relaxation worth examining. The model of an actual number of insertions has integer loads. The result below concerns the displayed extension only.

**Proposition.** At $m=64$, $k=62$ the function $-r\log(p_{m,k}(r))/m$ is unbounded above even for $1\le r\le65/64$ with $0<p_{m,k}(r)<1$. Thus maximizing this real continuation over unrestricted committee sizes cannot give the finite middle value in [equation (75)](https://arxiv.org/pdf/1908.04810v1#page=37). The adjacent comparisons in the first clause only involve $k\le m/2$ and are outside this example.

**Proof.** For $k=m-2$ only three terms survive. At $m=64$ they give
$$
p(r)=1-62\,(1/32)^r+1891\,(1/2016)^r,\qquad p(1)=1/2016.
$$
The integer inequalities
$$
32\cdot947^{64}<1000^{64}<2016\cdot888^{64}
$$
give $32^{-1/64}>947/1000$ and $2016^{-1/64}<888/1000$. Consequently
$$
p(65/64)<1-\frac{62\cdot947}{32000}+
            \frac{1891\cdot888}{2016000}=-\frac{629}{336000}.
$$
By continuity, $p$ takes every value $e^{-T}/2016$ for $T>0$ in this interval. At each corresponding load the efficiency is at least $(T+\log2016)/64$ in natural units. Division by $\log 2$ converts it to bits. $\square$

The same failure occurs for every sufficiently large $m$. Write $A=2(m-2)/m$ and $D=(m-2)(m-3)/(m(m-1))$. For $s\ge0$,
$$
p_{m,m-2}(1+s)=1-A(2/m)^s+D(2/[m(m-1)])^s.
$$
At $s=0$ the value is $2/[m(m-1)]$. The derivative there is
$$
(A-2D)\log(m/2)-D\log(2(1-1/m))\longrightarrow-\log 2
$$
because $A-2D=4(m-2)/[m(m-1)]$. The second derivative is uniformly $O((\log m)^2)$ for $s\ge0$. Taylor's theorem gives $m\,p_{m,m-2}(1+1/m)\to-\log 2$. This asymptotic argument requires no numerical search.

The positive real interpolation on $1\le k\le m/2$ requires a separate argument. There is no contradiction with the integer experiment, for which all probabilities are positive.
