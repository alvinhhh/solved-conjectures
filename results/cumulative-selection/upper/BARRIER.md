# Why one window cannot give 23/10

**Proposition.** For each size $n$, prescribe any positive lengths $L_t$ before seeing the matrix, allowing dependence on $n$. At step $t$ take the unused row of largest sum on the window of length $L_t$ starting at $t$, with a fractional weight on its last entry if needed. For every such family, regardless of its tie rule, the worst-case ratio is at least
\[
 \frac{r_0^2}{2(r_0-1)}>2.312,
 \quad \log r_0-2+3/r_0-1/r_0^2=0,\quad r_0>2 .
\]
In particular the [23/10 theorem](PROOF.md) improves on the entire class. This is a limitation of these window rules only. It gives no general lower bound for unrestricted incremental selection.

## Instances

Use the model and objective of [Born, Disser, Stahlberg and Thelen, §2](https://arxiv.org/pdf/2612.24552v1#page=4). Zero extension means one may replace $L_t$ by $\min(L_t,n+1-t)$ without changing the maximizing rows. No monotonicity of the lengths or endpoints is assumed.

Fix $n$ and put $N=1+\lfloor n/2\rfloor$. For each $2\le K\le N$ construct a separate matrix with test horizon $k=K-1$. Use $k$ rows worth one through column $k$ and zero afterwards. Their window sum at step $t\le k$ is $\min(L_t,K-t)$.

For each $1\le s\le k$ write $d=K-s$ and choose an integer $a_s$ and height $v_s$ as follows.
\[
 (a_s,v_s)=
 \begin{cases}
 (\lceil L_s\rceil,1),&L_s\le d,\\[2pt]
 (\lfloor L_s\rfloor,d/\lfloor L_s\rfloor),&L_s>d .
 \end{cases}
\]
In the second case $\lfloor L_s\rfloor\ge d\ge1$. Include one row of height $v_s$ through column $s+a_s-1$ and zero afterwards, then multiply that row by $1+(K-s)/K^2$. Pad with zero rows to size $n$.

Before multiplication, the designated row for $s$ has window sum exactly $\min(L_s,K-s)$ at its own step. At every earlier step $t<s$ its window sum is at most $\min(L_t,K-t)$. Indeed $v_s\le1$ and $v_s a_s\le K-s$, so even its entire remaining mass from $t$ on is bounded by
\[
 v_s(a_s+s-t)\le (K-s)+(s-t)=K-t .
\]
The multipliers decrease strictly and exceed one. Greedy therefore takes precisely the designated rows in order, without ties. Rounding the overlong windows down in the construction is what preserves the earlier comparisons even for irregular schedules.

The benchmark taking the first group earns $B_K=K(K-1)/2$. The greedy value $G_K$ through the same horizon satisfies
\[
 G_K=\sum_{t<K}(1+(K-t)/K^2)v_t\min(a_t,K-t)
 \le A_K+2K,\qquad
 A_K=\sum_{t<K}\frac{\min(L_t,K-t)^2}{L_t}.
\]
To check this, write $d=K-t$. Before multiplication, for $L_t\le d$ the contribution $\lceil L_t\rceil$ exceeds $L_t$ by less than one. For $L_t>d$ the contribution $d^2/\lfloor L_t\rfloor$ exceeds $d^2/L_t$ by at most one since $d\le\lfloor L_t\rfloor$. The multipliers add at most $1/K$ times the unperturbed total, itself at most $B_K$.

For example, take $K=513$ and $n=1618$, so no window is clipped through $k=512$ for the three schedules below. With a separate matrix for each schedule the displayed construction gives the following exact integer parts.
\[
\begin{array}{c|rrr}
 L_t/t&2&30/17&54/25\\ \hline
 \lfloor 10^6 B_K/G_K\rfloor&2307624&2318171&2300742
\end{array}
\]
These finite examples already rule out $23/10$ for each indicated rule. The next argument treats arbitrary prescribed schedules.

## Averaging over horizons

For $b>0$ set
\[
 g_b(u)=\frac{\min(b,u-1)^2}{b u^3}\quad (u\ge1),\qquad
 J(b)=\int_1^\infty g_b(u)\,du
 =\frac{\log(1+b)-1+1/(1+b)}{b}.
\]
The integral follows by splitting at $1+b$. Each $g_b$ increases up to $\min(3,1+b)$ and then decreases. Its maximum is at most one by $\min(b,u-1)^2/b\le u-1$, so its total variation is at most two. On the mesh of width $1/t$ the right-endpoint sum, including that mesh factor, differs from the integral by at most $2/t$, by bounding the error on each interval by its variation times the mesh.

Write $J_* = \sup_{b>0} J(b)$. Since the lengths are fixed across all these matrices of size $n$, we may interchange summations to get
\[
 \begin{aligned}
 \sum_{K=2}^N\frac{A_K}{K^3}
 &=\sum_{t=1}^{N-1}\frac1{t^2}\sum_{K=t+1}^{N} g_{L_t/t}(K/t)\\
 &\le\sum_{t=1}^{N-1}\left(\frac{J_*}{t}+\frac2{t^2}\right)
 = J_*\log N+O(1).
 \end{aligned}
\]
The errors are uniform in the prescribed lengths. Hence
\[
 \max_{2\le K\le N}\frac{B_K}{G_K}
 \ge\frac{\sum_{K=2}^N B_K/K^3}{\sum_{K=2}^N G_K/K^3}
 \ge\frac{\tfrac12\log N+O(1)}{J_*\log N+O(1)} .
\]
Taking $n$ to infinity gives a lower bound $1/(2J_*)$ on the worst-case ratio. The matrices for different $K$ need not coincide, since the maximum ranges over instances as well as horizons.

## Constant

With $r=1+b$, the derivative of $J$ has the opposite sign to $D(r)=\log r-2+3/r-1/r^2$. We have $D(1)=0$, $D'(r)=(r-1)(r-2)/r^3$, and $D(r)\to\infty$. Thus the maximum occurs at the unique root $r_0>2$, and substituting the root equation gives $J_*=(r_0-1)/r_0^2$. For a rational check, $D(1581/500)<0$ by bounding $\log r$ from above with
\[
 2\sum_{j=0}^{11}\frac{z^{2j+1}}{2j+1}
 +\frac{2z^{25}}{25(1-z^2)},\qquad z=(r-1)/(r+1).
\]
This follows from the geometric series. Since $r^2/(2(r-1))$ increases for $r>2$, the bound exceeds $2499561/1081000>2.312$.

[Exact checks](barrier_check.py) verify the constant and the forced greedy order on small instances with a range of prescribed lengths.
