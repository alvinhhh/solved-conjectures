# A joint limit for adjacent comparisons

Use the notation and bijections of [the exact enumeration](PROOF.md). For a uniformly chosen frustrated parking function of length $n$, put $c_n=(n-1)/2$ and $s_n=\sqrt{(n+1)/12}$. Then
\[
 \left(\frac{A-c_n}{s_n},\frac{D-c_n}{s_n},P\right)
 \ \xrightarrow{\ d\ }\ (Z,-Z,Q),
\]
where $Z$ is standard normal and $Q$ is Poisson of mean one, independently of $Z$. The centering and scaling here are from ordinary permutation ascents. The [exact parking means](MEANS.md) differ from the centering by only $O(\log(n+1))$, so one may center the first two coordinates at $\mathbb E A$ and $\mathbb E D$, respectively, keeping $P$ uncentered.

## 1. Marking plateaus

Write $L_m$ for the position of the last opener in a uniform perfect matching on $2m$ ordered vertices. For fixed $k\ge0$ and $m=n-k\ge1$, the marked-pair deletion in the exact proof gives
\[
 \mathbb E\binom Pk
 =\frac{1}{k!}\,\mathbb E\prod_{q=1}^{k}
 \frac{L_m+q-1}{2m+2q-1}\le \frac1{k!}.
\]
For $k\ge n$ the moment is zero. If the last $s$ vertices are all closers, no two are paired together. Exposing their partners successively, for $1\le s\le m$,
\[
 \Pr(2m-L_m\ge s)
 =\prod_{i=0}^{s-1}\left(1-\frac{s-1-i}{2m-2i-1}\right)
 \le \exp[-s(s-1)/(4m)].
\]
Thus $L_m/(2m)\to1$ in probability, and the bounded product gives $\mathbb E\binom Pk\to1/k!$. All fixed moments of $P$ stay bounded, since powers are fixed linear combinations of falling factorials. In particular the limit for $P$ is Poisson(1), by expanding its characteristic function in binomial moments. We will use the same expansion jointly below.

## 2. Comparing to independent continuous ranks

Conditioned on the path $H=(h_1,\ldots,h_n)$, the ranks are independent uniforms on $[h_i]$. Take independent continuous uniforms $V_i$ on $(0,1)$ independently of $H$, and use $r_i=\lceil h_iV_i\rceil$. Write $B=\sum_{i<n}\mathbf1_{\{V_i<V_{i+1}\}}$. Disagreement between $r_i<r_{i+1}$ and $V_i<V_{i+1}$ requires
\[
 |V_i-V_{i+1}|\le (1+|h_{i+1}-h_i|)/h_i
\]
by comparing the two rounded quantities. Put $R(H)=\sum_i 1/h_i$. For each fall $h\to t<h$, $(h-t)/h\le\sum_{l=t}^{h-1}1/l$. Every downward crossing of level $l$ to its lower side (from above $l$ to at most $l$) can be matched to a distinct earlier rise $l\to l+1$, since $h_1=1$ and rises have size one. The total contributions from all falls and all rises to $\sum_{i<n}|h_{i+1}-h_i|/h_i$ are consequently at most $2R(H)$. As $\Pr(|V_i-V_{i+1}|\le\delta)\le2\delta$, we have
\[
 \mathbb E[|A-B|\mid H]\le 6R(H).
\]

**Height bound.** We claim $\mathbb E R(H)=O(\log(n+1))$. Use the uniform perfect matching of the exact proof. For fixed path, an opener at position $j$ has probability $1/h_i$ of choosing the rightmost available closer when it is the $i$th opener and mates are chosen in reverse opener order. Indeed, all mate choices are uniform conditional on the later ones. This happens exactly when an edge $(j,t)$, $j<t$, has no earlier opener with a later closer. If a later available closer were skipped, it would have to be used by an earlier opener.

A specified edge $(j,t)$ occurs with probability $1/(2n-1)$. Condition on it. For the edge to qualify there must be no edge from the $a=j-1$ vertices before $j$ to the $b=2n-t$ vertices after $t$. Repeatedly choose an unmatched vertex of the first set and expose its mate. This takes at least $\lceil a/2\rceil$ exposures. Until the first failure all $b$ vertices of the second set remain untouched, so each conditional chance to avoid them is at most $1-b/(2n)$. Thus the probability of the required avoidance is at most $\exp[-ab/(4n)]$. For $j=1$ the sum over $t$ contributes one. For each $j>1$ the sum over $t$ contributes at most
\[
 \frac{1}{2n-1}\sum_{b\ge0}e^{-(j-1)b/(4n)}
 \le \frac{1+4n/(j-1)}{2n-1},
\]
by the integral bound for a decreasing function. Summing proves the claim.

Consequently $(A-B)/s_n\to0$ in $L^1$. For completeness, $B$ has mean $c_n$ and variance $s_n^2$ for $n\ge2$. Its indicators have variance $1/4$, neighboring covariance $1/6-1/4=-1/12$, and collections separated by a gap are independent. The normal limit follows by grouping the centered indicators into blocks of $\lfloor n^{1/4}\rfloor$ consecutive terms, omitting one term between blocks and allowing a shorter last block. The omitted sum has variance $O(n^{3/4})$, and the retained block sums are independent, with total variance asymptotic to $s_n^2$ by the triangle inequality in $L^2$. Their individual absolute values are $o(s_n)$, so Lindeberg's condition holds. This proves $(B-c_n)/s_n\Rightarrow Z$.

## 3. Asymptotic independence

Fix $k\ge0$. Given $H$, a set $S$ of $k$ positions in $[n-1]$ can all be plateaus only if $h_{i+1}\le h_i$ for each $i\in S$. Other positions are unrestricted. For such an $S$ the event has probability $w_S=\prod_{i\in S}1/h_i$. To see this, sample ranks from right to left. At each marked $i$, the prescribed value $r_{i+1}$ is admissible and has conditional probability $1/h_i$ irrespective of later choices. Equivalently, the conditional law given those plateaus is generated by retaining all unmarked independent ranks and copying $r_{i+1}$ at every marked index in reverse order. This works for consecutive marked positions too. For other sets take $w_S=0$.

Let $W_k(H)=\sum_{|S|=k}w_S=\mathbb E[\binom Pk\mid H]$. Then $\mathbb E W_k^2$ is uniformly bounded by conditional Jensen and the moment bounds in Section 1. For a feasible $S$, take fresh independent uniforms, form $B$ from them before any copying, and use the same uniforms to generate the ranks before imposing the marked equalities. Changing $k$ ranks affects at most $2k$ ascent indicators. Hence, for fixed real $\theta$, the difference between the conditional characteristic function of $(A-c_n)/s_n$ given $H$ and the marked events, and the unconditional characteristic function $\phi_n(\theta)$ of $(B-c_n)/s_n$, has absolute value at most
\[
 e_n(H)=\min\left\{2,\ \frac{|\theta|}{s_n}(2k+6R(H))\right\}.
\]
This uses that the comparison variable $B$ is constructed from independent uniforms under the conditional sampling procedure. The height bound and the cap at two give $\mathbb E e_n^2\le 2\mathbb E e_n\le 2|\theta|(2k+6\mathbb E R)/s_n\to0$. Summing over $S$ and applying Cauchy–Schwarz gives
\[
 \left|\mathbb E\left[e^{i\theta(A-c_n)/s_n}\binom Pk\right]
 -\phi_n(\theta)\,\mathbb E\binom Pk\right|
 \le \mathbb E[W_ke_n]\to0.
\]
The mixed moment on the left therefore tends to $e^{-\theta^2/2}/k!$. Expand $e^{ivP}$ in powers of $e^{iv}-1$. The $k$th expected term has modulus at most $2^k/k!$ uniformly in $n$, so the joint characteristic function tends to $e^{-\theta^2/2}\exp(e^{iv}-1)$. This proves the asserted independence. Finally $D=n-1-A-P$ and $P/s_n\to0$ in probability, proving the three-variable limit. $\square$

**Related work.** The Poisson law for *all* short chords in a uniform linear matching is classical. See [Donovan Young, *Linear k-Chord Diagrams*](https://arxiv.org/abs/2004.06921). Here the final opener is excluded and the proof treats dependence on neighboring preference comparisons.
