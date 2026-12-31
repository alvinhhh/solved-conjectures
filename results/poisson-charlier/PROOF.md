# A Poisson–Charlier coefficient can overestimate divergence

For $\lambda>0$ write $Q_\lambda(x)=e^{-\lambda}\lambda^x/x!$ on the nonnegative integers. Use natural logarithms, let $(x)_j$ denote a falling factorial, with $(x)_0=1$, and put

$$
C_k^\lambda(x)=
\frac{\sum_{j=0}^k\binom kj(-\lambda)^{k-j}(x)_j}
{\sqrt{k!\lambda^k}},\qquad
D(P\Vert Q_\lambda)=\sum_{x:P(x)>0} P(x)\log\frac{P(x)}{Q_\lambda(x)}.
$$

Harremoës, Johnson and Kontoyiannis ask in
[Conjecture 17, equation (9)](https://arxiv.org/pdf/1601.04255v1#page=6)
whether $\mathbb E_P C_k^\lambda(X)\le0$ implies

$$
D(P\Vert Q_\lambda)\ \ge\ \tfrac12\big(\mathbb E_P C_k^\lambda(X)\big)^2.
\tag{1}
$$

**No.** At $k=3$, $P=\delta_0$ and $\lambda=4$ give divergence $4$ and coefficient $-64/\sqrt{384}$, so (1) would require $4\ge16/3$. We next give a counterexample in which even the first two Poisson moments agree.

## Matching the mean and variance

For an integer $m\ge1$, assign masses $1/(m+1)$ and $m/(m+1)$ to $0$ and $m+1$. Take $\lambda=m$. Then

$$
\mathbb EX=m,\qquad \mathbb E(X)_2=m^2,\qquad
\mathbb E(X)_3=m^2(m-1).
$$

The variance is $m$ and the expectations of the first two normalized polynomials vanish. For the third,

$$
\mathbb E C_3^m(X)
=\frac{m^2(m-1)-3m^3+3m^3-m^3}{\sqrt{6m^3}}
=-\sqrt{m/6}.
$$

Set $m=96$. The coefficient is $-4$, so (1) demands divergence at least $8$. At zero the log likelihood ratio is $96-\log 97<96$. At $97$ it is

$$
96+\log(96/97)-\log(96^{97}/97!)<7.
$$

Indeed, $e<11/4$ and the integer comparison $11^{89}\cdot97!<4^{89}\cdot96^{97}$ give $e^{89}<96^{97}/97!$. The bound on $e$ follows, for example, by summing the exponential series through $1/3!$ and bounding the rest by $(1/24)/(1-1/5)$. Averaging the two log likelihood ratios gives

$$
D(P\Vert Q_{96})<\frac{96+96\cdot7}{97}=\frac{768}{97}<8.
$$

## No positive uniform coefficient above order two

We now show a stronger fact. For each fixed $k\ge3$ one can match the Poisson mean, keep $\mathbb E C_k^\lambda<0$, and make

$$
\frac{D(P\Vert Q_\lambda)}{(\mathbb E_P C_k^\lambda)^2}
$$

arbitrarily small as $\lambda$ varies. Thus changing $1/2$ to any positive constant depending only on $k$ cannot make (1) true.

For $k=3$ let $m$ tend to infinity in the preceding example. The atom at zero contributes at most $1$ to divergence. Write $N=m+1$. Since $\log$ is increasing,

$$
\log(N!)\le\int_1^N\log t\,dt+\log N=N\log N-N+1+\log N.
$$

At $N$ the log likelihood ratio is at most
$m-N\log m+\log(N!)\le N\log(1+1/m)+\log N\le 2+\log N$.
The numerator is therefore $O(\log m)$ while the squared coefficient is $m/6$.

For $k\ge4$ put $r=k-3$ and $L=k-1=r+2$. We will match the first $r$ factorial moments as $\lambda\downarrow0$. On $\{0,\ldots,r-1,L\}$ set

$$
p_L=\frac{\lambda^r}{(L)_r},\qquad
p_j=\frac{\lambda^j-\sum_{i>j}p_i(i)_j}{j!}
\quad(j=r-1,\ldots,0),
$$

where the sums run over the displayed support. This triangular system gives $\mathbb E(X)_j=\lambda^j$ for $0\le j\le r$, including normalization. Descending induction gives $p_j=\lambda^j/j!+O(\lambda^{j+1})$ for each $j<r$. Thus every displayed mass is positive for all sufficiently small positive $\lambda$.

For $j<r$ we have the more precise comparison $p_j-Q_\lambda(j)=O(\lambda^r)$. To see this, the Poisson tail contributes only

$$
\sum_{i\ge r}Q_\lambda(i)(i)_j
=\lambda^j\sum_{i\ge r-j}Q_\lambda(i)=O(\lambda^r)
$$

to moment $j$. The contribution $p_L(L)_j$ is of the same order. Subtract the two moment systems and descend from $r-1$ to zero, dividing by $j!$ at each step. Since $Q_\lambda(j)\sim\lambda^j/j!$, the log ratio at $j$ is $O(\lambda^{r-j})$. The atom at $L$ has mass $O(\lambda^r)$ and log ratio $O(|\log\lambda|)$. Hence

$$
D(P\Vert Q_\lambda)=O(\lambda^r|\log\lambda|).
$$

In the numerator of the normalized coefficient the term $j=k$ vanishes. At $j=k-1=L$ the factorial moment is $2\lambda^r$, giving the term $-2k\lambda^{r+1}$. The $j=k-2$ term is $O(\lambda^{r+2})$, since only $L$ contributes to that moment. Every term with $j\le r$ is $O(\lambda^k)$ by moment matching. The coefficient is therefore negative for sufficiently small $\lambda$, and

$$
(\mathbb E C_k^\lambda)^2
\sim \frac{4k^2}{k!}\lambda^{2r+2-k}
=\frac{4k^2}{k!}\lambda^{r-1}.
$$

The ratio tends to zero. This varies the Poisson parameter, so it is consistent with the local bound for each fixed parameter and order in [Theorem 18](https://arxiv.org/pdf/1601.04255v1#page=6).
