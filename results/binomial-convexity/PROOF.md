# Strict convexity of binomial divergence to Poisson at fixed mean

For fixed $\lambda>0$, define
$$
F_\lambda(n)=D\!\left(\operatorname{Bin}(n,\lambda/n)\,\middle\|\,\operatorname{Pois}(\lambda)\right)
$$
for positive integers $n\ge\lambda$, with natural logarithms.

**Theorem.** For every admissible integer $n$,
$$
F_\lambda(n)-2F_\lambda(n+1)+F_\lambda(n+2)>0.
$$
Thus the fixed-mean binomial-to-Poisson divergence is strictly convex as a sequence, including the endpoint $n=\lambda$ when the mean is an integer.

This answers the question raised by [Lau, Nair and Ng, §III-B(3), p. 10](https://davidng-dn.github.io/papers/mutual_information_inequality_journal.pdf#page=10)
and repeated in [Lau's thesis, p. 49](https://chandra.ie.cuhk.edu.hk/group/thesis/ken_thesis.pdf#page=62).
The mean stays fixed while the trial count varies. We will use the mean
as an integration variable so that the trial count can be treated as a
real variable in the integrand.

## 1. Derivative in the mean

Fix an integer $n$, and let $0<s<n$. Put
$$
p_k=\binom nk(s/n)^k(1-s/n)^{n-k},\quad q_k=e^{-s}s^k/k!,\quad m_k=(n-k)/(n-s).
$$
For $\ell_k=\log(p_k/q_k)$,
$$
\ell_k=s+\log(n!)-\log((n-k)!)+(n-k)\log(n-s)-n\log n.
$$
For $0\le k<n$, we have the log increment below. The two derivative identities hold on the full range $0\le k\le n$.
$$
\ell_{k+1}-\ell_k=\log m_k,\quad
\partial_s\ell_k=1-m_k,\quad
\partial_s p_k=m_{k-1}p_{k-1}-m_kp_k.
$$
Indeed, differentiating the binomial mass gives
$p_k(k/s-(n-k)/(n-s))$, with $kp_k/s=m_{k-1}p_{k-1}$
for $k>0$. Take the inflow term to be zero at $k=0$.
For $X$ with masses $p_k$, $\mathbb E m_X=1$, so
$\sum p_k\partial_s\ell_k=0$.
Since $m_n=0$, summation by parts gives
$$
\partial_sF_s(n)=\sum_{k=0}^{n-1}m_k p_k(\ell_{k+1}-\ell_k)
=\mathbb E[m_X\log m_X],\qquad 0\log0=0. \tag{1}
$$
This is the finite-binomial instance of [Yu's thinning derivative identity, Lemma 3](https://arxiv.org/html/0810.5203v4).

For $x\ge0,b>0$,
$$
x\log(x/b)-x+b
=\int_0^\infty\frac{e^{-tx}-e^{-tb}+t e^{-tb}(x-b)}{t^2}\,dt. \tag{2}
$$
The numerator is the error above the tangent line to the convex function $x\mapsto e^{-tx}$ at $b$. For $x>0$, the integral has second derivative $\int_0^\infty e^{-tx}\,dt=1/x$, and both its value and first derivative vanish at $x=b$.
Indeed, on a compact interval of positive $x$, cancellation makes the integrand and its first two derivatives bounded at zero, and exponential decay gives uniform integrable bounds at infinity.
As $x\downarrow0$ from below $b$, the integrand increases since its derivative is $(e^{-tb}-e^{-tx})/t\le0$. Monotone convergence gives the endpoint.

Take $Y=n-X$ with mean $b=n-s$. Apply (2) to $Y$, take expectations by Tonelli and divide by $b$. The linear terms have zero expectation, and $Y/b=m_X$. The binomial theorem gives the Laplace transform $f(n)$ below, so (1) becomes
$$
\partial_sF_s(n)=\int_0^\infty g_{s,t}(n)\,\frac{dt}{t^2}, \tag{3}
$$
where
$$
g_{s,t}(n)=\frac{f(n)-h(n)}{n-s},\quad
f(n)=\left(\frac{s}{n}+\left(1-\frac{s}{n}\right)e^{-t}\right)^n,
\quad h(n)=e^{-(n-s)t}. \tag{4}
$$
The numerator $f(n)-h(n)$ is nonnegative by Jensen's inequality.
The expression for $\ell_k$ extends to $s=0$, where $\ell_0=0$ and $p_0=1$. Hence $F_s(n)\to0$ as $s\downarrow0$.
Integrating (3) on compact subintervals and passing to the limit gives, first for $\lambda<n$,
$$
F_\lambda(n)=\int_0^\lambda\int_0^\infty g_{s,t}(n)\,\frac{dt}{t^2}\,ds. \tag{5}
$$
When $\lambda=n$, first integrate to $r<n$ and let $r\uparrow n$. The finite KL sum converges to $D(\delta_n\|\operatorname{Pois}(n))<\infty$, by continuity of $x\log x$ at zero and positivity of the limiting Poisson masses. The integrand in (3) is nonnegative. Monotone convergence proves (5) at that boundary as well.

## 2. Scalar lemma

**Lemma.** For fixed $s,t>0$, the smooth formula (4) satisfies
$$
g_{s,t}''(n)>0\qquad(n\ge1,\ n>s).
$$

**Proof.** Set
$$
b=n-s,\ p=s/n,\ u=p(e^t-1),\ w=u/(1+u),\quad
L=\log(1+u)-w,\ c=t-L.
$$
Here $0<p<1$, $u,w,L>0$, and $\log(1+u)<t$, so $c>w>0$. Since
$$
f(n)=e^{-nt}(1+u)^n,
\qquad (\log f)'=-c,\qquad (\log f)''=-w^2/n,
$$
putting
$$
x=bt,\ y=bc,\ \delta=x-y=bL,\ E=b^2w^2/n,\quad
K=n\log(1+u)-st,\qquad P(z)=z^2+2z+2
$$
gives the exact second derivative
$$
b^3g_{s,t}''(n)=f(n)\bigl(P(y)-E\bigr)-h(n)P(x),\qquad f(n)/h(n)=e^K. \tag{6}
$$
Because $c>w$ and $n\ge1$,
$$
0<E\le y^2,\qquad A:=P(y)-E\ge2. \tag{7}
$$
Let $v=bw/s>0$. Direct substitution yields
$$
t-\log(1+u)=\log(1+v),\quad
K-\delta=s\bigl(v-\log(1+v)\bigr),\quad E=np^2v^2,
\quad p(1+v)=\frac{p+u}{1+u}<1.
$$
Now
$$
v-\log(1+v)=\int_0^v\frac z{1+z}\,dz\ge\frac{v^2}{2(1+v)},
$$
so
$$
K-\delta\ge\frac{E}{2p(1+v)}>E/2. \tag{8}
$$
By (7),
$$
\log\frac{P(y)}A=\log(1+E/A)\le E/A\le E/2<K-\delta.
$$
Consequently $e^{K-\delta}A>P(y)$. Also $P'(z)\le P(z)$ for $z\ge0$, whence
$$
P(x)=P(y+\delta)\le e^\delta P(y)<e^K A.
$$
Equation (6) now proves the strict inequality. This uses only $n\ge1$ and $n>s>0$. $\square$

## 3. Integration

For every $0<s<\lambda$, $t>0$, and integer $n\ge\max\{1,\lambda\}$, the whole interval $[n,n+2]$ satisfies the scalar lemma's hypotheses. Thus
$$
g_{s,t}(n)-2g_{s,t}(n+1)+g_{s,t}(n+2)>0.
$$
All three integrals (5) are finite. Finite linearity of integration identifies their signed combination with the integral of this strictly positive quantity against $ds\,dt/t^2$. This measure is nonzero, giving mass $\lambda/4$ to $(0,\lambda/2)\times(1,2)$. Thus the integral is strictly positive.

Formula (5) also gives a finite strictly convex interpolation for real $n>\max\{1,\lambda\}$.
Indeed, the weighted arithmetic-geometric mean inequality gives $f(n)\ge h(n)$ even for such real $n$. At $t=0$ both functions equal one and have $t$-derivative $-(n-s)$. Their continuous second $t$-derivatives are bounded for $s\in[0,\lambda]$ and $0\le t\le1$, so $f(n)-h(n)=O(t^2)$ uniformly there. For $t\ge1$ the difference is at most one, and throughout, $n-s\ge n-\lambda>0$. Convexity follows by integrating the scalar convexity inequality, without differentiating under the double integral.
