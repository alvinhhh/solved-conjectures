# When sharp power-mean bounds cross

## The conjecture and a counterexample

Zhen-Hang Yang, [*Estimates for Neuman–Sándor mean by power means and their relative errors*](https://files.ele-math.com/articles/jmi-07-65.pdf#page=14), J. Math. Inequal. **7** (2013), 711–726, [doi:10.7153/jmi-07-65](https://doi.org/10.7153/jmi-07-65), Conjecture 1, p. 724.

For distinct positive $a,b$ write
$$
 N(a,b)=\frac{a-b}{2\operatorname{arsinh}((a-b)/(a+b))},\qquad
 A_p(a,b)=\left(\frac{a^p+b^p}{2}\right)^{1/p},\quad
 \beta_p=\sup_{a,b>0,\ a\ne b}\frac{N(a,b)}{A_p(a,b)} .
$$
We use $p>0$. Put $U_p=\beta_p A_p$ and
$$
 p_0=\frac{\log 2}{\log\log(3+2\sqrt 2)}
     =\frac{\log 2}{\log(2\operatorname{arsinh}1)}.
$$
Yang conjectures that for each fixed pair the sharp upper bound $U_p(a,b)$ decreases on $(1,p_0]$. His formula for $\beta_p$ uses the unique root of his (2.8), equivalently the maximizer in his Lemma 5(iii) and Theorem 2. We verify the identification directly below.

**The conjecture is false even for non-strict decrease.** In particular,
$$
             U_{7/6}(64,1)<U_{6/5}(64,1),\qquad
             1<7/6<6/5<p_0<4/3 .
$$
In fact any two distinct orders in the conjectured interval give upper bounds which cross exactly once as the ratio of arguments increases from $1$ to infinity.

**Short disproof using only Yang's sharpness result.** Take $1<p<q\le p_0$, and let $x_p\in(0,1)$ maximize $N(1,x)/A_p(1,x)$. The two ratios cannot be stationary at the same $x$, since
$$
 \frac{d}{dx}\log A_s(1,x)=\frac{x^{s-1}}{1+x^s}
$$
is strictly decreasing in $s$ for $0<x<1$. Consequently
$U_q(1,x_p)>N(1,x_p)=U_p(1,x_p)$. At $x_q$ the reverse strict inequality holds. Since $U_q(1,x)/U_p(1,x)$ is strictly decreasing in $x$, the crossing is unique and $x_p<x_q$.

## The exact replacement, with a self-contained proof

We give the argument for a family that includes the stated problem at $c=1$. For $0<c\le\sqrt3$ let
$$
 N_c(a,b)=\frac{c(a-b)}{2\operatorname{arsinh}(c(a-b)/(a+b))},\quad
 h_c=1+\frac{c^2}3,\quad
 b_c=\frac{\log2}{\log(2\operatorname{arsinh}(c)/c)} .
$$
In this section $\beta_p$ and $U_p$ refer to $N_c$ in place of $N$. Extend the means to equal arguments by continuity. Put $t=\tfrac12|\log(a/b)|>0$ and $u=\tanh t$. Define
$$
 D(z)=\frac{\sqrt{1+z^2}\operatorname{arsinh}(z)/z-1}{z^2},
 \qquad
 P_c(t)=1+\frac{\operatorname{artanh}\big(c^2uD(cu)\big)}{t}.
$$
Then $1<b_c<h_c$. The function $P_c$ is a strictly decreasing bijection from $(0,\infty)$ onto $(1,h_c)$. For every fixed unequal pair, $p\mapsto U_p(a,b)$ is strictly decreasing up to $P_c(t)$ and strictly increasing thereafter on the entire positive axis. At the minimum it is exactly $N_c(a,b)$. In particular, for Yang's interval the claimed decrease holds precisely when $P_1(t)\ge p_0$.

**A single critical point.** By symmetry and homogeneity it suffices to use $(a,b)=(e^t,e^{-t})$. Set
$$
 F_p(t)=\log\frac{N_c}{A_p}
 =\log\frac{c\sinh t}{\operatorname{arsinh}(cu)}
  -\frac{\log\cosh(pt)}p,\qquad
 F_p(0)=0,\quad L_p=F_p(\infty)=\log\frac{c}{2\operatorname{arsinh}c}+\frac{\log2}{p}.
$$
Here and below infinity denotes a one-sided limit. For $v=\tanh((p-1)t)$, the addition formula gives
$$
 \partial_t F_p=(1-u^2)\left(\frac{1}{u(1+uv)}
 -\frac{c}{\sqrt{1+c^2u^2}\operatorname{arsinh}(cu)}\right).
$$
All denominators are positive. Its sign is that of
$$
                     c^2D(cu)-\frac{\tanh((p-1)t)}{\tanh t}.       \tag{1}
$$
Indeed the numerator after clearing the two denominators is $cu^3$ times (1). At $c=1$, $x=e^{-2t}$, Yang's (2.8) becomes
$$
 f_p(x)=-\operatorname{arsinh}u+\frac{u(1+uv)}{\sqrt{1+u^2}},
$$
so the vanishing condition is identical.

Integrating the derivative of $\operatorname{arsinh}$ and rationalizing gives
$$
 D(z)=\int_0^1\frac{1-s^2}
 {\sqrt{1+s^2z^2}\left(\sqrt{1+z^2}+\sqrt{1+s^2z^2}\right)}\,ds.
$$
Thus $D$ is strictly decreasing on $(0,\infty)$ and $0<D(z)<D(0+)=1/3$. For $0<r<1$ the function $\tanh(rt)/\tanh t$ increases strictly from $r$ to $1$, because its logarithmic derivative is
$$
  \frac{2r}{\sinh(2rt)}-\frac{2}{\sinh(2t)}>0
$$
by strict convexity of $\sinh$ on the positive half-line.

It follows that $F_p$ increases strictly for $0<p\le1$ and decreases strictly for $p\ge h_c$. For the second assertion use $c^2/3\le1$ and, when $p-1\ge1$, the ratio in (1) is at least one. For $1<p<h_c$, expression (1) decreases strictly from $c^2/3-(p-1)>0$ to $c^2D(c)-1<0$. Hence $F_p$ has exactly one maximum, at $T_p>0$, and is strictly increasing before it and strictly decreasing after it. The sign change and the strict decrease of (1) in $p$ show that $T_p$ decreases strictly with $p$. Solving (1) for its zero gives the displayed $P_c(t)$, well defined since $0<c^2uD(cu)<u$. For each $t>0$ the sign at $p=1$ is positive and at $p=h_c$ negative, so $P_c$ and $T$ are inverse bijections. The zero is simple because $D$ is differentiable and nonincreasing, while $\tanh((p-1)t)/\tanh t$ has strictly positive derivative in $t$. Thus $T_p$ is differentiable by the implicit function theorem.

Finally $L_1>0>L_{h_c}$ by the two strict monotonicities. Since $L_p$ decreases strictly, its unique zero is $b_c\in(1,h_c)$. This proves the asserted parameter range without a numerical estimate. In particular $N_c$ lies between $A_1$ and $A_{h_c}$, hence is a mean.

**Variation of the bound with the order.** Write $B_p=\log\beta_p$. The preceding analysis gives
$$
 B_p=\begin{cases}
 L_p & 0<p\le1,\\
 F_p(T_p)&1<p<h_c,\\
 0&p\ge h_c .
 \end{cases}
 \qquad
 \inf_{t>0} F_p(t)=\min(0,L_p).
$$
$B_p$ is continuous, for example because $\partial_p F_p(t)=-H_p(t)$, where
$$
 H_p(t)=\frac{pt\tanh(pt)-\log\cosh(pt)}{p^2},
 \quad \partial_t H_p(t)=t\operatorname{sech}^2(pt)>0,\quad
 H_p(0)=0,\quad H_p(\infty)=\frac{\log2}{p^2}.
$$
This bounds the order derivative uniformly in $t$ on compact positive order intervals, a bound inherited by the supremum. In the middle range, differentiation at the maximum cancels the term containing $T'_p$, giving
$$
 \partial_p\log U_p(a,b)=H_p(t)-H_p(T_p).
$$
The same formula holds in the two outer open ranges if $T_p$ is interpreted as $\infty$ on the left and $0$ on the right. Its sign is negative for $p<P_c(t)$ and positive for $p>P_c(t)$ away from the two joins. Continuity completes the proof. At $p=P_c(t)$ the arguments realize the supremum, giving equality.

**Rational witness.** For $(64,1)$, $t=3\log2$ and $\tanh(t/6)=1/3>uD(u)$, hence $P_1(t)<7/6$. Also
$$
 \sinh(8/9)>\frac89+\frac{(8/9)^3}{6}>1,\qquad
 2\cdot8^6<9^6.
$$
Thus $\operatorname{arsinh}1<8/9<2^{-1/6}$ and $p_0>6/5$. This proves both strict inequalities in the counterexample. The same witness works for every $a/b\ge64$ or $b/a\ge64$, with any $7/6\le p<q\le p_0$.

## Uniform optimality despite the failure of pointwise decrease

Among **all positive orders**, $b_c$ uniquely minimizes the worst multiplicative overestimate $\sup_{a\ne b} U_p/N_c$. In particular, the endpoint in Yang's question is optimal in this uniform sense. To see this, the logarithm of that worst factor is
$$
                  W_p=B_p-\min(0,L_p).
$$
For $p<b_c$ this is $B_p$, strictly decreasing by $B'_p=-H_p(T_p)<0$ with the stated outer convention. For $p>b_c$ it is $B_p-L_p$, strictly increasing since $H_p(T_p)<H_p(\infty)$. Continuity handles the joins. Nonpositive orders cannot give any finite uniform upper bound, since $N_c/A_p\to\infty$ as $t\to\infty$ for $p\le0$, taking $A_0=\sqrt{ab}$.

The same order uniquely minimizes the worst absolute relative error among **all scaled powers** $kA_p$, $k>0$. Indeed set $m=\inf N_c/A_p$ and $M=\sup N_c/A_p$ for a fixed positive $p$. The error supremum is $\max(k/m-1,1-k/M)$, uniquely minimized at $k=2mM/(m+M)$, with value $(M/m-1)/(M/m+1)$. Since $M/m=\exp W_p$, the global optimum has $p=b_c$, $m=1$, $M=\beta_{b_c}$. For nonpositive orders the limiting relative error is at least one. No numerical optimization or assumed prior sharpness result enters this proof.

### Reproducible check

The optional [rational check](verify.py) evaluates the original (2.8) at rational endpoints after writing $p=(m+1)/m$, $x=y^m$. The root lies in $(0.6255233,0.6255234)$ in the $y$ coordinate for $m=6$, and in $(0.6448017,0.6448018)$ for $m=5$. For $0<u\le1$ it uses $w=u/(1+\sqrt{1+u^2})$ and
$$
 0<\operatorname{arsinh}u-2\sum_{j=0}^{n-1}\frac{w^{2j+1}}{2j+1}
 <\frac{2w^{2n+1}}{(2n+1)(1-w^2)}.
$$
This follows from $\operatorname{arsinh}u=2\operatorname{artanh}w$ and a geometric tail bound. Raising $U_p(64,1)$ to the power $m+1$ then leaves only rational operations and the separately bracketed $64^p$. With $n=16$ the resulting disjoint rational intervals are
$$
 36.7197<U_{7/6}(64,1)<36.7198<36.8566<U_{6/5}(64,1)<36.8567.
$$
