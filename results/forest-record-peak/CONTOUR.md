# An analytic comparison with exponentially small error

For a large real parameter $\lambda$, put $H=\lambda^6$. There is a function $b_\lambda$ holomorphic on $|v-\lambda|<\lambda/2$, real for real $v$, satisfying
$$
 b_\lambda(v)=-2v+2-2\gamma+O(e^{-\lambda/4})                         \tag{1}
$$
uniformly on this disk. For positive integers $k$ with $|\log k-\lambda|\le\lambda/4$, put
$$
 T_\lambda(k)=k^2+k b_\lambda(\log k).
$$
For every integer $n\ge k+1$ such that $|n-T_\lambda(k)|\ge e^{-H/3}$, the difference $R(n,k+1)-R(n,k)$ has the strict sign of $n-T_\lambda(k)$. In particular the possible ties are confined to an exponentially thin neighborhood of an analytic curve. We will use the size of the complex disk in [counting the exceptional pairs](FEWTIES.md).

## Coefficient formula

Use the notation of [the fixed-order calculation](ALLORDERS.md). For integer $k$ and $n=k^2+k\alpha$ the [comparison test](CROSSING.md) takes the form
$$
 \frac{F(n,k)}k=\alpha-1+\frac{[x^k]CWY}{[x^k]CW},
$$
where
$$
 \begin{aligned}
 L&=-\log(1-x),\qquad D=L/x-1,\qquad
 C=\frac{e}{1-x}\exp\left(-\frac{(1-x)L}{x}\right),\\
 W&=\exp\left(D+(n-k-2)\log(1-D/n)\right),\\
 Y&=(1-1/k)D+(1+1/k)L-DL/k.
 \end{aligned}
$$
Here the quotient at $x=0$ is removable. The function $F$ has the same sign as the count difference, including equalities.

## A finite contour

Now allow $v$ to vary in the disk in (1), write $k=e^v$, $n=k^2+k\alpha$ and allow complex $|\alpha|\le40\lambda$. Use the path $\mathcal H_H$ from $-H$ to $-1$ on the lower lip of the negative real axis, then around the unit circle with argument increasing from $-\pi$ to $\pi$, then from $-1$ back to $-H$ on the upper lip. On this path set
$$
 x=1-t/k,\qquad L=v-\operatorname{Log}t
$$
with $\operatorname{Log}$ on the indicated branch. In particular $L$ continues with $v$ even when $\Im v$ changes by a multiple of $2\pi$. For $B=1,Y$ define
$$
 I_B(v,\alpha)=\frac{e}{2\pi i}\int_{\mathcal H_H}
 (1-t/k)^{-k-1}\exp\left(-\frac{tL}{k(1-t/k)}\right) WB\,\frac{dt}{t}.
                                                                    \tag{2}
$$
Both $\log(1-D/n)$ and the logarithm for the complex power of $1-t/k$ use the Taylor expansion about one. The expansions converge uniformly since $|k|\ge e^{\lambda/2}$, $|D|=O(\lambda)$, $|t|\le H$ and $|n|\ge |k|^2/2$. Thus (2) is holomorphic in both parameters on the indicated open domains.

When $v=\log k$ for a positive integer $k$, deform Cauchy's coefficient contour to the circle $|x|=1+H/k$ slit along $[1,1+H/k]$ with a disk of radius $1/k$ removed around one. Everywhere in the deformed region $|L|=O(\lambda)$ and $D=O(\lambda)$, using removability at zero. Thus $W$ is analytic there and $\log W=O(\lambda/k)$ by cancellation of the term $D$ against the first term in the logarithm. The integral on the two sides of the slit and around the small circle is (2). Indeed $dx/(1-x)=-dt/t$ and the path in $t$ before absorbing the minus sign has the opposite orientation. On the outer circle, $|CWB|\le e^{O(\lambda)}$ and $|x^{-k-1}|=\exp(-H+o(1))$. Consequently
$$
             [x^k]CWB=I_B(v,\alpha)+O(e^{-H/2}).                    \tag{3}
$$

## Uniform leading term

On the entire parameter disk, the integrand factors satisfy
$$
 \begin{aligned}
 (1-t/k)^{-k-1}&=e^t(1+O(H^2 e^{-\lambda/2})),\\
 \exp\left(-\frac{tL}{k(1-t/k)}\right)&=1+O(H\lambda e^{-\lambda/2}),\\
 W&=1+O(\lambda e^{-\lambda/2}),\\
 Y&=2v-2\operatorname{Log}t-1+O((\lambda H+\lambda^2)e^{-\lambda/2}).
 \end{aligned}
$$
These follow from the Taylor expansions above and $D=L-1+O(H\lambda/|k|)$. The integral of $e^t\,dt/t$ is $2\pi i$, since the straight portions cancel. Its absolute integral, even with any fixed power of $\operatorname{Log}t$, is bounded independently of $H$. Let
$$
 \kappa=\frac{1}{2\pi i}\int_{\mathcal H_\infty}
                          e^t\operatorname{Log}t\,\frac{dt}{t}.
$$
The two tails beyond $H$ contribute $O(e^{-H/2})$. We obtain $I_1=e+O(e^{-\lambda/3})$ and
$$
 A(v,\alpha):=\alpha-1+\frac{I_Y}{I_1}
       =\alpha+2v-2-2\kappa+O(e^{-\lambda/4}).                       \tag{4}
$$
Taking $\lambda=v=\log k$ for integers $k\to\infty$ and $n=k^2$, equations (3) and (4) here and equation (4) of [the fixed-order calculation](ALLORDERS.md) give $\kappa=-\gamma$.

## The root

By Rouché's theorem applied on the circle of radius one about $-2v+2-2\gamma$ in the $\alpha$ plane, $A$ has a unique simple zero inside that circle. This defines $b_\lambda(v)$. The implicit function theorem and uniqueness give holomorphy, and (4) gives (1). Conjugating the path in (2) shows that the root is real for real $v$. Cauchy's estimate in $\alpha$ gives $\partial_\alpha A=1+O(e^{-\lambda/4})$ on $|\alpha|\le20\lambda$.

For real $v=\log k$ in the theorem and real $|\alpha|\le20\lambda$, the mean value theorem and (3) now give
$$
 F(n,k)=(1+O(e^{-\lambda/4}))(n-T_\lambda(k))
                   +O(k\lambda e^{-H/2})
$$
at the integer comparisons. This proves the sign assertion in the window. There are integers in the window on both sides of the root farther than one from it, so [single crossing](CROSSING.md) gives the assertion outside it as well.
