# A seventh-quarter power bound from the center incidence matrix

Use [BOUND](PROOF.md) and [SPECTRUM](SPECTRUM.md), with $K=d(d-2)$ and $\Delta=4d-3$. For every $d\ge3$ with $\Delta$ nonsquare we have
$$
           b(b-1)\ \ge\ d^2 h,\qquad
 h=\min\{j\in\mathbb N:\ j\equiv d^2\bmod 2,\ j^2\Delta\ge K^2\}.    \tag{1}
$$
A closer look at the diagonal entries gives the stronger asymptotic bound
$$
                 b\ \ge\ \left(\frac{2\sqrt2}{3}-o(1)\right)d^{7/4}. \tag{2}
$$

## An exact sum of squares

Let $G$ be the adjacency matrix from centers to noncenters, and let $R$ be $G^\top G$ with its diagonal set to zero. Two distinct noncenters share at most one center, so $R$ has entries in $\{0,1\}$. Its row sum at $x$ equals $b-1-k_x-q_x$ by (1) of BOUND. Write $u$ for the mean row sum. Thus
$$
 \|R\|_F^2=bu,\qquad
 \sum_{x\in B} k_x^2=b(b-1-u),
$$
using $\sum q_x=\sum k_x(k_x-1)$. In particular the squared Frobenius norm satisfies
$$
               \|dI_b-G^\top G\|_F^2=\|\operatorname{diag}(k_x)-R\|_F^2
                                    =b(b-1).                            \tag{3}
$$
Let $W=\operatorname{im}D$. Its vectors are supported on $B$ and are annihilated by $G$ because $AD=DA$ has zero rows at the centers. Thus the left side of (3) is at least $d^2\dim W$. This exact inequality needs no discriminant hypothesis. In the nonsquare case $\dim W\ge h$ by SPECTRUM, which proves (1).

## The local trace

Let $P$ be the orthogonal projection onto $W$, viewed on $B$ or extended by zero to all vertices as appropriate. Put $T=2A+I$, $p_x=P_{xx}$ and $z_x=(TP)_{xx}/\sqrt\Delta$. Since $T$ preserves $W$ and is symmetric it commutes with $P$. As in SPECTRUM,
$$
                    \sum_{x\in B}z_x=K/\sqrt\Delta.
$$
The identity $T^2=\Delta I+4D+4J$, with $DP=D$ and $JP=0$, gives $(T^2P)_{xx}=\Delta p_x$ since the diagonal of $D$ vanishes. Applying Cauchy–Schwarz to $Pe_x$ and $TPe_x$ gives $|z_x|\le p_x$. On $W^\perp$ every eigenvalue of $T$ is at least $-\sqrt\Delta$, including the positive eigenvalue on the constants. Consequently
$$
          1-\sqrt\Delta z_x=(T(I-P))_{xx}\ge-\sqrt\Delta(1-p_x).
$$
Combining the two estimates shows that
$$
                 z_x\le \min\left\{p_x,\frac{1+1/\sqrt\Delta}{2}\right\}.   \tag{4}
$$

## Three degree ranges

The equation $G^\top GP=0$ gives $RP=-\operatorname{diag}(d-k_x)P$. Since $P$ kills the all-ones vector, the sum and the individual terms obey
$$
 \begin{aligned}
 \sum_{x\in B}(d-k_x)^2p_x&=\|RP\|_F^2\le bu-u^2,\\
                 (d-k_x)^2p_x&\le b-1 .
 \end{aligned}                                                         \tag{5}
$$
For the first inequality, the squared norm contributed to $R$ by the unit constant vector on $B$ is at least $u^2$. For the second, each row norm can only decrease under orthogonal projection.

Fix $0<\varepsilon<1/2$ and put $a=u/b\in[0,1]$. For $k_x\le\varepsilon d$ the sum of $z_x$ over that range is at most $b^2 a(1-a)/((1-\varepsilon)^2d^2)$ by (4)–(5). For $k_x\ge(1-\varepsilon)d$, at most $b^2(1-a)/((1-\varepsilon)^2d^2)$ vertices occur by the sum of $k_x^2$, and each contributes at most $(1+1/\sqrt\Delta)/2$. The middle range contains at most $b^2/(\varepsilon^2d^2)$ vertices, each contributing at most $b/(\varepsilon^2d^2)$ by (5). Adding these three estimates gives
$$
 \frac{Kd^2}{\sqrt\Delta}
   \ \le\ b^2\left\{\frac{9/16+1/(2\sqrt\Delta)}{(1-\varepsilon)^2}
                     +\frac{b}{\varepsilon^4d^2}\right\},                 \tag{6}
$$
because $(a+1/2)(1-a)=9/16-(a-1/4)^2$.

For (2) it suffices to consider graphs with $b\le d^{7/4}$. In (6) take $\varepsilon=d^{-1/20}$ for sufficiently large $d$. The braces tend uniformly to $9/16$, whereas the left side is $(1/2+o(1))d^{7/2}$. This proves (2).
