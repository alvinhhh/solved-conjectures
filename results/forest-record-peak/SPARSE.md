# Subpolynomially many ties

For $n\ge1$ let $R(n,k)$ count rooted forests on $[n]$ having $k$ records. The [strict log-concavity theorem](CONCAVITY.md) permits at most two modes, which must be consecutive.

**Theorem.** For every $\epsilon>0$, the number of orders $n\le X$ with two modes is
$$
                              O_\epsilon(X^\epsilon).
$$
Moreover for each $\epsilon$ one can choose a fixed order $H$ in the [crossing predictor](ALLORDERS.md) so the following rule gives the unique mode with at most $O_\epsilon(X^\epsilon)$ exceptional orders through $X$. For sufficiently large $n$ use the unique large integer $j$ with
$$
                          Q_H(j-1)\le n<Q_H(j).
$$
In particular this bounds ties independently of any choice of modes. It does not show that ties exist or that there are only finitely many.

## A short-interval determinant

Fix a real $\delta>0$. We claim that for $H$ sufficiently large in terms of $\delta$ there are only $O_\delta(K^\delta)$ integer pairs with
$$
                    K\le k\le 2K,\qquad |n-Q_H(k)|< k^{-H}.       \tag{1}
$$
Choose a positive degree $d$. Take the monomials $x^i y^j$ with $i,j\ge0$ and $i+j\le d$, ordered first by total degree and then by increasing $j$. Write
$$
  s=\frac{(d+1)(d+2)}2,\qquad
  b=\sum_{a=0}^d a(a+1)=\frac{d(d+1)(d+2)}3,\qquad
  h=s(s-1)/2 .
$$
Choose $d$ so large that $\delta h>b$, then take $H>b+h$. All degrees and expansion orders are now fixed.

Put $x=k/K$ and
$$
           y=\frac{n-k^2}{K}+2(\log K+\gamma-1)x .
$$
For any $s$ of our points the determinant obtained by evaluating the monomials in the columns and the points in the rows lies in $K^{-b}\mathbb Z$. Indeed, removing the linear shear in $y$ is a triangular change of columns with determinant one. The remaining entries in a column of degree $a$ are integers divided by $K^a$.

For points satisfying (1) we have $y=f_K(x)+O(K^{-H-1})$, where
$$
 f_K(x)= -2x\log x+
           \sum_{j=1}^{H+1}\frac{(Kx)^{1-j}}K p_j(\log K+\log x).
$$
Thus $f_K$ and its derivatives of every fixed order converge uniformly on $[1,2]$ to the corresponding derivatives of $f(x)=-2x\log x$. In particular replacing the $y$ coordinates by $f_K(x)$ changes the determinant by $O_d(K^{-H-1})$ for large $K$, since all entries are bounded.

Suppose $s$ points from (1) lie in one interval of $x$-length at most $K^{-\delta}$. For sufficiently large $K$ they have distinct first coordinates, because the allowed interval of integers $n$ at each $k$ has length less than one. Order them by increasing $x$. After the replacement the determinant has absolute value between
$$
               c_d \prod_{\alpha<\beta}(x_\beta-x_\alpha)
      \quad\text{and}\quad
               C_d \prod_{\alpha<\beta}(x_\beta-x_\alpha)           \tag{2}
$$
with $c_d>0$ independent of $K$.

To prove (2), divide out the product by transforming the rows into successive divided differences at the first one, two, through $s$ nodes. The row using the first $a+1$ nodes is a linear combination of their values with coefficient $1/\prod_{\alpha\le a}(x_{a+1}-x_\alpha)$ on the newest value, by interpolation. Each entry in that row equals the $a$-th derivative of the column function $x^i f_K(x)^j$ at an intermediate point divided by $a!$, by Rolle's theorem applied to the interpolation error. This includes order zero by evaluation. Uniform convergence of all these derivatives and the shrinking length give the derivative matrix of $x^i f(x)^j$ at the first node, up to entrywise $o(1)$ and the fixed row factorials.

The derivative matrix is nonsingular everywhere on $[1,2]$. In fact after changing variable to $v=\log x$ and scaling columns by nonzero constants, its functions become
$$
                     e^{a v}v^j,\qquad 0\le j\le a\le d .
$$
The change of derivatives is triangular and invertible. These $s$ functions solve the same monic linear differential equation of order $s$ given by $\prod_{a=0}^d(\partial_v-a)^{a+1}$. They are linearly independent, since in an identically zero combination division by the largest exponential and passage to $+\infty$ first forces its polynomial to be zero, and one repeats. Vanishing of all derivatives through order $s-1$ at a point would force a combination to vanish identically by the differential equation and analyticity. This proves nonsingularity, uniformly by compactness, and hence (2).

The product in (2) is at most $K^{-\delta h}$ and at least $K^{-h}$ by the spacing of the $k$ coordinates. Consequently, even before replacement the determinant is nonzero and of absolute value strictly below $K^{-b}$ for large $K$. This contradicts its arithmetic spacing. So each of $O(K^\delta)$ intervals contains at most $s-1$ points, proving the claim.

## Returning to the modes

For each fixed $H$, $Q_H(k)\sim k^2$ and $Q_H'(k)\sim 2k$ by its formula, so the proposed rule is defined eventually. If a large row has predicted mode $j$ but does not have $j$ as its unique mode, at least one of the comparisons at $k=j-1,j$ fails the required strict sign. The [all-orders result](ALLORDERS.md) puts the pair $(k,n)$ in (1) on an appropriate dyadic interval. Here $k=O(\sqrt X)$ for $n\le X$. Taking $\delta=2\epsilon$ and summing the geometric sequence of dyadic bounds proves the result. Every tie necessarily contributes an exceptional row.
