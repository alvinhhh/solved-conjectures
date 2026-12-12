# A symmetric averaging matrix for normalized concave images

[Question and sources](README.md) · [Secant estimates](../../lean/EntropyKernel.lean) · [Matrix construction](../../lean/EntropyMatrix.lean) · [Final inequalities](../../lean/EntropyAnswer.lean)

## Theorem

Let $p_1,\ldots,p_n$ be nonnegative numbers with $\sum_i p_i=1$. Let $f:[0,1]\to\mathbb R$ be concave, with $f(0),f(1)\ge0$. Assume $C=\sum_i f(p_i)>0$. There is a **symmetric doubly stochastic matrix** $D$ with
$$
(Dp)_i=\frac{f(p_i)}{C}.
$$
Consequently for every convex $g:[0,1]\to\mathbb R$,
$$
\sum_i g\left(\frac{f(p_i)}{C}\right)\le\sum_i g(p_i).
$$
This proves majorization without any ordering assumption on the numbers $f(p_i)$. Concavity above the endpoint chord gives $f\ge0$, so the normalized entries are indeed a probability vector.

## The secant intercept

The idea is to distribute the change in coordinate $i$ among pairs of coordinates. Since $\sum_j p_j=1$,
$$
f(p_i)-Cp_i=\sum_j\bigl(p_j f(p_i)-p_i f(p_j)\bigr).
$$
For unequal $x,y$, the intercept at zero of the secant through $(x,f(x))$ and $(y,f(y))$ is
$$
w(x,y)=\frac{y f(x)-x f(y)}{y-x}.
$$
Put $w(x,x)=0$. Then $w$ is symmetric and, even for equal coordinates,
$$
w(x,y)(y-x)=y f(x)-x f(y). \tag{1}
$$

If $0\le x<y\le1$, concavity gives
$$
y f(x)\ge x f(y)+(y-x) f(0).
$$
Thus $w(x,y)\ge0$ by the assumption on $f(0)$. Symmetry covers the opposite ordering.

The remaining issue is whether the proposed off-diagonal entries $w(p_i,p_j)/C$ leave enough mass for a nonnegative diagonal. We prove the stronger bound
$$
\sum_{j\ne i}w(p_i,p_j)\le C-f(1). \tag{2}
$$

Fix $x=p_i<1$ and let $r=(f(1)-f(x))/(1-x)$. For $y\ne x$ the secant slope from $x$ to $y$ is at least $r$. For $y>x$ this follows by comparing the chords from $x$ to $y$ and $1$. For $y<x$ it follows by comparing the adjacent intervals $[y,x]$ and $[x,1]$. Hence
$$
w(x,y)=f(y)-y\frac{f(y)-f(x)}{y-x}\le f(y)-yr .
$$
For $y=x$ the right side is $(f(x)-xf(1))/(1-x)\ge f(0)\ge0$, so the bound still holds. Summing over $j\ne i$ gives
$$
\sum_{j\ne i}w(x,p_j)\le C-f(x)-r(1-x)=C-f(1).
$$
Here the sum of the other probabilities is precisely the distance $1-x$ to the right endpoint. If $p_i=1$, all other coordinates vanish, and both sides of (2) are $(n-1)f(0)$.

## The matrix and Jensen's inequality

Set
$$
D_{ij}=
\begin{cases}
w(p_i,p_j)/C & i\ne j,\\
1-\dfrac1C\displaystyle\sum_{k\ne i}w(p_i,p_k)&i=j .
\end{cases}
$$
By (2), $D_{ii}\ge f(1)/C\ge0$. All other entries are nonnegative. Every row sums to one, and symmetry gives the same for every column. Equation (1) proves
$$
(Dp)_i=p_i+\frac{1}{C}\sum_{j\ne i}w(p_i,p_j)(p_j-p_i)
=p_i+\frac{f(p_i)-Cp_i}{C}=\frac{f(p_i)}{C}.
$$
Applying Jensen's inequality to each row and then using the column sums yields
$$
\sum_i g((Dp)_i)\le\sum_i\sum_jD_{ij}g(p_j)=\sum_j g(p_j).
$$

## Entropy

Take $f(x)=-x\log x$ for $x>0$ and $f(0)=0$. This is concave on $[0,1]$ and zero at each endpoint. Its normalizing sum is the entropy $H(p)$. Thus the theorem applies whenever $H(p)>0$, including repeated and zero coordinates. In this case, for distinct positive coordinates the off-diagonal entries take the form
$$
D_{ij}=\frac{p_i p_j}{H(p)}\frac{\log p_j-\log p_i}{p_j-p_i}.
$$
A zero or equal-coordinate pair has entry zero by the original formula and convention. No limit of a divided difference is required.
