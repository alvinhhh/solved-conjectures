# Counting incorrect roundings

Let $j_n$ be any choice of maximizing index in each forest row. As in [the refined estimate](REFINEMENT.md), write
$$
 U(s)=s+\log s+\gamma,\qquad
 V(s)=U(s)+\frac{2-\log s-\gamma-\zeta(2)}{2s}.
$$

**Theorem.** As $X\to\infty$,
$$
 \begin{aligned}
 \#\{n\le X:j_n\ne\lfloor U(\sqrt n)\rfloor\}
 &=\sqrt X\left(\tfrac12\log X+\gamma+\zeta(2)-3\right)+O(X^{1/3}),\\
 \#\{n\le X:j_n\ne\lfloor V(\sqrt n)\rfloor\}&=O(X^{1/3}).
 \end{aligned}
$$
The number of orders through $X$ with a tied peak is also $O(X^{1/3})$. The estimates hold uniformly over the choices. Thus the additional term in $V$ affects infinitely many roundings.

## The orders of the transitions

Put $a(x)=\log x+\gamma-1$ and define
$$
 P(x)=(x-a(x))^2+2a(x),\qquad
 Q(x)=(x-a(x))^2+3a(x)-1+\zeta(2).
$$
For large integers $k$, let $p_k,q_k$ be the first orders where the respective floors of $U,V$ reach at least $k+1$, and $m_k$ the first where $j_n\ge k+1$. These transitions exist. Both predictors are eventually strictly increasing and unbounded, and the modes have the same properties except that they are only nondecreasing, by [the crossing theorem](CROSSING.md). For all three transitions,
$$
 p_k=\lceil P(k)+O(\delta_k)\rceil,\quad
 q_k=\lceil Q(k)+O(\delta_k)\rceil,\quad
 m_k=\lceil Q(k)+O(\delta_k)\rceil,\qquad
 \delta_k=\frac{(1+\log k)^2}{k}.                                  \tag{1}
$$

To check (1), abbreviate $a=a(k)$. For $b=O(1+\log k)$ the positive square root of $(k-a)^2+b$ is
$k-a+b/(2k)+O(\delta_k/k)$. Its logarithm is $\log k-a/k+O(\delta_k/k)$. Therefore
$$
 \begin{aligned}
 U(\sqrt{(k-a)^2+b}) &= k+1+(b-2a)/(2k)+O(\delta_k/k),\\
 V(\sqrt{(k-a)^2+b}) &= k+1+(b-3a+1-\zeta(2))/(2k)+O(\delta_k/k).
 \end{aligned}
$$
As functions of the order, both predictors have derivative asymptotic to $1/(2k)$ uniformly for orders asymptotic to $k^2$. This places the two real crossings within $O(\delta_k)$ of $P(k)$ and $Q(k)$. For $m_k$ the two orders $m_k-1,m_k$ are asymptotic to $k^2$, since $j_n\sim\sqrt n$. The [refinement](REFINEMENT.md) implies
$$
 V(\sqrt{m_k-1})< k+1+O(\delta_k/k),\qquad
 V(\sqrt{m_k})\ge k+1-O(\delta_k/k).
$$
Hence $m_k-1$ lies strictly below $Q(k)+C\delta_k$ and $m_k$ lies above $Q(k)-C\delta_k$ after increasing $C$, as required.

## A discrepancy estimate

For $W=P$ or $Q$, any subinterval of integers $J\subset[K,2K]$, and any arc $I$ of the circle $\mathbb R/\mathbb Z$, we have
$$
 \#\{k\in J: W(k)\bmod1\in I\}=|J|\,|I|+O(K^{2/3}),                 \tag{2}
$$
where $|J|$ is the number of integers and $|I|$ the arc length. We give details to make the dependence on small arcs explicit.

In the sum of $e(hW(k))$, with $e(t)=\exp(2\pi\mathrm i t)$ and $h$ a positive integer, replace the phase by $f(x)=h(W(x)-x^2)$. Its second derivative is
$$
 f''(x)=h\left(-2/x+O((1+\log x)/x^2)\right).
$$
For $1\le h\le K$ and $K$ sufficiently large, $f'$ decreases through a range of length $O(h)$, with $|f''|\asymp h/K$ on $[K,2K+1]$. Put $\sigma=\tfrac14\sqrt{h/K}$. There are $O(h)$ intervals where $f'$ comes within $\sigma$ of an integer, each of length $O(K\sigma/h)$. Discard every index $k$ whose segment $[k,k+1]$ intersects these intervals, costing $O(h+K\sigma)$ terms.

On each of the remaining $O(h)$ blocks, the successive increments $f(k+1)-f(k)$ decrease in a single interval $[r+\sigma,r+1-\sigma]$ for an integer $r$. Telescoping
$$
 e(f(k))=\frac{e(f(k))-e(f(k+1))}{1-e(f(k+1)-f(k))}
$$
bounds the sum on a block by $O(1/\sigma)$. Indeed $(1-e(t))^{-1}=\tfrac12+\tfrac{\mathrm i}2\cot(\pi t)$ has supremum and total variation of this order there. Thus
$$
                 \left|\sum_{k\in J}e(hW(k))\right|\ll\sqrt{hK}.
$$

For completeness, convolve the indicator of the arc enlarged at each end by $\eta=K^{-1/3}$ with the uniform measure on $[-\eta,\eta]$ to obtain a majorant. Shrinking gives a minorant, using the full or empty circle when needed. Their integrals differ from $|I|$ by $O(\eta)$ and their nonzero Fourier coefficients are $O(|h|^{-1}\min(1,1/(\eta |h|)))$, by integrating the two factors. The Fourier series converge absolutely and represent the continuous convolutions. Summing the exponential estimate up to $K$ and the trivial bound beyond $K$ gives total error
$$
 O\left(K\eta+\sqrt K\sum_{h\le K} h^{-1/2}\min(1,1/(\eta h))
            +\frac K\eta\sum_{h>K}h^{-2}\right)=O(K^{2/3}).
$$
This proves (2), for either endpoint convention.

## Summing across the transitions

Over $J$ only $O(K^{2/3})$ values of $W(k)$ lie within $C(1+\log K)^2/K$ of an integer, by (2). Hence removing the perturbations in (1) changes the sum of ceilings by $O(K^{2/3})$, even in absolute differences. Also
$$
 \sum_{k\in J}(\lceil W(k)\rceil-W(k))=|J|/2+O(K^{2/3}),
$$
by integrating (2) over the level sets of $\lceil t\rceil-t$. These estimates sum over dyadic intervals with the same order of error on an initial segment.

Writing $M=\lfloor\sqrt X\rfloor$, this gives
$$
 \sum_{k\le M}|m_k-q_k|=O(M^{2/3}),\qquad
 \sum_{k\le M}(m_k-p_k)
 =\sum_{k\le M}(\log k+\gamma-2+\zeta(2))+O(M^{2/3}).
$$
Finitely many initial transitions may be omitted. The absolute difference of two nonnegative integer sequences at an order is the number of integer levels at which their threshold indicators disagree. For large orders each difference considered here is at most one by the refinement, so it counts a mismatch. Moreover $m_k-p_k$ is eventually positive by (1). Summing first over orders through $X$ thus yields the displayed sums, up to truncating each transition interval at $X$. By (1) only $O(1+\log X)$ levels near $M$ can be affected by replacing the truncation with $k\le M$, each costing $O(1+\log X)$. Finally $\sum_{k\le M}\log k=M\log M-M+O(1+\log M)$ proves the two formulas.

For the tie bound apply the second formula to the smallest and the largest mode. At each tied order at least one differs from the predicted integer.
