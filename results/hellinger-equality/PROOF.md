# Equality for the Hellinger bound on independent binary channels

We answer the equality question in [Ky, §6.2](https://arxiv.org/pdf/2610.10618#page=12) for his Theorems 1.1, 1.2, 4.1 and Proposition 4.2. We also give an explicit stability estimate for unequal binary symmetric channels. The key is to examine equality in Proposition 2.1 alone. The equality proof for that step applies to every balanced Boolean function.

Let $X$ be uniform on $\{-1,1\}^n$. Independently pass its coordinates through arbitrary binary-input channels with measurable outputs $Y_i$. Write $h_i$ for the affinity between the two output laws of channel $i$. Let $S$ be nonempty, $g:\{-1,1\}^n\to[-1,1]$, and assume $g(x^{S})=-g(x)$, where the superscript flips the signs in $S$. With $h_*=\min_{i\in S} h_i$, Ky proves
$$
 Z(g)=\mathbb E\sqrt{1-\mathbb E[g(X)\mid Y]^2}\ \ge\ h_* .
$$
This includes deterministic signs and randomized output with mean $g(x)$ given $X=x$ and fresh independent randomness.

**Equality theorem.** Let $P=\{i:h_i=0\}$. Then equality holds exactly in the following cases.

* If $h_*=1$, every such $g$ works.
* If $0<h_*<1$, for **each** setting of $X_P$, the function of the remaining bits is a signed coordinate $\pm x_i$ with $i\in S$ and $h_i=h_*$. The coordinate and its sign may depend on that setting.
* If $h_*=0$, $g$ is sign-valued and depends only on $X_P$, subject to the stated reversal.

In particular, with strictly interior coordinate affinities, only signed coordinates with minimum affinity in $S$ attain equality. Uninformative or perfectly revealing outputs may still occur with positive probability in an interior channel.

## 1. A rigidity lemma for the Gram step

Suppose $0<h_i<1$ for every $i$. Let $f$ be **any balanced** sign-valued function. Let $N=2^n$, $A=\{f=1\}$ and $B=\{f=-1\}$. The row-affinity matrix is $G(x,x')=\prod_{i:x_i\ne x'_i}h_i$. Write $q_f=2\|G[A,B]\|_*/N$, with $\|\cdot\|_*$ the sum of singular values. We prove
$$
 Z(f)=q_f \quad\Longleftrightarrow\quad f=\pm x_i\text{ for some }i.
$$

Write $t_i=\Pr(X_i=1\mid Y_i)$. These are independent $[0,1]$-valued variables. Given the output the posterior is the product $\mu_t$ with these parameters. This follows directly from the two row densities with respect to their average, so no regularity of the output spaces is needed. Put $p_t=\mu_t(A)$, $z_t=2\sqrt{p_t(1-p_t)}$. When $0<p_t<1$, write $a_t,b_t$ for the restrictions of $\sqrt{\mu_t}$ to $A,B$, respectively, each divided by its Euclidean norm.

Since the prior is uniform, $2G[A,B]/N=\mathbb E[z_t a_t b_t^\top]$, with the integrand zero when $z_t=0$. The singular value decomposition gives one orthogonal matrix $Q$ with
$$
 2(Z(f)-q_f)=\mathbb E[z_t\|a_t-Qb_t\|^2].
 \tag{1}
$$
The integrand is continuous, including at $z_t=0$ where it is bounded by $4z_t$. Consequently equality implies $a_t=Qb_t$ at **every** support point with $0<p_t<1$.

As $h_i=\mathbb E[2\sqrt{t_i(1-t_i)}]$, each marginal support contains an interior point $s_i$ and a distinct point $v_i$, possibly an endpoint. Use only the product grid $\prod_i\{s_i,v_i\}$, all of whose points belong to the joint support. For a signed coordinate, pairing the two classes by flipping that coordinate identifies $a_t$ with $b_t$ whenever defined, giving equality. For the converse assume $f$ is not a signed coordinate.

**All grid points have $0<p_t<1$.** Otherwise fixing some of the endpoint coordinates to the indicated signs makes $f$ constant on a face. Choose such a set of coordinates minimal by inclusion. Its size is at least two, since a constant half cube forces the opposite half to have the opposite sign by balance. Split this minimal set into two nonempty parts. Use one output vector for each part, with those signs fixed and all remaining parameters $s_i$. Each of the two faces meets both classes, while their intersection is a nonempty face in just one class. Thus one of the two inner products $\langle a_t,a_u\rangle,\langle b_t,b_u\rangle$ is positive and the other is zero. This contradicts their equality under $Q$.

**The odds separate.** Put $o_t=p_t/(1-p_t)$. For any two grid points $t,u$, equality of the two normalized inner products gives
$$
 \frac{\sum_{x\in A}\sqrt{\mu_t(x)\mu_u(x)}}
      {\sum_{x\in B}\sqrt{\mu_t(x)\mu_u(x)}}
 =\sqrt{o_t o_u}.
 \tag{2}
$$
The overlap is nonempty since each coordinate has an interior choice and at most one endpoint choice. Equality of the inner products forces both sums to be positive. Interchanging $t_i$ and $u_i$ at any coordinates preserves the summands. Thus the product of odds on one diagonal of each rectangle equals the product on the other. In particular, on all edges going from $s_i$ to $v_i$ in a fixed direction $i$, the ratio $o_1/o_0=k_i^2$ is independent of the other coordinates.

**Only one direction can vary.** On such an edge the normalized geometric mean of the two posteriors is the same product with coordinate $i$ changed to
$$
 m_i=\frac{\sqrt{s_i v_i}}{\sqrt{s_i v_i}+\sqrt{(1-s_i)(1-v_i)}} .
$$
Its probability of $A$ is $p_0+\beta_i(p_1-p_0)$ by affinity in one parameter, where $\beta_i=(m_i-s_i)/(v_i-s_i)$ is fixed. By (2) its odds are $k_i o_0$. Thus if $k_i\ne1$,
$$
 \beta_i=\frac{1+k_i^2 o_0}{(1+k_i)(1+k_i o_0)} .
 \tag{3}
$$
The right side is strictly monotone in $o_0>0$ since the derivative has sign $k_i-1$. Hence $o_0$ is constant on the entire initial face and $o_1$ is constant on the opposite face.

Finally the grid values $p_t$ result from applying the tensor product of the invertible two-by-two matrices with rows $(1-s_i,s_i),(1-v_i,v_i)$ to $\mathbf1_A$. Each matrix fixes the constant vector. All $k_i=1$ would imply a constant indicator, impossible. Otherwise (3) implies $\mathbf1_A$ depends only on one coordinate. This contradicts our assumption, proving the lemma.

## 2. Equality for the channel inequality

For deterministic $f$ with the stated reversal, Ky's Theorem 4.1 gives $Z(f)\ge q_f\ge h_*$. In the interior, equality forces a signed coordinate by the lemma. Reversal puts its index in $S$, and its affinity is exactly $h_i$.

For randomized $g$, draw signs independently on one representative of each reversal pair with expectations given by $g$, and set the opposite signs on the partners. This expresses $g$ as a convex combination of deterministic reversing functions. The function $u\mapsto\sqrt{1-u^2}$ is strictly concave on $[-1,1]$. Equality forces all positive-weight functions to have equality and their posterior means to agree almost surely. These means are continuous in $t$, hence agree on the grid. Tensor invertibility then makes the functions identical.

If $h_*=1$, all reversed bits are independent of their observations. Averaging those bits gives zero posterior mean. If $h_*=0$, equality requires the posterior mean to have absolute value one almost surely. Every coordinate in $P$ is recovered exactly. Fix its signs, and choose an interior support point for every remaining coordinate. By continuity the conditional mean still has absolute value one there. This product posterior has positive mass at every input of the slice, forcing $g$ to be a constant sign on the slice. The converse follows immediately.

In the remaining case $0<h_*<1$, the perfectly observed bits lie outside $S$. Condition on them. Every slice retains reversal and the same lower bound, so equality is necessary on every slice. Within a slice replace each channel of affinity one by a binary symmetric channel with affinity strictly between $h_*$ and one. This reveals more information and can only decrease $Z$, by conditional Jensen. The lower bound is unchanged and all the remaining channels now have interior affinities. The interior result applies and no replacement index can attain the minimum. Conversely the described signed coordinates on each slice give equality by conditioning on the exactly known bits.

## 3. An explicit stability estimate for symmetric noise

Suppose $f$ is deterministic, $f(x^S)=-f(x)$, and the channels are independent binary symmetric channels with correlations $0<\rho_i<1$, so $h_i=\sqrt{1-\rho_i^2}$. Write $r=\max_{i\in S}\rho_i$, $D=\{i\in S:\rho_i=r\}$ and
$$
 \Gamma=r^2-\max\left(\{0\}\cup
 \left\{\prod_{i\in T}\rho_i^2:T\cap S\ne\varnothing,\ T\notin\{\{i\}:i\in D\}\right\}\right)>0 .
$$
For $\delta=Z(f)-h_*$ the following dimension-dependent bound holds:
$$
 \min_{i\in D,\,\sigma=\pm1}\Pr[f(X)\ne \sigma X_i]
 \ \le\ \frac{7}{\Gamma}
 \left(2\delta+\frac{4\sqrt{2\delta}}{h_*^2}
                    \sum_{i=1}^n h_i^{-2}\right).
 \tag{4}
$$
The constants are not intended to be sharp.

Index posteriors by $y$ in the uniform output cube. Set $u_y=\mathbb E[f\mid Y=y]$, $z_y=\sqrt{1-u_y^2}$, $e_y=\|a_y-Qb_y\|$. By (1), $\mathbb E z_y e_y^2\le 2\delta$. For $w$ obtained by flipping output bit $i$, set $U=\langle a_y,a_w\rangle$ and $V=\langle b_y,b_w\rangle$. The geometric mean of the posteriors has mass $h_i$, and after normalization is their average, since only one bit differs. Consequently
$$
 U^2-V^2=-\frac{h_i^2(u_y-u_w)^2(u_y+u_w)}{2z_y^2 z_w^2}.
$$
Indeed $U=h_i(2+u_y+u_w)/(2\sqrt{(1+u_y)(1+u_w)})$, and $V$ has both signs reversed. Using $|U-V|\le e_y+e_w$, $U+V\le2$, and $|u_y+u_w|\le2$ gives
$$
 (u_y^2-u_w^2)^2\le 8h_i^{-2} z_y^2 z_w^2(e_y+e_w).
$$
Cauchy–Schwarz gives $\mathbb E z_y^2 e_y\le\sqrt{2\delta}$. The cube variance bound (each nonconstant squared Fourier coefficient is counted at least once in one quarter the sum of the mean squared edge differences) yields
$$
 \operatorname{Var}(u^2)\le4\sqrt{2\delta}\sum_i h_i^{-2}.
$$

Let $W=\sum_{i\in D}\widehat f(\{i\})^2$. Every nonzero Fourier coefficient has support meeting $S$ in an odd number of positions. Its multiplier under the posterior operator is the product of the corresponding correlations. Parseval therefore gives
$$
 \Gamma(1-W)\le r^2-\mathbb E u^2
 =\mathbb E z^2-h_*^2
 \le 2\delta+\operatorname{Var}(u^2)/h_*^2 .
$$
Here $(\mathbb E z)^2-h_*^2\le 2\delta$, and
$\operatorname{Var}(z)\le\mathbb E(z-\sqrt{\mathbb E z^2})^2
\le\operatorname{Var}(z^2)/h_*^2$ by factoring the difference of squares.

For completeness, take $L=\sum_{i\in D}a_i X_i$ with $a_i=\widehat f(\{i\})$, and $P=L^2-1=P_0+P_2$ split into degrees zero and two. Write $P_2=\sum_{i<j}c_{ij}X_iX_j$. Cauchy–Schwarz gives $\|(LP_2)_1\|_2^2\le2W\|P_2\|_2^2$ by summing the squares of $\sum_{j\ne i}a_j c_{ij}$ with symmetric subscripts. Also $\|(LP_2)_3\|_2^2\le3W\|P_2\|_2^2$ by bounding the square of each three-term coefficient by three times the sum of its squares. Hence $\|LP\|_2\le |P_0|+\sqrt5\|P_2\|_2\le\sqrt6\|P\|_2$. As $f^2=1$,
$$
 \|P\|_2^2=\mathbb E[(L-f)(L+f)P]
 \le \sqrt{1-W}(1+\sqrt6)\|P\|_2 .
$$
Thus $2W(W-\max_i a_i^2)\le 2(W^2-\sum_i a_i^4)=\operatorname{Var}(L^2)\le12(1-W)$. If $W\ge1/2$, the distance $(1-\max_i |a_i|)/2$ is at most $13(1-W)/2$. If $W<1/2$ the bound $7(1-W)$ is immediate. This proves (4).

## Relation to the equal-noise proof

For comparison, signed-coordinate uniqueness in the balanced, homogeneous binary symmetric case can already be deduced from the proof of [*Hellinger contraction with arbitrary Boolean output bias*](https://doi.org/10.83295/6ymg-f42p), dated 24 September 2026. We give the deduction to specify the overlap. Here $s$ is the common affinity, $0<s<1$.

* If $s\ge0.84$, an equality point is an interior minimum of the nonnegative deficit in that paper's Theorem 1.1. Its derivative vanishes, so (4.3) gives $\mathcal E=K$. Proposition 5.1 applies with mean zero.
* For $s\le0.84$, sorting in Lemma 3.2 strictly improves the value if both signs of the section difference occur. Indeed the noise kernel is positive, so the sorted half-difference is strictly greater than the absolute value of the old one, and the symmetric concave pair average is strictly decreasing in the nonnegative displacement. If no such improvement occurs, each sorting is an identity or a flip of that input. Thus it suffices to check increasing functions. With four or more active coordinates, Lemma 3.3 gives a positive section difference in expectation, hence a strictly positive difference at every point after noise. The strict pair estimate (B.2) of Appendix B.1, certified in B.2, makes (3.5) strict there. The Cauchy–Schwarz step in Proposition 3.5 then gives strict (3.10), so the parent value strictly exceeds (3.11). The remaining comparisons in that proof and its dual yield strictness in the balanced bound. In the base cases of Appendix B.5 the only other increasing balanced possibility is majority of three. The numerator there is at least $33/4-s^2/4>8$.

For positive interior binary symmetric correlations one can now reveal the coordinates outside $S$ and raise all correlations on $S$ to $\max_{i\in S}\rho_i$. This improves information without changing the lower bound. Every balanced slice must give equality for the common noise and therefore select a signed coordinate. In passing back to the original observations, strict concavity requires the more informative posterior mean to be determined by those observations. A selected bit cannot have undergone extra noise, and any two exterior slices are possible at every exterior output. Thus they must select the same signed coordinate. This comparison handles the symmetric special case. It does not identify equality at the Gram step for a general balanced function or treat the arbitrary channel laws of §1.
