# A strictly interior path after power transformation

In [the branch comparison](PROOF.md), scalar normalization alone forces contact with the boundary. Here we allow a change of power before dividing by the mean. This is a different question.

Fix $1<H<2$. On $0<\rho<1$ use
$$
 \alpha(\rho)=1+(H-1)\min\{\rho/(1-\rho),(1-\rho)/\rho\},\qquad
 p(\rho)=\begin{cases}1&\rho\le 1/2,\\ \alpha(\rho)/H&\rho\ge 1/2.\end{cases}
$$
The height is strictly below both sides of the original roof, rises strictly from one to $H$, and falls strictly to one. The powered branch $U_\rho=X_+(\alpha(\rho),\rho)^{p(\rho)}$ has finite mean since $0<p\le1<\alpha$.

In fact $U_\rho/\mathbb E U_\rho$ decreases in convex order. For any two parameters $\rho_1<\rho_2$ write $u_i=p_i/\alpha_i$, $v_i=p_i$ and $w_i=\rho_i p_i$. Then $u_1\ge u_2$, $v_1\ge v_2$, $w_1<w_2$. On the right half $u=1/H$ and $Hw=(H-1)+(2-H)\rho$. All three coordinates are continuous at the join.

The transform of $U_i$ on the imaginary axis is
$$
 \frac{\Gamma(1-u_i s)\Gamma(1+v_i s)}
      {\Gamma(1-w_i s)\Gamma(1+w_i s)} .
$$
The ratio of the first transform to the second is exactly the transform of the independent product
$$
 W= Z_{u_2/u_1}^{u_2}
       (Z'_{v_2/v_1})^{-v_2}
       (Z''_{w_1/w_2}/Z'''_{w_1/w_2})^{w_1}.
$$
The prime marks denote independent copies, with index one interpreted as the constant one. Thus $U_1$ has the law of $U_2 W$ with independent factors. Its mean gives the multiplier normalization, and conditional Jensen proves the comparison. Since $w_1<w_2$, the last factor is nonconstant. It is independent of the others, so the product is also nonconstant. Strict Jensen for $\sqrt{1+x^2}$ separates the two laws even after normalization.

The exponent change on the right is minimal in the following pointwise sense. Keep the stated heights and the midpoint exponent one. For positive exponents and finite nonzero means, any normalized powered comparison with the midpoint as the more variable law requires $p(\rho)\le\alpha(\rho)/H$ at each later interior point. Otherwise the later moment cutoff $\alpha(\rho)/p(\rho)$ is strictly smaller than $H$. A power between them gives a contradiction by the finite tangent truncations of the branch proof. Thus the displayed right exponents are the largest possible, jointly attained. This necessity also applies to any choice of strictly positive affine scales and finite location shifts, with positive-part powers as the test.
