# A sign correction and a replacement at slope 12

[The main theorem](PROOF.md) · [Lean sign proof](../../lean/DirectionComparison.lean) · [Replacement](../../lean/DirectionTwelve.lean) · [Rational check](verify.py)

[Example 2.3 of Wang and Cheng (2021), p. 5](https://www.columbia.edu/~bc2159/LRO2.pdf#page=5) reports a negative determinant at $t=1.2$ for rates $(1,2)$ and $(1.1,3.2)$. For the printed rates the determinant is positive at **every** positive time. The universal claim at slope 12 does fail, as a different pair shows below.

## The printed pair

For rates $(a,b)$ the density is
$$
 f_{a,b}(t)=a e^{-at}+b e^{-bt}-(a+b)e^{-(a+b)t}.
$$
Write $f=f_{1,2}$, $g=f_{11/10,32/10}$ and $D=f'g-fg'$. Since $g>0$, the sign of $D$ is the sign of the derivative of $f/g$.

Put $z=e^{t/10}>1$. Multiplying out gives
$$
\begin{aligned}
 1000 z^{73}D={}&110z^{52}-1980z^{42}+6270z^{32}+7040z^{31}\\
 &+7680z^{21}-14190z^{20}-1920z^{11}-19780z^{10}+16770=:P(z).
\end{aligned}
$$
The coefficients of $P$ have mixed signs. Multiply by $z^{62}$ and expand in $z-1$. If $P(z)=\sum_j a_j z^j$, the coefficient at degree $k$ becomes
$$
 b_k=\sum_j a_j\binom{62+j}{k}.
$$
Direct integer arithmetic gives $b_0=b_1=0$ and $b_k>0$ for $2\le k\le114$. This proves $P(z)>0$. [DirectionPolynomial](../../lean/DirectionPolynomial.lean) checks all 115 nonnegativity inequalities and strict positivity at $k=2$. The Lean proof reaches the same polynomial by clearing positive denominators in the difference of density scores.

## A working pair

Take $(27,38)$ and $(28,50)$, a change of $(1,12)$. At $t=\log(6/5)$ each factor $e^{-at}$ is $(5/6)^a$. Substitution into the two densities and their derivatives gives
$$
 -2076296<10^{10}D<-2076295.
$$
The [checker](verify.py) verifies this rational enclosure. Lean proves the negative derivative and the failure of monotonicity directly.
