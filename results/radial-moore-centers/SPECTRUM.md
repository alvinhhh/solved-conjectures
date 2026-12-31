# A stronger bound at nonsquare discriminants

Keep the notation of [BOUND](PROOF.md). Let
$$
 \Delta=4d-3,\qquad K=d(d-2),\qquad
 h=\min\{j\in\mathbb N: j\equiv d^2\pmod 2,\ j^2\Delta\ge K^2\}.
$$
For every $d\ge3$ with $\Delta$ nonsquare we have $b>h$ and
$$
 \boxed{\displaystyle b\big(3+2\sqrt{4b-4d-3}\big)
               \ \ge\ h\Delta+\frac{(b-K)^2}{b-h}.}                 \tag{1}
$$
In particular along these degrees,
$$
                b\ge (2^{-2/3}-o(1))d^{5/3}.
$$

## Residual spectrum

Put $T=2A+I$ and $W=\operatorname{im}D$. This is a $T$-invariant subspace of dimension $j$, supported on $B$ and perpendicular to the constants, so $j\le b-1$. On the orthogonal complement of the constants,
$$
                          4D=T^2-\Delta I .
$$
Thus the remaining eigenvalues of $T$ outside $W$ are $2d+1$ on the constants and $\pm\sqrt\Delta$ on the rest. The latter two have equal multiplicity since the matrix is integral and $\Delta$ is nonsquare. Hence $d^2-j$ is even. Since the trace of $T$ is $d^2+1$, and the trace of $D$ is zero,
$$
             \operatorname{tr}(T|_W)=K,\qquad
             \operatorname{tr}((T|_W)^2)=j\Delta .
$$
Cauchy–Schwarz gives $K^2\le j^2\Delta$, so $j\ge h$.

## Compressing to the noncenters

Write $T_B=2A(H)+I_b$ for the principal submatrix on $B$. Its restriction to $W$ agrees with that of $T$. On the orthogonal complement of $W$ inside $\mathbb R^B$ the trace of $T_B$ is therefore $b-K$. Symmetry and a second application of Cauchy–Schwarz give
$$
            b+4\sum_{x\in B} k_x
         =  \operatorname{tr}(T_B^2)
         \ge j\Delta+\frac{(b-K)^2}{b-j}
         \ge h\Delta+\frac{(b-K)^2}{b-h}.
$$
On the other hand (2) of BOUND gives
$$
          \sum_{x\in B}k_x(k_x-1)=\sum_{x\in B}q_x\le b(b-d-1).
$$
For the mean degree $u$ of $H$ this says $u^2-u\le b-d-1$, so $1+4u\le3+2\sqrt{4b-4d-3}$. This proves (1).

Finally $h\Delta\ge K\sqrt\Delta=(2+o(1))d^{5/2}$ and the left side of (1) is at most $4b^{3/2}+3b$. This yields the stated constant.

The spectral argument uses no hypothesis on the number of missing endpoints at a noncenter. In particular it does not impose the single-repeat, single-outlier condition studied in [López, Miret, Pujolàs and Tuite](https://arxiv.org/abs/2612.26511).
