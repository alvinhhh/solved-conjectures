# A projection bound on the number of noncenters

For $4d-3$ nonsquare, the number $b$ of noncenters satisfies
$$
                 b\ \ge\ \left(\frac{4\sqrt3}{5}-o(1)\right)d^{7/4}.
$$
This improves the leading constant in [GRAM](GRAM.md). We count how many independent directions in the defect space have appreciable mass away from the highest degrees. The trace on the remaining directions has a small upper bound, even when those directions are numerous.

## Two compressions

Use [BOUND](PROOF.md), [SPECTRUM](SPECTRUM.md) and [GRAM](GRAM.md). Write
$$
 F=b^2/d^2,\quad j=\dim W\le F,\quad M=(2A+I)/\sqrt\Delta,\quad
 P=\operatorname{proj}_W,\qquad W=\operatorname{im}D.
$$
We work on the full vertex set with matrices on $B$ extended by zero as needed. The symmetric matrix $M$ commutes with $P$, is bounded below by $-I$ on $W^\perp$, and satisfies
$$
 \operatorname{tr}(MP)=K/\sqrt\Delta,\qquad
        (M^2P)_{xx}=P_{xx}=p_x,\qquad \operatorname{tr}(M^2P)=j.      \tag{1}
$$
It suffices to treat $b\le2d^{7/4}$. Put $\varepsilon=d^{-1/20}$ and let $Y$ consist of vertices in $B$ with $k_x\ge(1-\varepsilon)d$. Set $X=B\setminus Y$, and let $Q$ and $E$ be the coordinate projections onto $Y$ and $X$ respectively.

We have $|Y|\le F/(1-\varepsilon)^2$ by the sum of the squared degrees in GRAM. Each vertex of $Y$ has at most $b/((1-\varepsilon)d-1)$ neighbors in $Y$ by the bound on $q_x$ in BOUND. Hence, uniformly as $d$ grows,
$$
       \|QMQ\|_F^2
        \ \le\ \frac{|Y|}{\Delta}\left(1+\frac{4b}{(1-\varepsilon)d-1}\right)
        =o(F).                                                        \tag{2}
$$
Here and below $\|\cdot\|_F$ denotes the Frobenius norm. There is also a small weighted error on $X$:
$$
               \sum_{x\in X}k_x^2p_x=o(b^2).                           \tag{3}
$$
Indeed vertices of degree at most $\varepsilon d$ contribute at most $\varepsilon^2d^2j$. The rest number at most $F/\varepsilon^2$, with $p_x\le b/(\varepsilon^2d^2)$ by (5) of GRAM. Their contribution is at most $Fb/\varepsilon^4=o(b^2)$.

Choose an orthonormal basis $u_1,\ldots,u_j$ of $W$ diagonalizing $PQP|_W$. Put $t_i=\|Qu_i\|^2$, $\ell_i=1-t_i=\|Eu_i\|^2$ and $m_i=\langle u_i,Mu_i\rangle$. Both the $Qu_i$ and the $Eu_i$ separately form orthogonal families. From (1),
$$
 \sum_i m_i=K/\sqrt\Delta,\quad
 \sum_i m_i^2\le j,\quad
 \sum_i\ell_i(m_i^2-1)\le0.                                           \tag{4}
$$
For the last inequality, $\sum_i\ell_i\|Mu_i\|^2=\operatorname{tr}(PEPM^2)=\operatorname{tr}(EM^2P)=\sum_i\ell_i$, since $PEP|_W=I_W-PQP|_W$.

## Counting directions on $X$

Let $R$ be the off-diagonal center-incidence Gram matrix of GRAM. If $a$ is the mean of all $b^2$ entries of $R$, set $S=R-aJ_B$, with $J_B$ the matrix of ones on $B$. Then
$$
          \|S\|_F^2=a(1-a)b^2\le b^2/4,\qquad
          S u_i=-\operatorname{diag}(d-k_x)u_i .
$$
The identity holds because $W$ is orthogonal to the constants and killed by the incidence matrix. Since $|S_{xy}|\le1$, we have $\|ESQ\|_F^2\le b|Y|=o(b^2)$. Thus
$$
 \sum_i\|(ESE+dE)Eu_i\|^2
 =\sum_i\|E\operatorname{diag}(k_x)u_i-ESQu_i\|^2
 \le 2\sum_{x\in X} k_x^2p_x+2\|ESQ\|_F^2=o(b^2).                     \tag{5}
$$
Fix $0<\eta<1/2$, and let $I_\eta=\{i:\ell_i\ge\eta\}$, $r=|I_\eta|$. The vectors $v_i=Eu_i/\sqrt{\ell_i}$ for these indices are orthonormal. By (5) the sum of $\|(ESE+dE)v_i\|^2$ is $o_\eta(b^2)$, where $\eta$ is held fixed in the limit. The triangle inequality for the resulting matrices of columns gives
$$
            d\sqrt r\le \|ESE\|_F+o_\eta(b)
                       \le b/2+o_\eta(b),\qquad
            r\le(1/4+o_\eta(1))F.                                     \tag{6}
$$

## Bounding the trace per direction

For $t_i>0$ put $y_i=Qu_i/\sqrt{t_i}$. These vectors are orthonormal and $Py_i=\sqrt{t_i}u_i$. Write $e_i=|\langle y_i,My_i\rangle|$, taking $e_i=0$ for $t_i=0$. By (2), $\sum_i e_i^2=o(F)$. As $W$ reduces $M$ and $M\ge-I$ on its orthogonal complement,
$$
                    (1-\ell_i)m_i\le\ell_i+e_i.                       \tag{7}
$$
For $t_i=0$ this is automatic.

Set $f_i=m_i-\tfrac23\ell_i(m_i^2-1)$. By (4) the trace is at most $\sum_i f_i$. If $\ell_i<\eta$, (7) gives $f_i\le2(\eta+e_i)+2\eta/3$. Thus the sum over these indices is at most $8\eta F/3+o(F)$, by Cauchy–Schwarz.

For $i\in I_\eta$ we claim
$$
               f_i\le\frac{25}{24}+\frac23 (m_i-1)_+ e_i,              \tag{8}
$$
where $s_+=\max(s,0)$. For $m_i<-1$ we have $f_i\le m_i$. For $-1\le m_i\le1$ use $\ell_i\le1$ to get
$$
 f_i\le m_i+\frac23(1-m_i^2)
     =\frac{25}{24}-\frac23(m_i-3/4)^2 .
$$
For $m_i>1$, (7) implies $\ell_i(m_i+1)\ge m_i-e_i$, so
$$
 f_i\le m_i-\frac23(m_i-1)(m_i-e_i)
       =\frac{25}{24}-\frac23(m_i-5/4)^2+\frac23(m_i-1)e_i .
$$
This proves (8). The errors sum to $o(F)$ by (4) and Cauchy–Schwarz. Combining with (6) gives
$$
 \frac{K}{\sqrt\Delta}\le
  \left(\frac{25}{96}+\frac83\eta+o_\eta(1)\right)F .
$$
Letting $d$ grow and then $\eta$ decrease to zero proves the claim, since $K/\sqrt\Delta\sim d^{3/2}/2$.
