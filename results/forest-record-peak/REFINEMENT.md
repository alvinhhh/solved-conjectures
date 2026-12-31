# The next term and the size of the exceptional windows

The comparison in [the crossing theorem](CROSSING.md) gives another term in the location of the peak. Put
$$
 s=\sqrt n,\qquad U(s)=s+\log s+\gamma,\qquad
 V(s)=U(s)+\frac{2-\log s-\gamma-\zeta(2)}{2s}.
$$
Here $\gamma$ is Euler's constant and $\zeta(2)=\sum_{r\ge1}r^{-2}$.

**Theorem.** Every maximizing index $j$ satisfies
$$
 j=\left\lfloor V(s)+O\!\left(\frac{(1+\log s)^2}{s^2}\right)\right\rfloor.
                                                               \tag{1}
$$
In particular the unique mode is $\lfloor V(s)\rfloor$ unless $V(s)$ lies within $C(1+\log s)^2/s^2$ of an integer, for some absolute constant $C$. The perturbation can depend on $j$. We do not assume that any ties exist.

## The comparison at a possible crossing

Write $\ell=1+\log(k+1)$ and $h=H_{k+1}-1$. Use the notation $F,A,a_i,Y,y_i,c_k$ of the crossing theorem. Uniformly for $n=k^2+O(k\ell)$ as $k\to\infty$, we will show
$$
 F(n,k)=n-(k-h)^2-3h-2-\zeta(2)+O(\ell^2/k).                  \tag{2}
$$
All constants may depend on the fixed constant in the range of $n$.

With $H^{(2)}_r=\sum_{i=1}^r1/i^2$, the identity $D=L/x-1$ gives
$$
 T_k=H_{k+1}^2-H_{k+1}^{(2)}-H_k,\qquad
 c_k=(k-h)^2+h+\frac1{k+1}-H_{k+1}^{(2)}.
$$
Indeed $[x^i]L^2=2H_{i-1}/i$. By (1) of the crossing theorem,
$$
 F(n,k)=n-c_k-\frac1{a_k}\sum_{i=1}^k y_i(a_k-a_{k-i}).      \tag{3}
$$

Let $B_0=\exp(L-D)=\sum b_r x^r$ and write $(1-x)A=\sum \beta_r x^r$. By [the coefficient bounds and truncated norm estimates](PROOF.md), §§2–3,
$$
 \beta_r=b_r+\lambda r b_r+\rho_r,\qquad
 \lambda=\frac{k+2}n=\frac1k+O(\ell/k^2),\qquad
 \sum_{r\le k}|\rho_r|+\max_{r\le k}r|\rho_r|=O(\ell^2/k^2).
                                                               \tag{4}
$$
This uses $W_{k+1}$ there and $B_0D=xB_0'$. In particular $a_k=e+O(\ell/k)$, where $e=\exp(1)$. We will use
$$
 b_r=\frac e{r^2}+O\!\left(\frac{1+\log(r+1)}{r^3}\right),\qquad
 \sum_{r=1}^k r b_r=e h+O(\ell/k).                              \tag{5}
$$
The second equality follows by taking $[x^k]B_0D/(1-x)$.

For $1\le r\le k$, put $w_r=H_k-H_{k-r}$. Then
$$
 \sum_{r=1}^k\frac{w_r}{r}=H_k^{(2)}.
$$
In fact $\sum_{r=1}^k H_{k-r}/r=[x^k]L^2/(1-x)=H_k^2-H_k^{(2)}$. We claim that
$$
 k\sum_{r=1}^k\beta_r w_r=e(h+1+\zeta(2))+O(\ell^2/k).          \tag{6}
$$

First consider the $b_r$ term in (4). With $v_r=w_r-r/k$ we have $v_1=0$, $v_r\ge0$ and
$$
 \sum_{r=2}^k\frac{k v_r}{r(r-1)}
  =\sum_{t=1}^{k-1}\frac{t}{k-t}\sum_{r=t+1}^k\frac1{r(r-1)}
  =1-\frac1k.
$$
Replacing $e/(r(r-1))$ by $b_r$ in the corresponding sum costs $O(\ell^2/k)$. For $r\le k/2$ use $v_r=O(r^2/k^2)$ and (5). For $r>k/2$ the relative error is $O(\ell/k)$, and all the weights are nonnegative. Adding back $\sum r b_r$ gives $e(h+1)+O(\ell^2/k)$.

For the $\lambda r b_r$ term use
$$
 \sum_{r=1}^k r b_r w_r=e H_k^{(2)}+O(\ell^2/k).
$$
Indeed $w_r\le2r/k$ for $r\le k/2$, and for the remaining terms the relative error compared with $e w_r/r$ is $O(\ell/k)$. Since $k\lambda=1+O(\ell/k)$, this gives $e\zeta(2)+O(\ell^2/k)$. Finally $k\sum|\rho_r|w_r=O(\ell^2/k)$ by (4) and the identity for $\sum w_r/r$. This proves (6).

## Replacing the weights

We now show
$$
 \sum_{i=1}^k y_i(a_k-a_{k-i})
       = 2k\sum_{r=1}^k\beta_r w_r + O(\ell^2/k).                \tag{7}
$$
Since $a_k-a_{k-i}=\sum_{r=k-i+1}^k\beta_r$, the main term is the result of using $2k/i$ instead of $y_i$. The nonnegative difference is
$$
 \frac{2k}{i}-y_i=\frac{k-1}{i(i+1)}+[x^i]DL
                   = O(k/i^2+\ell/i).
$$
For $i>k/2$ its relative size compared with $2k/i$ is $O(\ell/k)$. This part of the error is $O(\ell^2/k)$ by nonnegativity of the $\beta_r$ and (6). For $i\le k/2$, (4)–(5) give $\beta_r=O(k^{-2})$ throughout the tail $k-i<r\le k$. Thus this part costs
$$
 O\!\left(\sum_{i\le k/2}(k/i^2+\ell/i)\frac{i}{k^2}\right)
       = O(\ell/k).
$$
This proves (7). Dividing by $a_k=e+O(\ell/k)$ in (3) proves (2).

## Rounding

Write $a=\log s+\gamma-1$. At $k=s+O(1+\log s)$ put $d=k-s-a$. The harmonic expansion $H_{k+1}=\log k+\gamma+3/(2k)+O(k^{-2})$ gives
$$
 h=a+\frac{a+d+3/2}{s}+O((1+\log s)^2/s^2).
$$
At $k=j-1$ and $k=j$ the [finite bounds](FINITE.md) already give $d=O(1)$. Inserting the expansion in (2) gives
$$
 F(n,k)=-2s d+1-a-\zeta(2)+2d-d^2+O((1+\log s)^2/s).
$$
Let $d_0=(1-a-\zeta(2))/(2s)$. Equivalently
$$
 F(n,k)=-(2s-2+d+d_0)(d-d_0)+O((1+\log s)^2/s),
$$
since $2d_0-d_0^2=O((1+\log s)/s)$. The prefactor in parentheses is positive and asymptotic to $2s$. The signs $F(n,j-1)\ge0\ge F(n,j)$ show
$$
 V(s)-1-O((1+\log s)^2/s^2)\le j\le V(s)+O((1+\log s)^2/s^2).
$$
Enlarging the constant gives (1).
