# From the deletion recurrence to the coefficient formula

There is a finite proof of [(1) of the peak theorem](PROOF.md) directly from [Lillo, Rosas and Trandafir, Proposition 2.9](https://arxiv.org/html/2510.12536v1#S2). The [Lean proof](FORMAL.md) starts at this natural-number recurrence and formalizes its finite conversion to the coefficient formula. The forest interpretation and Cayley counting below remain external inputs. Power series below abbreviate finite coefficient sums. No analytic change of variable is needed.

## Counting

For $n,k\ge0$, write $r(n,k)=R(n,k)$ with $r(0,0)=1$ and zero entries outside $1\le k\le n$ except the origin. The recurrence is
$$
 r(n+1,k+1)=\sum_{i=k}^n\binom ni (i+1)(n-i+1)^{\max(n-i-1,0)}r(i,k).
                                                               \tag{1}
$$
Delete the subtree rooted at the greatest label $n+1$. It contains exactly one record, its root. Choose the $i$ remaining labels, with $r(i,k)$ choices of forest after replacing them in increasing order by $1,\ldots,i$. The deleted tree has a prescribed root and $d=n-i+1$ vertices, so it has $d^{d-2}$ possible shapes on its label set by Cayley's formula, with one choice for $d=1$. Reattach its root at any of the $i$ vertices or leave it as a component. These choices preserve the other records and invert the deletion.

Put $f_k(z)=\sum_n r(n,k)z^n/n!$ and $T(z)=\sum_{d\ge1}d^{d-1}z^d/d!$. Writing $\theta$ for multiplication of the coefficient of degree $n$ by $n$, (1) is
$$
 f_0=1,\qquad \theta f_{k+1}=T(\theta f_k+f_k).
                                                               \tag{2}
$$
Equation (2) is the coefficient of $t^{k+1}$ in the rearranged differential equation in the proof of [Lillo, Rosas and Trandafir, Proposition 3.7](https://arxiv.org/html/2510.12536v1#S3). The planted tree factor in the normalized sum is $d^{d-2}/(d-1)!=d^{d-1}/d!$.

## Finite triangular inversion

For a series $f$, set
$$
 (E_a f)(v)=\sum_{i\ge0} f_i v^i e^{(a-i)v},\qquad E=E_0,
 \qquad (Ug)_n=[v^n]e^{nv}g(v).
$$
The map $U$ is injective since its matrix is lower triangular with ones on the diagonal. Multiplying exponentials gives $(E_a f)(E_b g)=E_{a+b}(fg)$. Directly,
$$
 \theta E f=(1-v)E(\theta f),\qquad U(\theta E f)=\theta f.
$$
For the second identity take $[v^n]\,(1-v)E_n(\theta f)$. For any $i<n$ the two contributions cancel since $h^h/h!=h^{h-1}/(h-1)!$ at $h=n-i>0$. The diagonal term is $n f_n$. Since $\theta T=U(v)$, injectivity gives $\theta ET=v$, hence $ET=v$ by the constant term.

For $g_k=E f_k$, (2) now gives
$$
             \theta g_{k+1}=v(\theta g_k+(1-v)g_k).
                                                               \tag{3}
$$
Consequently $[v^n]g_k=0$ for $n<k$. To identify the rest define
$$
 d_m(k)=[x^k]\frac{(-D(x))^m}{m!(1-x)},\qquad
 D(x)=\sum_{i\ge1}\frac{x^i}{i+1},\qquad d_{-1}(k)=0.
$$
Since $xD'=x/(1-x)-D$, differentiating gives
$$
 (k+m)d_m(k)=\sum_{i<k}(d_m(i)-d_{m-1}(i)).
                                                               \tag{4}
$$
Subtract the equality at $k$ from the one at $k+1$ to obtain
$$
 (k+1+m)d_m(k+1)=(k+1+m)d_m(k)-d_{m-1}(k).
$$
This is (3) at degree $k+1+m$. As $d_m(0)$ is one at $m=0$ and zero otherwise, induction on $k$ proves $[v^{k+m}]g_k=d_m(k)$ for every $m\ge0$.

## Recovering the count

Set $m=n-k\ge0$ and
$$
 B_m(x)=\frac{(n-D(x))^m}{m!(1-x)},\qquad B_{-1}=0.
$$
By the binomial formula $[x^i]B_m=\sum_{u=0}^m d_u(i)n^{m-u}/(m-u)!$.
Using $U(\theta g_k)=\theta f_k$ and then (4),
$$
 n\frac{r(n,k)}{n!}
 =\sum_{u=0}^m (k+u)d_u(k)\frac{n^{m-u}}{(m-u)!}
 =[x^{k-1}]\frac{B_m-B_{m-1}}{1-x}
 \qquad (1\le k\le n).
$$
On the diagonal this gives $r(n,n)=n!$. Otherwise
$B_m-B_{m-1}=(k-D)(n-D)^{m-1}/(m!(1-x))$. Restoring the factorial gives exactly the coefficient formula used in the other proofs.
