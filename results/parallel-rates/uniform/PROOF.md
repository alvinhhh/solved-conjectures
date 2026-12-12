# The least dimension of failure for a common increment of the exponential rates

**Written supplement with exact arithmetic.** The positive range and scaling argument are written here. The [unit increase](../COMMON_FAILURE.md) has a separate Lean proof in every failing dimension. [Reproduce the calculations](VERIFY.md).

## Statement

Let $f_\lambda$ be the density of the maximum of $n$ independent exponential lifetimes with positive rates $\lambda_1,\ldots,\lambda_n$. For a fixed $n$, the following property holds **if and only if $n\le 1\,166\,904$**.

> For every positive rate vector and every $c>0$, the ratio
> $f_\lambda(t)/f_{\lambda+c{\bf 1}}(t)$ is nondecreasing on $t>0$.

Within this range the ratio is strictly increasing. For every $n\ge1\,166\,905$, a unit increment fails with integer rates at the same time $t=10^{-8}$. Scaling all rates and changing the observation time then gives examples for every fixed increment $c>0$.

This is the all-ones restriction of [Wang and Cheng, Eq. (2), pp. 2–3](https://www.columbia.edu/~bc2159/LR5.pdf#page=2). Their basic vectors allow this direction by taking the sign partition at the last coordinate. The paper motivates the direction on p. 2. The general cone in their conjecture allows other increments. Its [dimension threshold](../threshold.md) is 20. The [earlier common-increment construction](../PROOF.md) gives examples in all dimensions from $9\,586\,982$ onward. The proof below determines the boundary for an equal addition to every rate.

## 1. Differentiate in the common direction

For $x>0$ put
$$
 u(x)=\frac{x}{e^x-1},\qquad j(x)=x+u(x),\qquad
 d(x)=-\frac{u'(x)}{u(x)}=1+\frac{u(x)-1}{x}.
$$
Use $u(0)=1,\ d(0)=1/2$. The integral $1/u(x)=\int_0^1 e^{xs}\,ds$ shows that $d$ is a mean of $s$ under the exponentially tilted uniform law, and $d'$ is its positive variance. In particular $1/2\le d<1$, $0<u\le1$, $u'=-ud<0$ and $j'=1-ud>0$.

Write $x_i=t\lambda_i$, $u_i=u(x_i)$,
$$
 S=\sum_i u_i,\quad W=\sum_i u_i j(x_i),\quad
 H=S-W/S,\quad T=S+W/S.
$$
The product distribution $F_\lambda(t)=\prod_i(1-e^{-\lambda_i t})$ has positive derivative. Its logarithmic derivative is $S/t$, with derivative $-W/t^2$. Thus $t f'_\lambda/f_\lambda=H(x)$. Differentiation with respect to $x_i$ yields
$$
 G_i:= S\,\partial_i H
   =u_i\big[d(x_i)(x_i+2u_i-T)-1\big].                   \tag{1}
$$
It suffices to prove $\sum_i G_i<0$ everywhere for $n\le1\,166\,904$. Indeed, $H$ then strictly decreases along the segment from $t\lambda$ to $t\lambda+tc{\bf 1}$. The difference between its endpoint values, divided by $t$, is the derivative of the log density ratio.

## 2. Separate one slow rate

Set $N=1\,166\,903$ and take $m=n-1\le N$. Designate one smallest $x_i=a$ and put $U=u(a),\ g=d(a)$. Each remaining coordinate has the form $a+b$ for some $b\ge0$. For that coordinate set
$$
 v=u(a+b),\quad h=d(a+b),\quad w=U-v,\quad
 E=j(a+b)-j(a)=b-w,\quad e=h-g.
$$
Here $0\le E\le b,\ 0\le e\le 1/2$. Sums below are over these $m$ coordinates. Write
$$
 M=\sum v,\qquad L=T-j(a)-U=M+\frac{\sum vE}{U+M}\ge0.
$$
By (1), the distinguished coordinate contributes $-U(1+gL)$, and each other contributes $v[h(E-w-L)-1]$.

For later use, $v/U$ decreases with $a$, since the derivative of its logarithm is $g-h\le0$. Consequently $v/U\le b/(e^b-1)$ at every positive $b$. For $b\ge25$,
$$
 N b\,v/U \le \frac{N b^2}{e^b-1}
 \le\frac{625N}{e^{25}-1}<1/90.                         \tag{2}
$$
The middle function decreases there by differentiation. The last inequality uses $e^{25}>70\,000\,000\,000$, certified by the Taylor sum through degree 79. If $L\ge28$, every positive contribution among the $m$ requires $b>L$, and is at most $v b$. Their sum is less than $U/90$, so the distinguished term more than offsets it.

## 3. A quadratic certificate for small $L$

Suppose $0\le L<28$. Put
$$
 R=43/100,\qquad C=31/115,\qquad K=40,\qquad
 \theta=g+C-L/K>0.
$$
The identity $\sum vE=(U+M)(L-M)$ gives
$$
 \sum v(E-L+U+2RU)=UL+R^2U^2-(M-RU)^2.
$$
Subtract $\theta v(E-L+U+2RU)$ from each of the $m$ terms and add their sum back. Dropping the nonpositive square proves
$$
 \sum_i G_i\ \le -A-\sum v B,\qquad
 A=U[1+(g-\theta)L-\theta R^2U],\qquad
 B=1+h w+(\theta-h)(E-L)+\theta U(1+2R).               \tag{3}
$$
Here $A$ is common to every term. To finish, it suffices to show $A>0$ and $A+NvB>0$ for every $a,b\ge0$. Then
$A+\sum vB=(1-m/N)A+N^{-1}\sum(A+NvB)>0$.
This argument permits unequal rates, ties and the empty sum when $n=1$.

For a single coordinate define
$$
 p=\frac{Nv}{U+Nv},\quad \beta=p(1+R)^2-R^2,\quad
 y=p e,\quad z=pE+U\beta,\quad Z=C-y-z/K.
$$
Expansion of $(A+NvB)/(U+Nv)$ gives the quadratic
$$
 1+p h w-p e E+g U\beta+yL+(C-L/K)(z-L)
   =\Phi(a,b)+\frac{(L-z-KZ/2)^2}{K},                   \tag{4}
$$
whose minimum on the real line is
$$
 \Phi=1+p h w+U(g+p e)\beta-p(1-p)eE-\frac K4 Z^2.    \tag{5}
$$
For $A/U$ the same formulas hold with $p=0$. The two free constants $R,C$ approximate the active ratio $M/U$ and the intercept of an affine multiplier. Their origin plays no role in the verification.

## 4. Positivity of the two-variable minimum

For $b\ge25$, (2) implies $pE<1/90,\ p<1/2250$. Thus $-0.186<\beta<0$, $-0.186<z<1/90$, and $0<Z<0.27+0.186/40$. Using $g+p e\le1$,
$$
 \Phi\ \ge 1-0.186-1/180-10(0.27+0.186/40)^2>0.
$$
The same argument covers $p=0$ for any $a,b$, proving $A>0$.

On $0\le b\le25$, [bound.py](bound.py) encloses (5) using rational endpoints. It partitions $0\le a\le50$ by subdivision and treats $50\le a<\infty$ by the monotone limits in the same formulas. The complete check uses **922 rectangles**, 84 by direct interval evaluation and 838 by a derivative bound. All certified lower endpoints are strictly positive. [Verification details](VERIFY.md) give the enclosures, the derivative identities and a second certificate using different parameters and a separate implementation. Both are pure integer computations. [Primary output](boxes.json) and [second output](crosscheck.json) record the results. With (3) and (4), this proves the assertion for all dimensions through $N+1$.

## 5. First failure and padding

Use $m=1\,166\,904,\ B=1\,768\,650\,000$ and
$$
 \lambda=(1,\underbrace{B,\ldots,B}_{m}),\qquad
 \mu=\lambda+{\bf1},\qquad t=10^{-8}.
$$
Write $J_\lambda=f'_\lambda(t)/f_\lambda(t)$. The two independently evaluable formulas in [witness.py](witness.py) and [direct.py](direct.py) both yield
$$
 8493 < 10^{12}(J_\mu-J_\lambda)<8494.                   \tag{6}
$$
Hence the ratio has strictly negative derivative at the given time. In particular, a single vector at the first failing integer suffices. The neighboring sign test using one fewer fast coordinate is a diagnostic only.

For every larger $n$, append $n-(m+1)$ coordinates of rate $10^8 n$ to $\lambda$, and again raise every coordinate by one to obtain $\mu$. For either vector the original scaled coordinates satisfy $S>1/2$ and $W/S<19$. Indeed $u(x)\ge1-x$ for $0\le x\le1$ by $d\le1$, and the original coordinates are all less than 18. The added scaled arguments are $n$ or $n+10^{-8}$. Their total added $u$-mass is
$$
 D\le n\,u(n)=n^2/(e^n-1)\le7!/n^5.
$$
Each added $j$-value is less than $n+2$, so the change in $H=S-W/S$ is at most $D+D(n+2)/(S+D)\le3nD$. The two changes in $J=H/t$ together are at most $6\cdot7!\cdot10^8/n^4<4\cdot10^{-12}$. This preserves the strict sign in (6). Finally, replacing all rates by $c$ times their values and $t$ by $t/c$ multiplies each log-density derivative by $c>0$. This proves the statement for every common positive increment.
