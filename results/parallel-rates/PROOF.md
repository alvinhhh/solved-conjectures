# A common increase in the rates can reverse the likelihood ratio

[Question and references](README.md) · [Lean statement](../../lean/RateAnswer.lean) · [Exact arithmetic](verify.py)

For a vector of positive rates $\lambda$, let $T(\lambda)$ be the maximum of independent exponential lifetimes with those rates. Write $f_\lambda$ for its density. The assertion $T(\lambda)\ge_{\rm lr}T(\mu)$ requires $f_\lambda/f_\mu$ to be nondecreasing on $(0,\infty)$.

The [second construction](COMMON_FAILURE.md) gives failure in every dimension from $1\,166\,905$ onwards by extending a single example. Here is an independent family with a fixed evaluation time.

**Theorem.** In every dimension $n\ge 9\,586\,982$ there are sorted positive rate vectors $\lambda,\mu$ with $\mu_i=\lambda_i+1$ for every $i$ such that
$$
\left(\frac{f_\lambda}{f_\mu}\right)'(\log 2)<0.
$$
This refutes [Wang and Cheng, equation (2)](https://www.columbia.edu/~bc2159/LR5.pdf#page=3).

The [computer-assisted supplement](threshold.md) determines the exact dimension threshold when all the basic increments in the conjecture are allowed. The argument below is independent of that calculation.

## 1. Choosing the fast rate

Put $m=n-1$. Choose a real $b\in[28,m]$ such that
$$
2^b=mb+1. \tag{1}
$$
Indeed $2^{28}=268\,435\,456\le28m+1$ for $m\ge9\,586\,981$, while $2^m\ge m^2+1$. The latter bound holds at $m=5$ and follows by induction since $2(k^2+1)-((k+1)^2+1)=k(k-2)$ for $k\ge5$. The intermediate value theorem gives (1).

Use one slow component and $m$ fast components,
$$
\lambda=(1,b,\ldots,b),\qquad \mu=(2,b+1,\ldots,b+1).
$$
Both vectors are positive and nondecreasing. In the definition on [page 2](https://www.columbia.edu/~bc2159/LR5.pdf#page=2), a basic $\ell$-vector has first coordinate $1$, entries in $\{0,1\}$ through a cut index, entries in $\{0,-1\}$ thereafter, and at least as many positive as negative entries. An $\ell$-vector is a nonnegative linear combination of basic vectors. For $\mu-\lambda$ take the cut at $n$. The all-ones vector is itself basic, giving exactly $\lambda\succ^\ell\mu$ in the paper's orientation.

## 2. The log derivative of the density

At time $s>0$ independence gives
$$
F_\lambda(s)=\prod_i (1-e^{-\lambda_i s}).
$$
Define
$$
h_a(s)=\frac{a}{e^{as}-1},\qquad
r_\lambda=\frac{F_\lambda'}{F_\lambda}=\sum_i h_{\lambda_i}.
$$
Both $F_\lambda$ and $r_\lambda$ are positive, so $f_\lambda=F_\lambda r_\lambda>0$. Differentiating gives
$$
h_a'=-ah_a-h_a^2,\qquad
H_\lambda:=\frac{f_\lambda'}{f_\lambda}=r_\lambda+\frac{r_\lambda'}{r_\lambda}.
\tag{2}
$$
The same formulas hold for $\mu$.

Take $s=\log 2$. Equation (1) makes the fast block contribute exactly as much as the slow component to $r_\lambda$. In fact $h_1=1$ and $mh_b=1$. After the shift,
$$
h_2=\frac23,\qquad c:=mh_{b+1}=\frac{m(b+1)}{2mb+1},\qquad
d:=r_\mu=\frac23+c.
$$
The fast block now accounts for less than half of the sum, since $c<2/3$. The coefficient $b$ in (2) makes this change decisive. Substitution gives
$$
\begin{aligned}
H_\lambda &= 2-\frac{2+b+1/m}{2}
            =1-\frac b2-\frac1{2m},\\
H_\mu &= d-\frac{16/9+(b+1)c+c^2/m}{d}.
\end{aligned}
$$

## 3. A strictly negative derivative

Subtract and group terms to get the identity
$$
\begin{aligned}
d(H_\mu-H_\lambda)
&=\frac b3-\frac{bc}2-2+c^2-\frac{2c}3+\frac{d/2-c^2}{m}\\
&=\frac{b-28}{12}+\frac{b+1-2bc}{4}
   +\left(c-\frac12\right)\left(c-\frac16\right)
   +\frac{d/2-c^2}{m}.
\end{aligned}
$$
Every sign here follows from the explicit value of $c$. We have
$$
2c-1=\frac{2m-1}{2mb+1}>0,\qquad
b+1-2bc=\frac{b+1}{2mb+1}>0.
$$
In particular $c<(b+1)/(2b)\le29/56<2/3$ and $d\ge7/6$, so $d/2-c^2>7/12-4/9>0$. As $b\ge28$, this proves $H_\mu>H_\lambda$. Both densities are positive, hence
$$
\left(\frac{f_\lambda}{f_\mu}\right)'(\log 2)
=\left.\frac{f_\lambda}{f_\mu}(H_\lambda-H_\mu)\right|_{s=\log 2}<0.
$$
A differentiable nondecreasing function has nonnegative derivative at each interior point. The required likelihood-ratio order fails.

## A separate integer example

One can also check the first dimension in the theorem with integer rates. Take $m=9\,586\,981$ and $b=28$ directly, without (1). Applying (2) with $h_a=a/(2^a-1)$ gives
$$
H_\mu-H_\lambda=
\frac{52099749201681956799576481762466}{9840639136723899683793611968721429}>0.
$$
The [checker](verify.py) computes this rational number a second way by differentiating the two-factor product. This additional example is outside the Lean theorem's construction. The proof for every stated dimension uses (1) and the sign identity above. The [separate common-increment supplement](uniform/PROOF.md) determines the least failing dimension, $1\,166\,905$, using exact interval arithmetic outside Lean.
