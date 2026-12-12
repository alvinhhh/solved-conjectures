# A Gaussian product for the elephant random walk

[Question and references](README.md) · [Final Lean statements](../../lean/ElephantFinal.lean)

**Theorem.** There is an $a_0\in(3/4,1)$ such that for every $a_0<a<1$, the following holds. Start an elephant random walk at its first step $+1$, with copy probability $p=(1+a)/2$. Its normalized position has an almost sure limit $W$. There is a symmetric random variable $\xi$, independent of $W$, with finite positive variance such that

$$
                         \xi W\ \sim\ \mathcal N(0,1).
$$

The law of $\xi$ may depend on $a$.

This gives counterexamples to [Aguech, Ben Hariz, El Machkouri and Faouzi, Remark 2](https://arxiv.org/pdf/2504.14767v4#page=4). We first explain the reduction. We then find the required law by dividing transforms. The main difficulty is to prove that the quotient represents a **positive** measure.

## 1. The walk and the proposed factor

Let $I_n$ be independent, uniform on $\{1,\ldots,n\}$, and let $B_n$ be independent signs with $\Pr(B_n=1)=p$. Take the two sequences independent. Set

$$
 Z_1=1,\qquad Z_{n+1}=B_n Z_{I_n},\qquad S_n=\sum_{j=1}^n Z_j .
$$

On another independent factor take an iid sequence $\xi_1,\xi_2,\ldots$ with the law to be constructed. With $\alpha=1$, equation (1.1) of the paper gives $X_1=\xi_1$ and $X_{n+1}=B_n X_{I_n}$. By induction $X_j=\xi_1 Z_j$. Thus the paper’s centered quantity equals

$$
 n^{1-a}\left(\frac{T_n}{n}-\frac{(1-\alpha)\mathbb E\xi_1}{1-a}\right)
 =\frac{T_n}{n^a}=\xi_1\frac{S_n}{n^a},\qquad T_n=\sum_{j=1}^n X_j .
$$

Here $a=(2p-1)\alpha<1$. All the innovations are present, although only the first enters the walk.

Write $W=\lim S_n/n^a$ and

$$
 m_j=\frac{\Gamma(1+aj)}{j!}\mathbb E W^j .
$$

In Section 2 we derive existence and the recurrence for these moments. In Sections 3–5 we find a positive scale $\rho$ and a function $D$ with

$$
 D(2n)=\frac{m_{2n}}{\rho^{2n}}\quad(n\ge0),\qquad
 D(s)=c+\frac{d}{s+r}+\widehat h(s)\quad(s\ge0),
 \qquad r=\frac1a,\quad c=\frac{2a}{1+a}. \tag{1}
$$

For a density $h$ on the positive half-line we use

$$
 \widehat h(s)=\int_0^\infty e^{-st}h(t)\,dt,\qquad
 \|h\|_\beta=\int_0^\infty e^{\beta t}|h(t)|\,dt,\qquad \beta=3/2 .
$$

Here $h$ can have either sign. We will have $|d|,\|h\|_\beta<1/16$. Separating the exponential of rate $r$ matters because its weighted norm is infinite.

Sections 6–7 construct a real random variable $Y$ such that

$$
 \mathbb E e^{-sY}=\frac{\Gamma(1+as)}{\Gamma(1+s/2)D(s)}
 \qquad(s\ge0). \tag{2}
$$

The intended innovation is $\xi=\varepsilon e^{-Y}/(\rho\sqrt 2)$ with an independent fair sign $\varepsilon$. The cancellation giving the Gaussian moments is then immediate. Section 8 checks the law and variance.

## 2. Deriving the limit moments from the finite walk

We include a derivation of the known elephant-walk recurrence to specify exactly which limit is used. Compare [Guérin, Laulin and Raschel, Theorem 1.4](https://arxiv.org/pdf/2308.14630v2#page=4) and Guérin, Laulin, Raschel and Simon’s [moment formula (3)](https://arxiv.org/pdf/2409.06836v1#page=4) and [recurrence (12)](https://arxiv.org/pdf/2409.06836v1#page=10).

For $n\ge0$ put $P_n f=\mathbb E f(S_{n+1})$. At position $x$ after $b$ steps, the next increment has conditional probabilities $(b\pm ax)/(2b)$ for the signs $\pm1$, since $(b\pm x)/2$ earlier steps have the corresponding sign. The conditioning is on the history **before** drawing the next parent and sign. Define

$$
 K_b f(x)=\tfrac12\big[(b+ax)f(x+1)+(b-ax)f(x-1)\big].
$$

Thus $(n+1)P_{n+1} f=P_n K_{n+1} f$.

### A finite splitting identity

The finite decomposition appears in [Guérin, Laulin and Raschel, p. 8](https://arxiv.org/pdf/2308.14630v2#page=8) and [Pemmasani, Appendix A, p. 18](https://arxiv.org/pdf/2611.14576v3#page=18). We derive it directly from the transition kernel.

For independent copies of the two indicated positions and a fresh independent sign $B$ of mean $a$, put

$$
 F(i,j;f)=\mathbb E f(S_{i+1}+B S'_{j+1}) .
$$

Applying the transition to each coordinate and adding gives

$$
 (i+1)F(i+1,j;f)+(j+1)F(i,j+1;f)=F(i,j;K_{i+j+2}f).
$$

Indeed at $x+By$ the two coefficients of the positive shift add to $(i+j+2+a(x+By))/2$, and likewise for the negative shift. For $B=-1$ the shifts in the second coordinate interchange.

Let $A_n f=\sum_{i+j=n}F(i,j;f)$ over nonnegative indices. Summation of this identity gives $(n+1)A_{n+1} f=A_n K_{n+2}f$, since the two weights at each new pair add to $n+1$ even on the boundary. We have $A_0=P_1$. Induction using the transition for $P$ gives

$$
                       A_n f=(n+1)P_{n+1}f . \tag{3}
$$

### Leading coefficients

For $s\ge0$ put $H_s(n)=\prod_{k=1}^n(1+s/k)$. Then $H_s(n)/n^s\to1/\Gamma(1+s)$ by Euler’s limit formula. We have

$$
 (n+1)H_s(n+1)=(n+1+s)H_s(n)=(1+s)H_{s+1}(n),
 \qquad H_s*H_t=H_{s+t+1},
$$

where $*$ denotes discrete convolution here. The convolution follows by multiplying the generating functions $(1-z)^{-1-s}$ and $(1-z)^{-1-t}$.

Write $R_j(n)=\mathbb E S_{n+1}^j$. For each $j$ there is a constant $C_j$ such that

$$
 R_j=C_j H_{aj}+\text{a finite linear combination of }H_s\text{ with }0\le s<aj.
$$

Indeed $R_0=1$ and $R_1=H_a$. Put
$\Delta_t F(n)=(n+1)F(n+1)-(n+1+t)F(n)$.
Then $\Delta_t H_s=(s-t)H_s$. Expanding $K_{n+1}$ on $x^j$ gives

$$
 \Delta_{aj}R_j(n)=
 \sum_{\substack{2\le i\le j\\ i\ \mathrm{even}}}\binom ji(n+1)R_{j-i}(n)
 +a\sum_{\substack{3\le i\le j\\ i\ \mathrm{odd}}}\binom ji R_{j-i+1}(n).
$$

By induction and $(n+1)H_s=(1+s)H_{s+1}-sH_s$, the highest possible exponents on the right are $1+a(j-2)$ and $a(j-2)$, both below $aj$ since $2a>1$. Divide each coefficient by $s-aj$ to get a particular solution. Homogeneous solutions are multiples of $H_{aj}$, as required.

Using $f(x)=x^j$ in (3) now gives

$$
 (n+1) R_j(n+1)=\sum_{i=0}^j\binom ji b_i (R_i*R_{j-i})(n),
 \qquad b_i=\begin{cases}1 & i\text{ even},\\ a & i\text{ odd}.\end{cases}
$$

Only the leading terms can produce $H_{1+aj}$. Comparing coefficients, justified also by division by $n^{1+aj}$ and taking the limit, gives
$(1+aj)C_j=\sum_i\binom ji b_i C_i C_{j-i}$.

### Almost sure convergence and passage to moments

The conditional transition shows that $S_{n+1}/H_a(n)$ is a martingale. It is bounded in $L^2$ by the expansion of $R_2$. The almost sure martingale convergence theorem and the asymptotic of $H_a$ give a limit $W$ for $S_{n+1}/n^a$ and hence also for $S_n/n^a$.

For each $j$ let $Q_n=(S_{n+1}/n^a)^j$, $n\ge1$. Its first two moments tend to $A=C_j/\Gamma(1+aj)$ and a finite $B$, respectively. Fatou first gives $\mathbb E W^{2j}\le B$. Applying it to $(Q_n+t)^2$ gives

$$
 \mathbb E W^{2j}+2t\,\mathbb E W^j\le B+2t A
 \qquad(t\in\mathbb R).
$$

This forces $\mathbb E W^j=A$. Thus $m_j=C_j/j!$, and the recurrence to be used below is

$$
 m_0=m_1=1,\qquad
 (1+aj)m_j=\sum_{i=0}^j b_i m_i m_{j-i}. \tag{4}
$$

For $j\ge2$ the coefficient remaining on the left after moving the two endpoints is $aj-b_j\ge aj-1>0$.

## 3. Averaging on an interval

We will encode (4) by a small signed perturbation of a point mass at 1. The measures entering and leaving the averaging operations in the spatial variable in Sections 3–5 are supported on $[-1,1]$. The auxiliary densities after the logarithmic change of variables live on the half-line. For such a measure $M$ write $M_j=\int x^j\,dM(x)$.

Let $\mathcal B(M,N)$ be the image of $M\otimes N\otimes du$ under $(x,z,u)\mapsto ux+(1-u)z$ with $0\le u\le1$. This operation is symmetric and bilinear. Write $T_x N=\mathcal B(\delta_x,N)$, $J$ for reflection, and $U_{xz}=\mathcal B(\delta_x,\delta_z)$. If $x\ne z$, then $U_{xz}$ has constant density $1/|x-z|$ on the open interval between $x$ and $z$, and zero elsewhere. If $x=z$, it is a point mass. The difference of powers identity, or direct evaluation on the diagonal, gives

$$
 \mathcal B(M,N)_j=\frac1{j+1}\sum_{i=0}^j M_iN_{j-i},
 \qquad (T_0 M)_j=\frac{M_j}{j+1}. \tag{5}
$$

We identify densities with their signed measures. Put $X=L^1([-1,1],|y|^{-3/4}\,dy)$. For nonzero distinct $x,z$ we claim

$$
 \begin{aligned}
 \|U_{xz}\|_X&\le8|xz|^{-3/4},&
 |U_{xz}(0)|&\le |xz|^{-3/4},\\
 \int_{-1}^1 |y|^{-3/2}|U_{xz}(y)-U_{xz}(0)|\,dy
 &\le4|xz|^{-3/4}.
 \end{aligned} \tag{6}
$$

Let $u=\min(|x|,|z|)$ and $v=\max(|x|,|z|)$. For endpoints of the same sign the first average is bounded by the average over $[0,v]$, namely $4v^{-3/4}$. For opposite signs its numerator is at most $8v^{1/4}$ and the length is at least $v$. A nonzero central value occurs only for opposite signs, when it is at most $v^{-1}\le(uv)^{-3/4}$. In the last line of (6), equal signs give

$$
 \frac{2}{\sqrt{uv}(\sqrt u+\sqrt v)}\le(uv)^{-3/4}.
$$

For opposite signs the integrand vanishes on the joining interval. The two outside pieces give at most

$$
 \frac{2(u^{-1/2}+v^{-1/2})}{u+v}
 \le4u^{-1/2}/v\le4(uv)^{-3/4}.
$$

With one endpoint zero and the other of magnitude $v>0$, only the first estimate is needed. Its exact value is $4v^{-3/4}$.

Integrate these bounds against absolute values. The diagonal has product measure zero when either factor has a density. Hence $\mathcal B:X\times X\to X$ has norm at most 8, $T_{\pm1}$ have norm at most 8, and $T_0$ has norm at most 4. Reflection preserves the norm.

For $g=\mathcal B(f_1,f_2)$ put $P=\|f_1\|_X\|f_2\|_X$. We may also use a point mass at either endpoint with cost 1 in place of either density, provided we do not take two coincident atoms. Integrating the central value and the difference in (6) gives a decomposition $g=A+w$ on $[-1,1]$ with

$$
 |A|\le P,\qquad \int_{-1}^1 |y|^{-3/2}|w(y)|\,dy\le4P .
$$

All changes of order follow from the same bounds and Tonelli applied to absolute values. For even $s=2n$, substituting $y=\pm e^{-t}$ in the two halves yields

$$
 g_s=\frac{2A}{s+1}+\widehat v(s),\qquad
 v(t)=e^{-t}\big(w(e^{-t})+w(-e^{-t})\big),\qquad
 \|v\|_\beta\le4P . \tag{7}
$$

We use (7) only with nonzero atomic endpoints. The term involving $T_0$ will be kept separate.

## 4. A signed measure solving the recurrence

### A right inverse up to one constant

On $X$ put

$$
 (Vg)(y)=\frac1{(1-y)^2}\int_y^1(1-x)g(x)\,dx,\qquad S=I-2V.
$$

Kernels here are used almost everywhere. For $-1\le x<1$, the column of $V$ at $x$ has integral $(1+x)/2\le1$. Its density is at most 2 on $|y|\le1/2$, since on its support $x\ge y$. Outside this interval the weight is at most 2. As the integral of the weight over $[-1,1]$ is 8, we have $\|V\|\le18$ and $\|S\|\le37<100$.

The density of $T_1$ in the column at $x$ is $\mathbf1_{\{x<y<1\}}/(1-x)$. The kernel of $T_1 V$ is therefore

$$
 (1-x)\int_{-1}^{\min(x,y)}(1-z)^{-3}\,dz
 =\frac{1-x}{2(1-\min(x,y))^2}-\frac{1-x}{8}.
$$

Subtracting twice this kernel from the kernel of $V+T_1$ gives $(1-x)/4$ for either ordering of $x,y$. Consequently

$$
 (I-2T_1)Sg=g+kU_{-1,1},\qquad k=\int_{-1}^1(x-1)g(x)\,dx . \tag{8}
$$

The factor of two uses that the uniform probability on $[-1,1]$ has density $1/2$.

### A contraction

Take $a<1$ sufficiently close to 1 that

$$
 b=\frac{1/a-1}{2}\in(0,10^{-10}),\quad
 r=1+2b,\quad c=\frac1{1+b},\quad R=10^5b .
$$

We seek $M=c\delta_1+f$ where $f\in X$ and $\|f\|_X\le R$. Define

$$
 \begin{aligned}
 G(f)={}&(1+b)\mathcal B(f,f)+b\mathcal B(Jf,f)\\
 &+bc(T_{-1}f+T_1Jf+c U_{-1,1})-2bT_0(c\delta_1+f).
 \end{aligned}
$$

At the zero function, $\|SG(0)\|_X\le100(8bc^2+8bc)\le1600b$. On the closed ball of radius $R$ the Lipschitz constant of $SG$ is at most

$$
             100\big(16(1+2b)R+24b\big)<\tfrac12 .
$$

Indeed each bilinear difference splits into two terms, each involving one difference and one input of norm at most $R$. The other terms cost at most $16bc+8b$ before applying $S$. Since $1600b+R/2<R$, the map preserves the ball. Completeness gives a fixed point $f=SG(f)$.

Expand (8) for this fixed point. In $\mathcal B(M,M)$ the atom term has coefficient $c^2$ and the cross term is $2cT_1 f$. Since $(1+b)c=1$, we obtain

$$
 M+2bT_0 M=(1+b)\mathcal B(M,M)+b\mathcal B(JM,M)+kU_{-1,1}. \tag{9}
$$

The first moment $M_1\ge c-R>0$. Taking first moments in (9) gives $(1+b)M_1=(1+b)M_0M_1$, because the reflected pair and the uniform probability have zero first moment. Thus $M_0=1$. Taking masses now gives $k=0$.

Multiply the $j$th moment equation by $a(j+1)$. By (5), the left coefficient becomes $1+aj$ and the right coefficients are $a(1+b+b(-1)^i)=b_i$. Thus the moments satisfy (4) with initial values $1,M_1$. Uniqueness from the endpoint calculation in Section 2 gives

$$
                         M_j=m_j M_1^j,\qquad \rho=1/M_1>0 .
$$

The scale $\rho$ need not be evaluated.

## 5. Isolating the slow exponential

The right side of (9) has just one atom, $c\delta_1$. By (7), the remaining even moments are $C/(s+1)+\widehat v(s)$, where both $|C|$ and $\|v\|_\beta$ are at most

$$
 16R+8(1+2b)R^2+bc(16R+8c)\le64R .
$$

Here the three groups of terms are $2T_1f$, the two quadratic terms and the remaining terms containing atoms. For the density moments $f_s$ we obtain

$$
 \left(1+\frac{2b}{s+1}\right)f_s=\frac{C-2bc}{s+1}+\widehat v(s)
 \qquad(s=0,2,4,\ldots).
$$

For any density $v$ with finite weighted norm and $0<\lambda<\beta$ define

$$
 (P_\lambda v)(t)=\int_t^\infty e^{\lambda(u-t)}v(u)\,du\qquad(t\ge0).
$$

Integrating first over $0\le t\le u$ gives

$$
 \|P_\lambda v\|_\beta\le\frac{\|v\|_\beta}{\beta-\lambda},
 \qquad
 \widehat{P_\lambda v}(s)=\frac{\widehat v(-\lambda)-\widehat v(s)}{s+\lambda}
 \quad(s\ge0). \tag{10}
$$

The first bound also justifies absolute Fubini in the second identity.

As $r=1+2b$, set

$$
 d=C-2bc-2b\widehat v(-r),\qquad h=v+2bP_r v .
$$

Using (10) we get $f_s=d/(s+r)+\widehat h(s)$ at every even index, including zero. Since $\|v\|_\beta\le64R<1$ and $2b/(\beta-r)<1$,

$$
 |d|\le68R<1/16,\qquad \|h\|_\beta\le128R<1/16 .
$$

Adding back the atom gives (1), in particular $D(0)=1$. This construction only requires a signed measure solving (9).

## 6. Dividing by the interpolating function

We need the reciprocal of $D$, with enough control to preserve positivity after multiplication by the gamma ratio. The small term $d/(s+r)$ must first be removed exactly.

We have $c\ge3/4$, $|r-1|\le1/8$. The function

$$
                       (r-\lambda)(c+\widehat h(-\lambda))+d
$$

is continuous on $[3/4,5/4]$ by dominated convergence. The factor in parentheses exceeds $11/16$, and the endpoints are each at least $1/8$ from $r$. Thus the signs are opposite. Choose a zero $\lambda$ in the interior. Then $|\lambda-r|\le2|d|<1/8$. This argument also covers $d=0$.

Put $k=h+(\lambda-r)P_\lambda h$. By (10) and the choice of $\lambda$,

$$
 \begin{aligned}
 (s+\lambda)(c+\widehat k(s))
 &=(s+r)(c+\widehat h(s))+(\lambda-r)(c+\widehat h(-\lambda))\\
 &=(s+r)D(s) \qquad(s\ge0).
 \end{aligned}
$$

Also $\|k\|_\beta\le(1+|\lambda-r|/(\beta-\lambda))\|h\|_\beta\le2\|h\|_\beta<1/8$. In particular $D(s)>0$ for $s\ge0$.

Extend the densities by zero to negative arguments and now use $*$ for convolution on $\mathbb R$. The weight $e^{\beta t}$ is multiplicative under addition, so Fubini gives $\|f*g\|_\beta\le\|f\|_\beta\|g\|_\beta$ for these densities. The series

$$
             \eta=\sum_{j\ge1}(-k/c)^{*j}
$$

converges absolutely in weighted $L^1$, with
$\|\eta\|_\beta\le\|k\|_\beta/(c-\|k\|_\beta)\le4\|h\|_\beta<1/4$.
Taking transforms and summing the geometric series gives

$$
          \frac1{D(s)}=\frac{s+r}{s+\lambda}\frac{1+\widehat\eta(s)}{c}
          \qquad(s\ge0). \tag{11}
$$

## 7. Realizing the quotient by a probability law

Let $\mu=2/a$. Applying $\Gamma(x+1)=x\Gamma(x)$ twice in the numerator and once in the denominator yields

$$
 \frac{\Gamma(1+as)}{\Gamma(1+s/2)}\frac{s+r}{s+\lambda}
 =\underbrace{\frac{\Gamma(3+as)}{2\Gamma(2+s/2)}}_{G(s)}
        \frac{s+2}{a^2(s+\lambda)(s+\mu)} . \tag{12}
$$

The precise value $r=1/a$ in (1) makes this cancellation possible.

### The gamma factor

For $j\ge0$ set $u_j=(3+j)/a$ and $v_j=2(2+j)$. We have $1<u_j\le v_j$ because $3/4\le a\le1$. For $s\ge-1$,

$$
 \frac{1+s/v_j}{1+s/u_j}=
 \frac{u_j}{v_j}+\left(1-\frac{u_j}{v_j}\right)\frac{u_j}{u_j+s}.
$$

This is the Laplace transform of the mixture of a point mass at zero and an exponential law of rate $u_j$ with the indicated probabilities. Take independent variables with these laws for $0\le j\le N$ and add the constant $(1/2-a)\log N$ to their sum, $N\ge1$. Write $\nu_N$ for the resulting law. Euler’s limit formula for the gamma function, applied to the ratios at $3+as,3$ and $2+s/2,2$, gives

$$
 \int_{\mathbb R}e^{-sy}\,d\nu_N(y)
 =N^{(a-1/2)s}\prod_{j=0}^N\frac{1+s/v_j}{1+s/u_j}\longrightarrow G(s)
 \qquad(s\ge-1).
$$

The bounds at $s=\pm1$ give tightness, since $e^{|y|}\le e^y+e^{-y}$. Take a weakly convergent subsequence with limit $\nu$.

For any $s\ge0$ put $F(y)=e^{-sy}$. The difference between $F$ and $\min(F,M)$ is at most $F^2/M$ for $M>0$. The truncated function is bounded and continuous. Passing to the subsequence gives

$$
 G(s)-G(2s)/M\ \le\ \int\min(F,M)\,d\nu\ \le\ G(s).
$$

By monotone convergence $\int F\,d\nu=G(s)$. The subsequence was chosen before $s$, so one law works for every $s\ge0$.

### The rational factor absorbs the signed correction

Let $\theta=(2-\lambda)/(\mu-\lambda)$ and

$$
 f_\star(t)=\mathbf1_{\{t>0\}}
       \big(\theta e^{-\lambda t}+(1-\theta)e^{-\mu t}\big).
$$

Since $\lambda<5/4$, $2\le\mu\le8/3$ and $\lambda+\mu<4$, we have $1/2\le\theta\le1$. Direct integration gives

$$
 \widehat f_\star(s)=\frac{s+2}{(s+\lambda)(s+\mu)}.
$$

On $t>0$ the density is between $\tfrac12 e^{-\lambda t}$ and $e^{-\lambda t}$. Thus for all real $t$ and $u\ge0$,

$$
 f_\star(t-u)\le 2e^{\lambda u}f_\star(t),\qquad
 |(\eta*f_\star)(t)|\le2\|\eta\|_\beta f_\star(t).
$$

In particular $g=(f_\star+\eta*f_\star)/(a^2 c)$ is nonnegative and integrable.

Convolve the measure of density $g$ with $\nu$. By (11) and (12) its transform is exactly (2) and is finite for all $s\ge0$. Its mass at transform argument zero is 1 because $D(0)=1$. Take $Y$ with this probability law. It may have either sign.

## 8. Identification of the Gaussian limit

Take $Y$, the fair sign $\varepsilon$ and the unit-start walk mutually independent. The variable $\xi=\varepsilon e^{-Y}/(\rho\sqrt2)$ has all positive absolute moments finite by (2). Write $L=\xi W$. Its odd moments vanish by symmetry. For $n\ge0$ equations (1) and (2) give

$$
 \begin{aligned}
 \mathbb E L^{2n}
 &=\frac{\mathbb E W^{2n}}{2^n\rho^{2n}}
   \frac{\Gamma(1+2an)}{\Gamma(1+n)D(2n)}
 =\frac{(2n)!}{2^n n!}.
 \end{aligned}
$$

For every real $t$, monotone convergence applied to the even powers gives $\mathbb E\cosh(tL)=\exp(t^2/2)$. Since $e^{|tL|}\le2\cosh(tL)$, both exponential moments are finite. Symmetry gives $\mathbb E e^{tL}=\exp(t^2/2)$, so uniqueness of moment generating functions yields $L\sim\mathcal N(0,1)$.

Finally (4) gives $(2a-1)m_2=a$, and independence gives

$$
 \operatorname{Var}(\xi)
 =\frac1{\mathbb E W^2}
 =\frac{(2a-1)\Gamma(1+2a)}{2a}>0 .
$$

Use the law of $\xi$ for the independent innovation sequence in Section 1. The almost sure convergence there has exactly the centering and scaling of Theorem 3(iii), and any version of the almost sure limit has this same normal law. All smallness requirements above hold on a common interval to the left of 1. This proves the theorem. $\square$
