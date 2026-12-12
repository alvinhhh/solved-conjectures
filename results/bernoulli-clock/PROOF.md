# Bernstein coefficients of the Bernoulli clock

[Overview and prior work](README.md) · [Degree-preserving positivity](POSITIVITY.md) · [Finite checks](verify.py)

For Question 3.8, the exact answer is in (2) and the table below. Sections 5–6 determine the maximizing indices. The estimate (3) is an additional asymptotic refinement.

## 1. Statements

Let $b_0=1$ and, for $n\ge1$, define $b_n$ by $b_n'=b_{n-1}$
and $\int_0^1 b_n(x)\,dx=0$. Thus $b_n(x)=B_n(x)/n!$ in the
notation of El Maazouz and Pitman [1], with $B_r=B_r(0)$ and
$B_1=-1/2$. In particular $b_2(x)=(x^2-x+1/6)/2$.
Write
$$
 P_{m,k}(x)=\binom mk x^k(1-x)^{m-k},\qquad
 b_n(x)=\sum_{k=0}^m a_{n,m,k}P_{m,k}(x),\qquad m\ge n\ge1.
$$
These polynomials form a basis by their distinct orders of vanishing at
zero. The density basis in [1] is $f_{k+1:m+1}=(m+1)P_{m,k}$.
In the clock notation $\delta_{i:2n}=1/(2n)-\Pr(I_n=i)$, where
$I_n$ is the final rank reached by the clock. Equivalently, take a
uniform word with two copies of each letter $1,\ldots,n$, start just
before its first position, and visit the next occurrence of each letter
in increasing order, wrapping around as necessary. The final position
is $I_n$.

**Theorem 1 (Conjecture 3.6).** Put $q=k/m$ and
$\theta_n(q)=2\pi q-n\pi/2$. For $m=n$ or $m=2n-1$, uniformly in
$0\le k\le m$,
$$
 (2\pi)^n(a_{n,m,k}-b_n(q))
 =-\frac{4\pi^2}{m}q(1-q)\cos\theta_n(q)+O(m^{-2}). \tag{1}
$$
In particular, for $m=2n-1$ the left side is exactly
$2n\pi^n\delta_{k+1:2n}-(2\pi)^n b_n(k/(2n-1))$.
The maximum absolute difference in Conjecture 3.6 is $\Theta(1/n)$.
Consequently the suggested geometric decay below that conjecture
cannot hold asymptotically.

**Theorem 2 (Question 3.8).** For $n\ge1$ the greatest multiplier for
which $1-c_nb_n$ has nonnegative degree-$n$ Bernstein coefficients is
$$
 c_n=\frac{n!}{\displaystyle\max_{0\le k\le n}
                 \sum_{j=0}^k\binom kj B_{n-j}}. \tag{2}
$$
With $w_0=1/4$, $w_1=w_3=3/16$ and $w_2=0$,
$$
 c_n=\frac{(2\pi)^n}{2}
       \left(1-\frac{2\pi^2 w_{n\bmod4}}n+O(n^{-2})\right). \tag{3}
$$
In fact the maximum in (2) can be evaluated at the following single
index. Sections 2–4 prove (1)–(3). Sections 5–6 locate the exact
maximizers using symmetric sums of the Bernstein coefficients.

| Degree | One maximizing index |
|---|---:|
| $1$ | $1$ |
| $4t$, $t\ge1$ | $2t$ |
| $4t+1$, $t\ge1$ | $3t$ |
| $4t+2$, $t\ge0$ | $0$ |
| $4t+3$, $t\ge0$ | $t+1$ |

The listed maximizer is unique except when $n\equiv2\pmod4$.
In that class the maximizers are $0,n$ for $n=2$ and
$0,1,n-1,n$ for $n\ge6$, and $c_n=n!/B_n=(2\pi)^n/(2\zeta(n))$,
where $\zeta(n)=\sum_{h\ge1} h^{-n}$.

## 2. Normalizations and Fourier estimate

Write $(s)_j=s(s-1)\cdots(s-j+1)$ with $(s)_0=1$.
The binomial theorem gives
$\sum_k (k)_j P_{m,k}(x)=(m)_j x^j$ for $0\le j\le m$.
Taylor expansion at zero therefore gives
$$
 a_{n,m,k}=\sum_{j=0}^n\frac{b_{n-j}(0)}{j!}R_j,\qquad
 R_j=\frac{(k)_j}{(m)_j}. \tag{4}
$$
This is (3.8) of [1] after changing basis normalization. Proposition 3.9,
equation (3.7) of [1], says precisely
$\delta_{k+1:2n}=2^n a_{n,2n-1,k}/(2n)$.

For completeness the clock identity also follows directly. Assign each
letter two independent uniform points on the circle $[0,1)$, with all
pairs independent. The order of their labels is a uniform word independent
of the ordered point locations, by permutation symmetry. Conditional on
the final rank, the final point thus has the corresponding order-statistic
density $2nP_{2n-1,k}$ for rank $k+1$ (choose the $k$ smaller points).
Each clockwise displacement, conditional on the past, has the density
$2(1-x)=1-2b_1(x)$ of the smaller of two independent uniforms.
Hence the final density is its $n$-fold circular convolution.

For an integer $h\ne0$, integration by parts gives
$\widehat b_r(h)=-(2\pi i h)^{-r}$ for $r\ge1$, with Fourier kernel
$e^{-2\pi i h x}$. Indeed $b_1(x)=x-1/2$ and
$b_r(1)=b_r(0)$ for $r\ge2$ by integration of $b_{r-1}$.
The constant Fourier coefficients vanish for $r\ge1$.
Independence multiplies the Fourier coefficients of the displacement
densities, since the Fourier kernel is unchanged by integer shifts.
The final density thus has constant coefficient one and coefficients
$2^n(2\pi i h)^{-n}$ for $h\ne0$, exactly those of $1-2^n b_n$.
Uniqueness here and below
follows, for example, by convolution with the Fejér kernels
$N^{-1}|\sum_{j=0}^{N-1}e^{2\pi i jx}|^2$.
They have integral one and are $O(1/N)$ uniformly off any neighborhood
of zero on the circle by the geometric sum formula. Their convolutions
therefore converge at every continuity point of a bounded piecewise
continuous function, whereas all convolutions vanish if all Fourier
coefficients vanish. Thus on $(0,1)$,
$$
 2n\sum_{k=0}^{2n-1}\Pr(I_n=k+1)P_{2n-1,k}(x)=1-2^n b_n(x).
$$
Comparing coefficients, using $1=\sum_kP_{2n-1,k}$, yields the
claimed identity, including both endpoint coefficients.

For $r\ge2$ absolute convergence gives, on the closed interval,
$$
 F_r(x):=(2\pi)^r b_r(x)
   =-2\sum_{h\ge1}h^{-r}\cos(2\pi h x-r\pi/2)
   =-2\cos\theta_r(x)+E_r(x),\qquad |E_r|\le6\,2^{-r}. \tag{5}
$$
Indeed $\sum_{h\ge2}h^{-r}\le 2^{-r}+\int_2^\infty t^{-r}dt$.
This is also the classical Fourier series [2]. In particular
$|F_r(x)|\le4$ for every $r\ge0$, including $F_0=1$ and
$F_1=2\pi(x-1/2)$.

## 3. Uniform comparison and the rate

Draw $j$ times independently from $m$ labels, $k$ of them marked.
Let $A$ mean that all draws are marked and $C$ that some pair agrees.
Conditional on no collision the probability of $A$ is $R_j$, so
$$
 R_j-q^j=R_j\Pr(C)-\Pr(A\cap C).
$$
This gives $|R_j-q^j|\le\Pr(C)\le L_j/m$ with $L_j=\binom j2$.
For $2\le j\le m$, a specified pair agrees with probability $1/m$,
and agrees with all draws marked with probability $q^{j-1}/m$.
Two distinct pair equalities have joint probability $1/m^2$, even
when they share a draw. The first two inclusion-exclusion bounds yield
$$
 \left|\Pr(C)-L_j/m\right|\le\binom{L_j}2/m^2,\qquad
 \left|\Pr(A\cap C)-L_jq^{j-1}/m\right|\le\binom{L_j}2/m^2.
$$
Replacing $R_j$ in $R_j\Pr(C)$ by $q^j$ costs at most $L_j^2/m^2$.
Consequently
$$
 \left|R_j-q^j+\frac{L_j}{m}q^{j-1}(1-q)\right|
 \le\frac{L_j^2+2\binom{L_j}2}{m^2}. \tag{6}
$$
No estimate deteriorates when $\Pr(C)$ is close to one.

Subtract the Taylor expansion of $b_n(q)$ from (4). The terms of
orders zero and one cancel. Since
$\sum_{j\ge2}(2\pi)^j L_j^2/j!<\infty$, the scaled sum of the
remainders in (6) is $O(m^{-2})$ with an absolute constant. For
$m\ge n\ge2$ the first correction sums exactly to
$$
 (2\pi)^n(a_{n,m,k}-b_n(q))
 =-\frac{q(1-q)}{2m}(2\pi)^n b_{n-2}(q)+O(m^{-2}). \tag{7}
$$
For $n\ge4$ in (5), $\theta_{n-2}=\theta_n+\pi$, so the leading term of
$F_{n-2}$ is $+2\cos\theta_n$. This proves (1), since
$2^{-n}/m=O(m^{-2})$ for the two specified degrees.
For even $n$ choose the grid point nearest $1/2$ and for odd $n$ the
point nearest $1/4$. In each case $|\cos\theta_n|$ tends to one and
$q(1-q)$ stays bounded below. This proves the lower bound of order
$1/m$ as well as the uniform upper bound, establishing Theorem 1.

## 4. Optimizing on the grid

Since $\sum_kP_{n,k}=1$, the coefficients of $1-cb_n$ are
$1-ca_{n,n,k}$. The coefficients of $b_n$ sum to zero because
$\int_0^1P_{n,k}=1/(n+1)$ (by integration by parts), and they are
not all zero since $b_n^{(n)}=1$. Thus their maximum is positive and
its reciprocal is attained as the greatest admissible $c$. Equation
(4) with $m=n$ gives (2).

For $m=n$, (1) and (5) imply
$$
 (2\pi)^n a_{n,n,k}=f(q)+g(q)/n+O(n^{-2}),
 \quad f=-2\cos\theta_n,\qquad g=2\pi^2 q(1-q)f(q).
$$
According as $n\bmod4=0,1,2,3$, the sets $S$ of maximizers of $f$
on $[0,1]$ are $\{1/2\},\{3/4\},\{0,1\},\{1/4\}$.
On $S$, $g$ takes the common value $G=4\pi^2w_{n\bmod4}$.
For $d=\operatorname{dist}(q,S)$ there is an absolute $c>0$ such that
$2-f(q)\ge cd^2$. Indeed the quotient by $d^2$ extends to a positive
continuous function at each maximum with value $4\pi^2$, and there
are only four functions. Also $|g(q)-G|\le Ld$ for an absolute $L$.
It follows that
$$
 f(q)+g(q)/n\le2+G/n-cd^2+Ld/n
                 \le2+G/n+L^2/(4cn^2).
$$
Conversely a nearest grid point to any member of $S$ is within
$1/(2n)$ of it. The loss in $f$ there is $O(n^{-2})$ by Taylor's
theorem since the derivative vanishes, and the change in $g/n$ is
$O(n^{-2})$. Thus the maximum scaled coefficient is
$2+4\pi^2w_{n\bmod4}/n+O(n^{-2})$. Taking the reciprocal proves (3).

## 5. Exact maximizing indices

Let $T_{r,k}=r!a_{r,r,k}$ and $T_{0,0}=1$. Differentiating the
Bernstein expansion and using the integral condition gives
$$
 T_{r,k+1}-T_{r,k}=T_{r-1,k},\qquad
 \sum_{k=0}^r T_{r,k}=0\quad(r\ge1). \tag{8}
$$
Indeed $P'_{r,k}=r(P_{r-1,k-1}-P_{r-1,k})$ with out-of-range terms
zero, and $(r!b_r)'=r\,(r-1)!b_{r-1}$. The symmetry $T_{r,r-k}=(-1)^rT_{r,k}$ follows from
$b_r(1-x)=(-1)^r b_r(x)$ by induction using the defining conditions.
For odd $r\ge3$ both endpoints vanish by this symmetry and equality
of endpoint values.

For even $r\ge2$ set $\sigma_r=(-1)^{r/2+1}$. We claim that
$\sigma_r T_{r,k}$ decreases weakly up to the middle, with positive
first term and negative middle term. For $r=2$ the row is
$(1/6,-1/3,1/6)$. Suppose the claim holds for $r=2h$.
The sum of its signed terms with indices $0,\ldots,h-1$ is minus
half the signed middle term, hence positive. Every nonempty prefix of
those $h$ terms has positive sum, as its average is at least the
average of all $h$. By (8) and the zero left endpoint,
$\sigma_r T_{r+1,k}>0$ for $1\le k\le h$. Thus the next even row,
multiplied by $\sigma_{r+2}=-\sigma_r$, decreases up to the middle,
strictly after its first step. Symmetry and zero sum give the stated
endpoint and middle signs. This completes the induction and proves
the even entries in the table. Formula (5) at zero gives the asserted
zeta expression.

It remains to prove, with $t=\lfloor r/4\rfloor$, that
$$
 \sigma_r T_{r,t}>0>\sigma_r T_{r,t+1}\quad(r\ge2\text{ even}). \tag{9}
$$
Indeed by monotonicity these signs locate the sole change on the
left half of the even row. By (8), the next odd row multiplied by
$\sigma_r$ reaches its unique maximum on the left at $t+1$.
Its interior terms on this half are positive, and its right half is
the negative reflection. Thus for $r=4t+2$ the actual maximizing
index in row $r+1$ is $t+1$, and for $r=4t$ it is $r+1-(t+1)=3t$.
Row one is immediate.

## 6. The two signs by reflection

Here is a proof of (9) for all degrees using only finite sums. Set
$$
 E_h(j)=\sigma_{2h}T_{2h,j},\quad
 A_h(i)=\sum_{0\le j<i}E_h(j),\quad 0\le i\le h .
$$
We use the left half of each even row, including the middle. By §5,
$E_h$ is nonincreasing there, $E_h(0)>0>E_h(h)$,
$A_h(0)=0$ and $A_h(h)=-E_h(h)/2$. In particular $A_h$ is concave
on the integer interval and positive away from zero. Applying (8)
twice with the vanishing odd endpoint gives
$$
 E_h(i)-E_h(i+1)=A_{h-1}(i)
 \qquad(h\ge2,\ 0\le i<h).                                      \tag{10}
$$

We need two different reflections. Pairing indices of sum $h$
will give the positive sign. Pairing indices of sum $h+1$ will
give the negative sign.

### Reflection toward the middle

For each $h$,
$$
 A_h(h-i)\ge A_h(i)\quad(0\le i\le h/2),\qquad
 D_h(j)=E_h(j)+E_h(h-j)
 \ \text{is nondecreasing up to its middle}.                       \tag{11}
$$
The assertions are immediate for $h=1$. Assume the first for $h-1$.
By (10) the forward difference of $D_h$ at $j$ is
$A_{h-1}(h-1-j)-A_{h-1}(j)$, nonnegative for $j\le(h-1)/2$.
The shorter symmetric list
$E_h(j)+E_h(h-1-j)$, $0\le j\le h-1$, is also nondecreasing
up to its middle. Its forward difference for $j\le(h-2)/2$ is
$A_{h-1}(h-2-j)-A_{h-1}(j)$. This is nonnegative by concavity
on $[j,h-1-j]$ and the induction hypothesis at the endpoints.
The shorter list has total $2A_h(h)>0$. Removing equally many
terms from its two ends leaves a nonnegative sum because the average
cannot go down while terms remain. This sum is
$2(A_h(h-i)-A_h(i))$ after $i$ removals from each end.
This proves (11).

Fix $h\ge2$, put $A=A_{h-1}$, $c=E_h(0)$, $M=-E_h(h)$.
Summing (10) and using the zero sum of the full symmetric row gives
$$
 c+M=\sum_{i=0}^{h-1}A(i),\qquad
 (2h+1)c=\sum_{i=0}^{h-1}(2h-2i-1)A(i).                           \tag{12}
$$
In the second sum the paired weights at $i,h-1-i$ average to $h$.
The larger value of $A$ is at the smaller weight by (11). Thus
$(2h+1)c\le h(c+M)$ and
$$
 M-c\ \ge\ M/(h+1)\ >\ M/2^h.                                     \tag{13}
$$

### The positive sign

A binomial average of the half row has a useful exact value.
$$
 \sum_{j=0}^{h}\binom hj E_h(j)=2^{-h}E_h(h).                       \tag{14}
$$
To prove this, write $\mathcal B$ for the linear functional on
polynomials with $\mathcal B(x^i)=B_i$. Its reflection and duplication
identities are
$$
 \mathcal B(P(-1-x))=\mathcal B(P(x)),\qquad
 \mathcal B(P(2x)+P(2x+1))=2\mathcal B(P(x)).
$$
Indeed, apply both identities coefficient by coefficient to
$P(x)=e^{tx}$, using $\mathcal B(e^{tx})=t/(e^t-1)$.
The latter formal power series follows by integrating
$e^{tx}\sum_{i\ge0}b_i(0)t^i=\sum_{i\ge0}b_i(x)t^i$ over $[0,1]$.
For $P(x)=x^h(x+1)^h$, the two terms in the duplication identity
have equal images by reflection, since $P(-1-x)=P(x)$.
By (4), $T_{2h,j}=\mathcal B(x^{2h-j}(1+x)^j)$, so the binomial
sum for $T$ is
$\mathcal B(x^h(2x+1)^h)=2^{-h}\mathcal B(P(2x))=2^{-h}T_{2h,h}$.
This gives (14) after multiplication by the sign.

An alternative proof of (14) uses only the row recurrence (8), as in [the formal proof](../../lean/ClockDuplicate.lean). Define $U_0(f,i)=f(i)$ and $U_{k+1}(f,i)=U_k(f,i)+U_k(f,i+1)$. For $f_n(i)=T_{n,i}$ put
$$
 V_n(i)=2^{n-i}U_i(f_n,0)+2^i U_{n-i}(f_n,i).
$$
Repeated neighbor sums commute with first differences. Expanding one neighbor sum in each part gives
$V_{n+1}(i+1)-V_{n+1}(i)=V_n(i)$.
The endpoints of $V_{n+1}$ agree for $n\ge1$, since those of $f_{n+1}$ agree. Telescoping shows that $V_n$ has zero sum for $n\ge1$. At degree zero its only entry is $2$. Induction using the differences and row sums now gives $V_n=2f_n$. At $n=2h,i=h$, reflection gives equal neighbor sums in the two terms, and Pascal's rule expands each as the binomial sum in (14) before the sign is applied.

The binomial sum of $D_h$ is therefore $-2^{1-h}M$.
Its two endpoints contribute $2(c-M)<-2^{1-h}M$ by (13).
The internal weighted sum is positive, so the largest value,
$D_h(\lfloor h/2\rfloor)$ by (11), is positive. Since $E_h$
is nonincreasing, this proves $E_h(\lfloor h/2\rfloor)>0$.

### The negative sign

We prove by induction that
$$
 C_h(j)=E_h(j)+E_h(h+1-j)<0\qquad(1\le j\le h).                    \tag{15}
$$
The case $h=1$ follows from $E_1(1)<0$. For $h\ge2$ the
endpoint is $C_h(1)=c-M<0$ by (10) and (13). Toward the middle,
$$
 C_h(j+1)-C_h(j)=A(h-j)-A(j)
   =\frac12\sum_{i=j}^{h-1-j}D_{h-1}(i),\quad 1\le j<h/2 .
$$
The means of these nested central intervals are nondecreasing
by (11). Thus the differences can only pass from negative to
nonnegative, and the maximum of $C_h$ is at an endpoint or at
the middle. For even $h$ the two middle values coincide.

The middle value is $2(c-S)$, where
$$
 S=\sum_{1\le i<h/2} A(i)
   +\begin{cases}A(h/2)/2& h\text{ even},\\0&h\text{ odd}.\end{cases}
$$
For $1\le i<h/2$ the induction hypothesis gives
$$
 A(h-i)-A(i+1)
 =\frac12\sum_{j=i+1}^{h-1-i} C_{h-1}(j)\le0
$$
with the empty sum allowed. Concavity and $A(0)=0$ give
$A(i+1)\le (i+1)A(i)/i$. Pair $i$ and $h-i$ in the second
sum of (12), ignoring its zero term at $i=0$. Their contribution is
$$
 (2h-2i-1)A(i)+(2i-1)A(h-i)
 \ \le\ (2h-1/i)A(i)\ <\ (2h+1)A(i).
$$
For even $h$ the middle coefficient $h-1$ is strictly below
$(2h+1)/2$. Hence $c<S$, proving (15).
At the middle of (15) either the two indices coincide or the
larger is $\lfloor h/2\rfloor+1$. In both cases monotonicity gives
$E_h(\lfloor h/2\rfloor+1)<0$.

For $h=1$ the positive sign is $E_1(0)>0$. Together the two
signs give (9) with $r=2h$, completing the table.

## References

1. Yassine El Maazouz and Jim Pitman, [*The Bernoulli clock: probabilistic and combinatorial interpretations of the Bernoulli polynomials by circular convolution*](https://arxiv.org/pdf/2210.02027v2), arXiv:2210.02027v2 (2024), especially (1.2)–(1.7), pp. 8–10, Conjecture 3.6, Question 3.8 and Proposition 3.9, and pp. 11–13 for the insertion rule.
2. NIST Digital Library of Mathematical Functions, [§24.8(i), Fourier series](https://dlmf.nist.gov/24.8.i), equations 24.8.1–24.8.3.
