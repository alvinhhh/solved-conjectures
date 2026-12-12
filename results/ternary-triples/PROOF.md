# The mixed additive triple maximum in ternary vector spaces

[Result and prior work](README.md) · [Lean theorem](../../lean/JohnsonRavi.lean)

We prove the upper bound asked for in [Johnson and Ravi, Problem 7.1, p. 16](https://arxiv.org/pdf/2611.37848v1#page=16). We also give the construction from [Proposition 5.1](https://arxiv.org/pdf/2611.37848v1#page=13) for all feasible sizes.

## Reformulation

Let $V$ be a vector space of order $N=3^n$ over $\mathbb{F}_3$, and let $A,B\subseteq V$ have sizes $s,t$. We count ordered triples $(v,x,y)\in A\times B\times B$ with $x+v=y$. For each shift $v$ write

$$
 n_B(v)=|B\cap(B+v)|,\qquad L_B(v)=t-n_B(v),\qquad
 D(A,B)=\sum_{v\in A} L_B(v).
$$

The count is $\sum_{v\in A}n_B(v)=st-D(A,B)$. Over all shifts the sum is $t^2$ because each ordered pair in $B^2$ determines one shift.

For a positive integer $q$ put

$$
 E_q(t)=r(q-r)\quad(r=t\bmod q),\qquad
 U_q(t)=\min(q,\operatorname{dist}(t,3q\mathbb{Z})).
$$

For $s\ge2$ choose the power of three $\ell$ such that $\ell<s\le 3\ell$. Define

$$
 D_s(t)=E_\ell(t)+(s-\ell)U_\ell(t),\qquad D_0(t)=D_1(t)=0.
$$

We claim $D(A,B)\ge D_s(t)$, including $t=0,N$. At a scale boundary $s=\ell$ the formula still holds, since $E_\ell(t)=E_{\ell/3}(t)+(2\ell/3)U_{\ell/3}(t)$ for $\ell\ge3$, by the three intervals modulo $\ell$, and $E_1(t)=0$ on integers.

For $s\ge2$, $h=3\ell$ is the least power of three at least $s$. With $r=t\bmod h$ and $c=\max(0,r-\ell,2r-h)$, the formula equals

$$
 D_s(t)=sr-r^2+(h-s)c.
$$

Indeed the three ranges $0\le r\le \ell$, $\ell\le r\le2\ell$ and $2\ell\le r<3\ell$ give $(c,U_\ell(t))$ equal to $(0,r)$, $(r-\ell,\ell)$ and $(2r-3\ell,3\ell-r)$, respectively.

Thus the claimed bound gives the proposed maximum $s(t-r)+r^2-(h-s)c$. It is attained by taking shifts in a subgroup $H$ of size $h$, filling $\lfloor t/h\rfloor$ cosets and placing $r$ points in one additional coset if needed. Inside $H$ take a subgroup $J$ of size $\ell$, filling its three cosets in succession until $r$ points have been chosen. A shift in $H\setminus J$ cycles the three cells. Each transition has a full or empty endpoint, since at most one cell is partially filled. In either orientation the three ranges above give $0$, $r-\ell$ or $\ell+2(r-2\ell)$ pairs within these $r$ points, respectively. This is exactly $c$. Include $J$ in $A$ and take any $s-\ell$ other shifts in $H$. The full cosets contribute $s(t-r)$. In the last coset the total over $H$ is $r^2$ and the omitted shifts account for $(h-s)c$, proving attainment. When $r=0$, no further coset is needed, even at $t=N$.

## Induction on dimension

For $s=0$ the empty shift set gives both count and loss zero. For $s=1$ loss is nonnegative, and $A=\{0\}$ gives loss zero and count $t$. In both cases any $B$ of size $t$ works, including in dimension zero.

We induct on the order of the space for all admissible sizes simultaneously. For $s=2,3$, a nonzero shift has positive integral loss whenever $3\nmid t$ by its three-element cycles. There are at least $s-1$ such shifts. The resulting bound is $s-1$ when $3\nmid t$ and zero otherwise, as required.

Assume $s>3$. At $N=h$ every shift contributes at least $\max(0,t-\ell,2t-h)$ pairs. Indeed a nonzero shift contributes $\binom{j}{2}$ on a cycle with $j$ points, at least $j-1$ and $2j-3$, and the zero shift contributes $t$. Subtract the contributions of the $h-s$ omitted shifts from $t^2$. This proves the claim at this dimension, also for $t=N$.

We may now assume $N\ge9\ell$. Replacing $B$ by its complement changes $n_B(v)$ to $N-2t+n_B(v)$, preserving every loss. Since $3\ell\mid N$, the residues for $N-t$ negate those for $t$ modulo $\ell$ and $3\ell$, preserving $D_s(t)$. Hence take $t\le N/2$. Recursive calls may still use arbitrary second-set sizes. For $t\le \ell$ use the trivial bound $\sum_A n_B\le t^2$.

### Projection for $\ell<t\le2\ell$

Write $x=t-\ell$. Suppose, for a contradiction, that

$$
 C=\sum_{v\notin A}n_B(v)<(3\ell-s)x.
$$

Pick a nonzero $v$ minimizing $b=n_B(v)$. This minimum is also a global minimum since $n_B(0)=t$. Consequently

$$
 b\le C/(N-s)<(3\ell-s)x/(N-s)\le x/4.
$$

The last inequality follows from $N-s-4(3\ell-s)=N-9\ell+3(s-\ell)\ge0$. Project modulo the line spanned by $v$ into a space of order $N/3$. Denote the images by $A',B'$ and their sizes by $s',t'$. A line with $j$ points loses $(j-1)_+\le\binom{j}{2}$ points in projection, so $t'\ge t-b>\ell$.

We can apply induction in the quotient to infer

$$
 \sum_{w\notin A'} n_{B'}(w)\ge (3\ell-s')(t'-\ell).
$$

For $s'\ge \ell$ this is exactly the formula, using the scale boundary identity at equality. Since $s'\ge s/3>\ell/3$, only the range $\ell/3<s'<\ell$ remains. Since $t'$ lies between $\ell$ and $2\ell$, the target is equivalent to a loss of at least $E_\ell(t')-(\ell-s')\ell$. The inductive bound on loss is $E_\ell(t')-(\ell-s')U_{\ell/3}(t')\ge E_\ell(t')-(\ell-s')\ell$, which gives the stated inequality.

Choose one representative in $B$ for each point of $B'$. Lifting both endpoints injects each ordered pair counted on the left above into $B^2$. Its difference projects outside $A'$ by linearity. In addition there are $3s'-s$ omitted shifts projecting inside $A'$, each contributing at least $b$. Hence

$$
 C\ge(3\ell-s')(x-b)+(3s'-s)b
 =(3\ell-s)x+(s-s')(x-4b)+3(s-\ell)b\ge(3\ell-s)x.
$$

The last step uses $s'\le s$, $s\ge \ell$ and $4b\le x$, proved above. This contradiction proves the projection case.

### Hyperplane reduction for $2\ell<t\le N/2$

Let $H$ be a linear hyperplane maximizing $|A\cap H|=s-b$. The Fourier bound

$$
 D(A,B)\ge \tfrac32 b\, t(1-t/N)
$$

follows by expanding the indicator of $B$ in the orthonormal character basis (counting measure). With $c_\chi=N^{-1/2}\sum_{x\in B}\overline{\chi(x)}$, Parseval applied to the difference of the indicator and its translate gives $L_B(v)=\sum_\chi |c_\chi|^2(1-\Re\chi(v))$. A nonconstant character has a hyperplane as kernel, and $1-\Re\chi(v)$ equals $3/2$ off that kernel. The squared coefficients away from the constant character sum to $t-t^2/N$.

Use normalized variables

$$
 T=t/\ell,\quad M=N/\ell,\quad p=(s-\ell)/\ell,\quad d=b/\ell,\quad K=\tfrac32 T(1-T/M).
$$

Write $E(y)=\operatorname{frac}(y)(1-\operatorname{frac}(y))$, $u(y)=\min(1,\operatorname{dist}(y,3\mathbb{Z}))$, and $w(y)=\min(1/3,\operatorname{dist}(y,\mathbb{Z}))$. A counterexample must satisfy

$$
 0\le p\le2,\qquad 0\le d\le (E(T)+pu(T))/K. \tag{1}
$$

Here $K\ge7/3$ by monotonicity in $M$ and in $T$ up to $M/2$, since $M\ge9$ and $2<T\le M/2$. In particular $1+p-d\ge1-1/(4K)>1/3$. Thus the shift count $s-b$ in $H$ is above $\ell/3$.

Translate each of the three cosets back to $H$, preserving shifts from $A\cap H$. Write $x_i$ for the three $B$ slice sizes divided by $\ell$, and $R=\max x_i-\min x_i$. Applying induction to the shifts in $H$ separately on each slice and dividing by $\ell^2$ gives at least

$$
 \sum_i E(x_i)+(p-d)_+\sum_i u(x_i)-(d-p)_+\sum_i w(x_i).
$$

For $s-b>\ell$ this uses scale $\ell$. For $\ell/3<s-b\le \ell$ use scale $\ell/3$ and the boundary identity at $\ell$. The lower-scale coefficient is $U_{\ell/3}(\ell x_i)/\ell=w(x_i)$. Each shift outside $H$ cycles the three slices and loses at least $\ell R$ points, by bounding its overlaps by the sum of the three pairwise minima of slice sizes. The total normalized cost of the outside shifts is at least $dR$. The following numerical lemma then gives $D(A,B)/\ell^2\ge E(T)+pu(T)=D_s(t)/\ell^2$.

## Numerical lemma

For $M\ge9$, $2<T\le M/2$, $x_1+x_2+x_3=T$, and (1), put

$$
 F=\sum_i E(x_i)-E(T),\quad U=\sum_i u(x_i),\quad W=\sum_i w(x_i),\quad u=u(T),\quad E=E(T)
$$

(where a function with an argument retains its previous meaning). Then

$$
 F+(p-d)_+ U-(d-p)_+W+dR\ge pu. \tag{2}
$$

Both $E$ and $u$ as functions are subadditive. For $u$ use the triangle inequality for distance to $3\mathbb{Z}$ and then cap at one. For $E$ this follows by adding two fractional parts, with excess twice their product if their sum is at most one and twice the product of their complements otherwise. Thus $F\ge0$, $U\ge u$, and also $W\le1$ since $w\le1/3$.

The two regions $d\le p$ and $d\ge p$ in (1) are polygons on each of which (2) is affine in $(p,d)$. The vertices at $d=0$ are settled by subadditivity. Since the upper bound for $d$ has slope $u/K<1$ and lies below 2 at $p=2$, the remaining vertices are $(0,E/K)$, $(E/(K-u),E/(K-u))$ and $(2,(E+2u)/K)$. This list allows coincidences when $E=0$. Their inequalities are

$$
 \begin{array}{ll}
 P:&F\ge (E/K)(W-R),\\
 Q:&F\ge \frac{E}{K-u}(u-R),\\
 S:&F+(2-d)(U-u)\ge d(u-R),\qquad d=(E+2u)/K.
 \end{array}
$$

For $R\ge u$, Q and S hold, and P follows from $W\le1$ if $u=1$. If $u<1$ and $R\ge u$, P needs a separate argument, given below.

Choose an integer $m$ nearest to $T/3$ and a sign so that the three numbers $z_i=\pm(x_i-m)$ with the same sign have sum $\delta=|T-3m|\in[0,3/2]$. Their range is $R$. We retain the common signed integer offset when computing $U$, since $u$ has period three. Periodicity and evenness give $E(x_i)=E(z_i)$, $E(T)=E(\delta)$ and $u=\min(1,\delta)$. The variance sum $\sum_i(z_i-\delta/3)^2$ is one third of the sum of the three squared pairwise differences. The two adjacent gaps sum to $R$, so this variance sum is at most $2R^2/3$.

### The interval $0\le\delta\le1$

Here $u=\delta$, $E=\delta(1-\delta)$. For P with $R\ge\delta$, there is nothing to prove if $R\ge1$. Otherwise every $z_i$ is between $-1$ and $1$. Let $a=\sum_i(-z_i)_+$. Then $W\le\delta+2a$ and

$$
 F=\delta^2-\sum_i z_i^2+2a.
$$

If there are negative values, pair opposite signs and cancel the smaller magnitude from each entry until all values are nonnegative. Cancelling $c$ from a positive value $y$ and a negative value $-z$ lowers the sum of their $E$ values by $2c(1-y-z+c)$. This alone gives $F\ge2a(1-R)$, since the range never increases, the cancelled mass totals $a$ and the final excess is nonnegative by subadditivity. If $1-R\ge E/K$, use $W-R\le2a$. Otherwise $R-\delta>1-\delta-E/K\ge E/K$ since $K\ge2$. If $W>R$, then $2a\ge W-\delta>E/K$, so use $W-R\le1-R$. This finishes P for $R\ge\delta$.

Now assume $R<\delta$. Again $-1\le z_i\le1$, with $a=\sum_i(-z_i)_+$, and the variance estimate gives

$$
 F\ge\tfrac23(\delta^2-R^2)+2a.
$$

This proves P and Q since $W\le\delta+2a$ and $E/K\le E/(K-\delta)\le3\delta/7$.

For S we have $d=\delta(3-\delta)/K\le6/7$. If $3\mid m$, then $T\ge8$ (as $T>2$), so $K\ge3T/4\ge6$ and $d\le\delta/2$. The variance estimate suffices. Otherwise $u(x_i)\ge 1-|z_i|$, giving $U\ge3-\delta-2a$. In fact $U\ge3-\delta-a$ since, for one orientation, $u(x_i)=1-(z_i)_+$, and for the other it is $1-(-z_i)_+$. At most one $z_i$ can be negative since $R<\delta$. Hence $a\le(2R-\delta)_+/3\le\delta/3$ and $U-\delta\ge 2/3$. Consequently

$$
 F+(2-d)(U-\delta)-d(\delta-R)
 \ge \tfrac23(\delta^2-R^2)+\tfrac{16}{21}-\tfrac67(\delta-R)\ge0.
$$

The last quadratic is concave in $R$. At $R=\delta$ the value is $16/21$ and at $R=0$ it is at least $16/21-27/98>0$ by completing the square.

### The interval $1<\delta\le3/2$

Here $u=1$, $e=\delta-1\in(0,1/2]$, $E=e(1-e)$. We need only consider $R<1$. Since $T>2$ and $\delta>1$, necessarily $T>4$, so $K\ge10/3$ by monotonicity on $[4,M/2]$ and $M\ge9$.

We first show $F\ge E(1-R)/2$. We may bring all three $z_i$ into $[0,1]$ by transferring mass from the largest to the smallest until a negative minimum becomes zero or a maximum above one becomes one. There is at most one entry outside $[0,1]$ by the sum and range bounds. The transfer stays within these respective intervals for the other endpoint, since for a minimum $-a<0$ the maximum is at least $(\delta+a)/2>a$, and for maximum $1+b>1$ the minimum is at most $(\delta-1-b)/2<1-b$. Along either transfer the derivative of the sum of their two E values is twice their current difference minus two, hence nonpositive on the interior of the transfer. Continuity covers the endpoints. The range cannot increase. Thus it suffices to prove the estimate after the transfer, using the new range.

Order the resulting numbers as $a\le y\le1-b$. Then $1-R=a+b$, $e=y+a-b$, and

$$
 F/2=b(1-y)+ay-ab\ge [b(1-y)+ay]/2.
$$

The inequality follows from $b(1-y)+ay\ge2\sqrt{ab\,y(1-y)}\ge2ab$, using $a\le y$ and $b\le1-y$. Since $e\le2y$ and $1-e\le2(1-y)$, this gives $F\ge(a+b)\min(e,1-e)/2\ge(a+b)E/2$. This proves P and Q because $W\le1$ and $K-1\ge2$.

For S return to the original numbers. For every real $z$ we have $E(z)\ge z-z^2$. The variance estimate now gives

$$
 F\ge \tfrac23(1-R^2)-\tfrac23 e(1-e).
$$

We also have $U\ge1+2e/3$. To see this, put $a=\sum(-z_i)_+$ and $b=\sum(z_i-1)_+$. The sum and range conditions give $a\le(2-\delta)/3$, $b\le e/3$, with at most one nonzero. When $3\mid m$, $u(x_i)$ is the absolute value of $z_i$ capped at one (the $z_i$ lie in $[-1/3,7/6]$), so $U\ge\delta-b$. Otherwise, for one orientation $u(x_i)\ge1-(z_i)_+$ and hence $U\ge3-\delta-a\ge1+2e/3$. For the other orientation $u(x_i)\ge1-(-z_i)_+-(z_i-1)_+$ and $U\ge3-a-b$.

Finally $d\le3/5+3e/10$ and $d\le27/40$. Therefore

$$
 F+(2-d)(U-1)-d(1-R)
 \ge (2/3-d)(1-R)+\tfrac23(1-d)e
 \ge \min(0,1/15-3e/10)+13e/60\ge0,
$$

using $0\le e\le1/2$. This proves S, finishes the numerical lemma and completes the induction.
