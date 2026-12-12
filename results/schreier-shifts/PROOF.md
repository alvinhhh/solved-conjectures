# Two finite transforms for Schreier counts

[Question and sources](README.md) · [Formal statement](../../lean/SchreierAnswer.lean) · [Coefficient calculator and checks](verify.py)

Let $p,q$ be positive integers. Write $S_n$ for the number of finite nonempty sets $F$ of positive integers satisfying

$$
\max F=n,\qquad q\min F\ge p|F|.
$$

Let $M_n$ count the sets with equality. This is the definition of *maximal* in [Chu and Vasseur](https://cs.uwaterloo.ca/journals/JIS/VOL29/Chu/chu27.pdf#page=14).

## The displayed question

If the sum $\sum_{i\ge1}c_i S_i$ has a value, it is constant in $n$. But $M_1\le1$ and $M_{3p+3q}\ge2$. To see the second inequality, take the integer interval $[3p,3p+3q]$ and delete either its second or its third element. The two resulting sets have size $3q$ and the required endpoints. Thus **there are no coefficients for the formula as printed**.

## Fixed shifts

Now consider the relation suggested by the surrounding question and Theorems 8 and 9. Can one sequence be computed from the other by a fixed linear combination of shifts?

Divide $p,q$ by their gcd and use $p,q$ below for the reduced pair. This leaves both counts unchanged. Let $E$ denote the forward shift and $\Delta=E-1$, so $(\Delta f)_n=f_{n+1}-f_n$. Choose $1\le b\le q$ and $a\ge0$ with

$$
pb=qa+1.
$$

For $q>1$ use the inverse of $p$ modulo $q$ in $[1,q-1]$. For $q=1$ use $b=1$ and $a=p-1$.

**Theorem.** At every $n\ge1$ both identities hold,

$$
\boxed{M=(1-E^a\Delta^b)S,}
\qquad
\boxed{S=\left(1+\sum_{r=1}^q E^{\lceil pr/q\rceil}\Delta^{r-1}\right)M.}
\tag{1}
$$

The coefficient of $E^j$ gives the multiplier of the input at $n+j$. Expanding each $(E-1)^k$ therefore supplies integers, zero past shift $p+q-1$. This bound follows from $a<p$, $b\le q$ and $\lceil pr/q\rceil\le p$. For example, at $p=2,q=3$ the rules are

$$
M_n=S_n-S_{n+1}+2S_{n+2}-S_{n+3},
\qquad
S_n=M_n+M_{n+1}-M_{n+3}+M_{n+4}.
$$

## How differences count slack

Define the slack of $F$ to be $q\min F-p|F|$. Let $F_r(n)$ count sets with maximum $n$ and slack at least $r$, for $r\ge0$. In particular $S_n=F_0(n)$ and $M_n=F_0(n)-F_1(n)$. For $h\ge0$ translation gives

$$
F_{qh+r}(n+h)=F_r(n).
\tag{2}
$$

Indeed every element counted on the left exceeds $h$, since $p|F|>0$. Subtracting $h$ from all elements and adding it back are inverse operations.

When $qn\ge r+p$,

$$
F_r(n+1)=F_r(n)+F_{r+p}(n).
\tag{3}
$$

Split the sets with maximum $n+1$ according to whether they contain $n$. If they do, delete $n+1$. This preserves the minimum and increases the slack by $p$. If they do not, replace $n+1$ by $n$. The minimum is unchanged except for a singleton, and the threshold ensures both singletons qualify. Both operations are reversible. We obtain by induction

$$
\Delta^j F_r(n)=F_{r+pj}(n)
\quad\text{whenever}\quad qn\ge r+pj.
\tag{4}
$$

The bound for the last difference suffices at every intermediate step. This condition matters at small indices.

Taking $r=0$, $j=b$ and evaluating at $n+a$ gives $\Delta^b S_{n+a}=F_{pb}(n+a)=F_1(n)$ by (2). Here $q(n+a)\ge1+qa=pb$. Subtracting gives the first formula in (1).

Taking $j=q$ at $n+p$ gives $E^p\Delta^q F_r=F_r$ for $r=0,1$ at every $n\ge1$, since $q(n+p)\ge r+pq$. In particular,

$$
E^p\Delta^q S=S,\qquad E^p\Delta^q M=M.
\tag{5}
$$

## Recovering the inequality count

For $0\le j<q$ write $pj=q a_j+r_j$, $0\le r_j<q$. The $r_j$ run through all residues exactly once by coprimality. Equations (2) and (4) give

$$
\Delta^j M_{n+1+a_j}
=F_{r_j}(n+1)-F_{r_j+1}(n+1).
$$

This counts sets with slack exactly $r_j$. The threshold holds even for $r_j=q-1$ since $q(n+1+a_j)\ge1+pj$. Sum over $j$. The right hand side telescopes to $S_{n+1}-F_q(n+1)=S_{n+1}-S_n$ by (2). Thus

$$
\sum_{j=0}^{q-1} E^{1+a_j}\Delta^j M=\Delta S.
$$

Apply $E^p\Delta^{q-1}$. The right hand side becomes $S$ by (5). The term with $j=0$ becomes

$$
E^{p+1}\Delta^{q-1}M
=E^p\Delta^q M+E^p\Delta^{q-1}M
=M+E^p\Delta^{q-1}M.
$$

These are the initial $M$ and the $r=q$ term of (1). For $1\le j<q$, use (5) again to get

$$
E^{p+1+a_j}\Delta^{q-1+j}M
=E^{1+a_j}\Delta^{j-1}M.
$$

Since $r_j\ne0$, $1+a_j=\lceil pj/q\rceil$. This gives all the other terms and proves the theorem. For $q=1$ this last range is empty.

## Further consequences for the coefficients

This section gives a classification over the real or complex numbers. The two explicit formulas and their integer shift bounds above suffice for existence.

Put $D(T)=T^p(T-1)^q-1$ and $d=p+q$. Equation (5) says that $D(E)$ annihilates both counts. It is their monic annihilator of least degree. Indeed, equality at the minimum means $\min F=pk$ and $|F|=qk$ for some $k\ge1$. Each of the $qk-1$ positive gaps between successive members contributes $z/(1-z)$ to the generating function for the maximum. This also covers a singleton, with the empty product equal to one. Therefore

$$
\sum_{n\ge1} M_n z^n
=\sum_{k\ge1} z^{pk}\left(\frac{z}{1-z}\right)^{qk-1}
=\frac{z^{p+q-1}(1-z)}{(1-z)^q-z^{p+q}}.
$$

The fraction is reduced since the denominator is nonzero at both $0$ and $1$. If $P(E)M=0$ for $P$ of degree $h$, multiplying this series by $z^hP(1/z)$ leaves a polynomial of degree at most $h$. Hence the displayed denominator divides $z^hP(1/z)$. Reversing shows $D$ divides $P$. Every annihilator of $S$ also annihilates $M$ by (1), giving the same conclusion.

It follows that all finite transforms in either direction are the indicated polynomial in (1) plus multiples of $D$. For integer coefficients the multiple is integral by monic division. In each direction (1) is the unique representative of degree below $d$, so it minimizes the largest forward shift. In particular the reverse direction needs shift $p+q-1$. If strictly positive shifts are desired, add $P(0)D$ to a representative $P$ to cancel its constant term.

For completeness, suppose ordinary convergence is required for a possibly infinite shifted sum $\sum_{j\ge0}c_j A_{n+j}$, where $A$ is the input sequence. Let $R$ be the appropriate polynomial in (1). The sum gives the target at every $n\ge1$ **if and only if** the remainders of $\sum_{j=0}^N c_j T^j$ on division by $D$ converge coefficientwise to $R$. To see this, map a polynomial $P$ of degree below $d$ to the first $d$ terms of $P(E)A$. This linear map is injective, since $d$ initial zeros propagate by the monic recurrence (5), and minimality then forces $P=0$. It is an isomorphism between finite-dimensional spaces of dimension $d$. Its inverse is continuous, as is evaluation at every fixed output index. This proves the criterion using just the remainders, which act exactly like the partial sums.

If the $c_j$ are integers, convergence forces finite support. Both counts are positive at every sufficiently large index, as is seen by fixing minimum $2p$, size $2q$ and varying the maximum. The summands at $n=1$ must be integers tending to zero.
