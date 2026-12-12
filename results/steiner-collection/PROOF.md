# The excess collection time of a Steiner design

[Question and sources](README.md) · [Lean theorems](../../lean/PlaneTime.lean)

Let $\mathcal D$ be a family of $s$-element subsets of an $n$-element set, with $3\le s<n$. Assume that each pair of points is in exactly one block. Draw blocks uniformly and independently with replacement. Let $T_{\mathcal D}$ count the draws through the first one that completes coverage, and let $T_0$ count draws under the same rule with all $s$-subsets available. Write

$$
p=\frac{s}{n},\qquad r=\frac{n-1}{s-1},\qquad
\tau=\frac{s-2}{n-2},\qquad H_n^{(j)}=\sum_{i=1}^n i^{-j},\quad H_n=H_n^{(1)}.
$$

**Theorem.** Uniformly over these designs as $n\to\infty$,

$$
p\big(\mathbb E T_{\mathcal D}-\mathbb E T_0\big)
=\frac{\tau}{6r^2}\left(H_n^2-3H_n+1+H_n^{(2)}\right)
+O\!\left(\frac{(\log r)^4}{r^4}\right).
\tag{1}
$$

In particular the difference in means is positive for all sufficiently large $n$ and is asymptotic to $\tau(\log n)^2/(6pr^2)$. For projective and affine planes of order $q$ it is asymptotic to $(\log n)^2/(6q^2)$. The sign can reverse at small orders. For the affine plane of order three the [exact difference](verify.py) is $-1239/675620$ draws.

On a single draw, the two sampling rules give identical inclusion probabilities for each point and each pair. Three points lie in a common block of the design precisely when they are collinear. For a random test set of fixed size at least three, collinear triples give the leading contribution to the variance in the number of blocks meeting the set. The proof keeps track of its contribution through the alternating sum for coverage.

## 1. The coverage transform

Counting pairs through a point gives $r$ blocks through each point, so there are $r/p$ blocks. Fix a block and a point outside it. The $s$ lines joining the outside point to the points of the block are distinct, giving $r\ge s$. Consequently

$$
2r<n=1+r(s-1)\le r^2,\qquad \frac1{2r}\le\tau\le\frac1r.
\tag{2}
$$

The last two inequalities follow by substituting $n=1+r(s-1)$ and using $s\ge3$. In particular $r$ tends to infinity.

For either family $i\in\{\mathcal D,0\}$, let $h_i(E)$ be the chance that one draw meets a set $E$ of points. For $m$ draws the probability that every point of $E$ is still missing is $(1-h_i(E))^m$, since the admissible sequences of draws are precisely the words over the blocks disjoint from $E$. Every nonempty $E$ has $h_i(E)\ge p$. Inclusion-exclusion followed by the geometric series gives

$$
\mathbb E T_i=\sum_{m\ge0}\Pr(T_i>m)
=\sum_{E\ne\varnothing}\frac{(-1)^{|E|+1}}{h_i(E)}.
$$

For $t\ge0$ independently activate each available block with probability $1-\exp(-t/(p b_i))$, where $b_i$ is the family size. The probability that no active block meets $E$ is $\exp(-t h_i(E)/p)$. The completion probability $F_i(t)$ increases with $t$ by coupling the activation decisions with one uniform random number per block. Thus

$$
F_i(t)=\sum_E(-1)^{|E|}\exp(-t h_i(E)/p),\qquad
0\le 1-F_i(t)\le n e^{-t}.
$$

The last inequality is the union bound over missing points. Integrating the finite sum after removing the constant term gives

$$
p(\mathbb E T_{\mathcal D}-\mathbb E T_0)
=\int_0^\infty (F_0(t)-F_{\mathcal D}(t))\,dt.
\tag{3}
$$

The activation model is only a way of evaluating this transform. The definition of the mean uses the original draws with replacement.

## 2. The variance comes from collinear triples

Use $\langle\,\cdot\,\rangle_k$ for the average over uniform $k$-subsets $E$. Set $c_L=|E\cap L|$ for a block $L$ of the design and write

$$
Y(E)=rk-\#\{L\in\mathcal D:c_L>0\},
\qquad
Z(E)=\sum_{L:c_L\ge3}\binom{c_L-1}{2}.
$$

Since $\sum_L c_L=rk$ and $\sum_L\binom{c_L}{2}=\binom{k}{2}$, we have

$$
0\le Y(E)=\binom{k}{2}-Z(E)\le\binom{k}{2}.
$$

The normalized hit probabilities are $h_{\mathcal D}(E)/p=k-Y(E)/r$ and $h_0(E)/p=k-\langle Y\rangle_k/r$. For the second equality, average the first one over $E$. A fixed block meets the same fraction of the $k$-subsets regardless of its labels. This fraction equals the probability of a hit by a uniform $s$-subset on any fixed $k$-set.

For fixed $k$,

$$
\operatorname{Var}_k(Y)=\operatorname{Var}_k(Z)
=\binom{k}{3}\tau+O_k(r^{-2}).
\tag{4}
$$

Indeed, sample the $k$ points in order without replacement. A specified triple of positions is collinear with probability $\tau$ because its first two points determine a block. For two distinct triples, expose the first triple and all but one of the positions of the second, reserving a position outside the first triple. The last point has at most $s-2$ acceptable values among at least $n-k+1$ remaining choices. This gives joint probability $O_k(r^{-2})$ by (2). The expected number of collinear triples is $\binom{k}{3}\tau$. Outside the event of two or more such triples, $Z$ and $Z^2$ both equal that count. All three variables are bounded for fixed $k$, giving (4). Only $0\le k\le90$ will be used in (4).

## 3. A finite polynomial approximation

Put $L=\log r$, $x=e^{-t}$, $\lambda=nx$, $a=t/r$ and

$$
A=\log\frac{n}{5L},\qquad B=8L,\qquad K=\lceil64L\rceil.
$$

Take $r$ large enough that $0\le A\le B$ and $90\le K<n$. For $A\le t\le B$ we have $\lambda\le5L$. Grouping the transform by $k$ gives

$$
F_i(t)=\sum_{k=0}^n\binom nk(-x)^k f_i(k),
\qquad
f_{\mathcal D}(k)=\langle e^{aY}\rangle_k,\qquad
f_0(k)=e^{a\langle Y\rangle_k}.
\tag{5}
$$

For $k\le90$, subtract the quadratic Taylor polynomial at zero from the function $y\mapsto e^{ay}$. The second derivative of the remainder is $a^2(e^{ay}-1)=O_k(a^3)$ on $[0,\binom{k}{2}]$. Taylor expansion of this remainder at $\langle Y\rangle_k$ bounds its average minus its value at the average by $O_k(a^3\operatorname{Var}_k(Y))$, since the linear term averages to zero. By (4),

$$
f_{\mathcal D}(k)-f_0(k)=
\frac{a^2\tau}{2}\binom{k}{3}+O(L^3/r^4)
\quad(0\le k\le90).
\tag{6}
$$

We cannot sum the error in (6) absolutely in (5). Instead we shall approximate each $f_i$ through $K+1$ in the basis $\binom{k}{h}$, with degree bounded by 90 independently of $r$. Equation (6) will then control all the coefficients of the difference.

Define

$$
C_h(E)=\sum_{L'\in\mathcal D}\binom{|L'\cap E|}{h},
\qquad U(E)=\sum_{h=2}^{10}(-1)^h C_h(E).
$$

Truncating the binomial expansion of the indicator $1_{c>0}$ gives $|Y-U|\le C_{11}$. Indeed the absolute error for a single block with $c\ge11$ is $\binom{c-1}{10}\le\binom{c}{11}$, and for smaller $c$ it vanishes. For $h\ge2$ we have $C_h\le\binom{k}{h}$ because a pair determines at most one block. Counting the eleven-point sets contained in blocks gives

$$
\langle|Y-U|\rangle_k\le
\binom{k}{11}\frac{|\mathcal D|\binom{s}{11}}{\binom{n}{11}}
\le\binom{k}{11}r^{-9}.
\tag{7}
$$

If $s<11$ the numerator vanishes. Otherwise the ratio starts at 1 for pairs and each of the next nine factors $(s-j)/(n-j)$, $2\le j\le10$, is at most $1/r$.

For $k\le K+1$ both $|aY|$ and $|aU|$ are at most one for large $r$, since $|U|\le10(1+k)^{10}$. The same bounds hold after averaging. Let $P(z)=\sum_{j=0}^9 z^j/j!$. On $[-1,1]$ we have $|e^z-P(z)|\le 2|z|^{10}$ and $|P'(z)|\le45$. Approximate the exponential first at $aY$, then replace $Y$ by $U$ inside the polynomial. Do the same for their averages. The two approximants are

$$
Q_{\mathcal D}(k)=\langle P(aU)\rangle_k,\qquad
Q_0(k)=P(a\langle U\rangle_k).
$$

By (7), for either family and $0\le k\le K+1$,

$$
|f_i(k)-Q_i(k)|
\le 2\left(\frac{8L}{r}(2+K)^2\right)^{10}
  +45\frac{8L}{r}\frac{(2+K)^{11}}{r^9}
\le r^{-9}.
\tag{8}
$$

The last step uses $L^{30}/r\to0$. Also $0\le f_i(k)\le e<3$ on this range.

Each $C_h$ is a sum of indicators $1_{T\subseteq E}$ for $h$-sets $T$ in blocks. Products of indicators replace the indexing sets by their union. The average of the indicator of a fixed $j$-set is $\binom{k}{j}/\binom{n}{j}$. Thus $\langle U^b\rangle_k$ has degree at most $10b$ in $k$, and the same holds for $\langle U\rangle_k^b$. This proves that both $Q_i(k)$ have degree at most 90.

## 4. Keeping the cancellation

Write $Q_i(k)=\sum_{h=0}^{90}c_i(h)\binom{k}{h}$. A coefficient is the $h$th forward difference at zero, so it is bounded in absolute value by $2^h$ times the largest absolute value on $\{0,\ldots,h\}$. By (6) and (8),

$$
|c_i(h)|\le M=4\cdot 2^{90},\qquad
c_{\mathcal D}(h)-c_0(h)
=\frac{a^2\tau}{2}\mathbf 1_{\{h=3\}}+O(L^3/r^4).
\tag{9}
$$

Only a fixed number of coefficients occurs here.

Bonferroni's inequalities for the missing-point events bound the error in stopping (5) at $K$ by its next unsigned term. This is at most $3\binom{n}{K+1}x^{K+1}$. In the truncated sum (8) costs at most $r^{-9}(1+x)^n\le r^{-4}$. To extend the polynomial sum to $n$ use $|Q_i(k)|\le M2^k$ and $2^{k-K}\ge1$ for $k>K$. The combined cost of the polynomial tail and the next Bonferroni term is bounded by

$$
(M+3)2^{-K}(1+4x)^n
\le (M+3)\exp(4\lambda-K\log2)\le (M+3)r^{-12},
$$

since $\log 2\ge1/2$.

For $0\le h\le90$ let $B_h(t)=\binom nh x^h(1-x)^{n-h}$. The binomial theorem gives

$$
\sum_{k=0}^n\binom nk(-x)^k\binom kh=(-1)^h B_h(t).
$$

In particular $0\le B_h(t)\le1$. Substitution into the extended sums and subtraction in the order of (3) give

$$
F_0(t)-F_{\mathcal D}(t)
=\frac{\tau}{2r^2}t^2B_3(t)+O(L^3/r^4)
\quad(A\le t\le B).
\tag{10}
$$

The sign is positive because the difference in (9) is in the opposite order and $(-1)^3=-1$.

## 5. Endpoints and the constant

When $0\le t\le A$, we have $\lambda\ge5L$. For each fixed $h\le90$,

$$
B_h(t)\le\lambda^h e^{-\lambda+hx}
\le 5^h h! e^h e^{-4\lambda/5}=O(r^{-4}).
$$

Here $(\lambda/5)^h/h!\le e^{\lambda/5}$. At $t=A$, the individual polynomial transforms and their errors therefore give $F_i(A)=O(r^{-4})$. Monotonicity controls both $F_i$ throughout $[0,A]$. The integral of the difference there is $O(L/r^4)$, while the integral of $t^2B_3(t)$ there is $O(L^3/r^4)$.

After $B$, the missing-point bound in Section 1 bounds the integral of the absolute difference by $2ne^{-B}\le2r^{-6}$. Also $B_3(t)\le n^3e^{-3t}$, so the integral of $t^2B_3(t)$ there is $O((1+B)^2(ne^{-B})^3)$. The central interval has length at most $8L$. Equations (3) and (10) now yield

$$
p(\mathbb E T_{\mathcal D}-\mathbb E T_0)
=\frac{\tau}{2r^2}\int_0^\infty t^2B_3(t)\,dt+O(L^4/r^4).
$$

The exact transform for $h=3$ gives

$$
3\int_0^\infty t^2B_3(t)\,dt
=\sum_{k=1}^n(-1)^{k+1}\binom nk
 \left(1-\frac3k+\frac2{k^2}\right).
$$

Indeed $\int_0^\infty t^2 e^{-kt}\,dt=2/k^3$ and $6\binom{k}{3}/k^3=1-3/k+2/k^2$. Put $A_j(n)=\sum_{k=1}^n(-1)^{k+1}\binom nk/k^j$. We have $A_0(n)=1$ for $n>0$ and $A_j(0)=0$. Pascal's identity and $k\binom nk=n\binom{n-1}{k-1}$ give $A_j(n)-A_j(n-1)=A_{j-1}(n)/n$ for $j\ge1$. Hence $A_1(n)=H_n$ and $2A_2(n)=H_n^2+H_n^{(2)}$ by induction. This proves (1).

Finally $H_n=\log n+O(1)$ and $H_n^{(2)}=O(1)$. By (2) the error in (1) divided by the full harmonic main term is $O((\log r)^2/r)$, which tends to zero uniformly. Replacing the harmonic factor by $(\log n)^2$ costs a further relative $O(1/\log n)$. In a projective plane $(n,s,r)=(q^2+q+1,q+1,q+1)$. In an affine plane $(n,s,r)=(q^2,q,q+1)$. In both cases $\tau/p\to1$ and $r/q\to1$, proving the stated plane asymptotic. ∎
