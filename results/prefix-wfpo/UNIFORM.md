# A uniform gap below one third of the ballot length

In the notation of the [ballot-length theorem](RATE.md), every prefix $W$ of sequential Phragmén and every fractional committee $x$ of the same size satisfy
$$
 G(W,x)<\frac{d-1/4}{3}
$$
when $d\ge1$ is an integer cap on the number of approvals per voter. The strict fractional bound improves the estimate in that theorem. Its exact integral maximum is unchanged.

Write $S_d$ for the supremum of this fractional gain over all finite profiles and prefixes, including all tie choices. We will also prove
$$
 \liminf_{d\to\infty}(d-3S_d)\ \ge\ 4\log 2-\frac52 .
$$
We make no claim of equality in this limit bound.

## 1. Balances on a longer clock

Use a positive gain target $g\ge1$ and suppose $G(W,x)\ge g$. Put $\Delta=d-3g$ and assume $\Delta\le1$. The main estimate will be
$$
 \Delta>2\int_0^R F(u)\,du-\lambda^2                         \tag{1}
$$
for every real $\kappa$ in $[1+1/(2g),3/2]$, where
$$
 \lambda=\frac1{1+\sqrt\kappa},\quad R=1+\lambda,\qquad
 F(u)=\frac{\sqrt{4+\kappa(R-u)_+^2}-2}{\kappa}\quad (u\ge0).
$$
Here $v_+=\max(v,0)$. Thus $F(0)=\lambda$, $4F+\kappa F^2=(R-u)_+^2$, and $F$ is decreasing in the weak sense and convex. Its negative derivative $q$ lies in $[0,1)$.

Scale the clock so the prefix ends at $P=2g+R$ and scale voter rates inversely, keeping unit costs. A positive gain excludes the empty prefix and exhaustion of supported names. Write $m_i$ for the scaled rates. For each elected candidate $c$ put $e_c=1-x_c$ and let $D=\sum_{c\in W}e_c=\sum_{c\notin W}x_c>0$.

For a voter write $r$ for the number of approved winners, $h$ for the sum of their deficits $e_c$, and $b$ for the approved fractional mass outside $W$. Then
$$
 b\ge g+h,\qquad r+h\le2g+\Delta,\qquad h\le r.
$$
Let $\ell_1,\ldots,\ell_r$ denote this voter's elapsed intervals ending at resets, $e_j$ the corresponding deficits, and $z=P-\sum_j \ell_j$ the terminal interval. Zero intervals are allowed. Put $H=\sum_j e_j \ell_j$. For the elapsed time since the last reset $B_i(t)$, with initial stamp zero, we have
$$
 \sum_i m_i H_i=D,\qquad
 \sum_i m_i(g+h_i) B_i(t)< D
$$
except that the second inequality need only hold off the finitely many purchase times. The first identity counts the unit payments of all winners. For the second, weight the strict affordability inequalities of the unelected names by their entries in the challenger and use $b_i\ge g+h_i$.

## 2. Removing a portion of the final interval

Average with density proportional to $1-q(P-t)$ on $[1,P]$. The integral of this weight is $P-1-F(0)=2g$. We prove for each voter, writing $B=B_i$ and $y=2g/(g+h)$,
$$
 2\int_1^P (1-q(P-t))B(t)\,dt - 2yH
 \ \ge\ 2\int_0^R F(u)\,du-\lambda^2-\Delta.                   \tag{2}
$$
This proves (1), since multiplying (2) by $m_i(g+h_i)$ and summing gives a strictly negative left side by the two balance relations.

For each reset let $u_j=z+\sum_{k>j}\ell_k$ be its distance from the end. Away from the finitely many resets,
$$
 B(P-u)=z-u+\sum_{j:u_j<u}\ell_j.
$$
Consequently
$$
 \int_1^P q(P-t) B(t)\,dt
 = \lambda z-\int_0^R F(u)\,du+\sum_j \ell_j F(u_j).
$$
We used $P-1\ge R$ and integrated by parts. Twice the unweighted integral from zero to $P$ equals $z^2+\sum_j \ell_j^2$ and the contribution from zero to one is at most one after doubling. Set
$$
 J_j=(\ell_j-1-y e_j)^2+y^2 e_j(1-e_j).
$$
Since $\ell_j^2-2y e_j \ell_j=J_j+2\ell_j-1-(2y+y^2)e_j$, the left side of (2) is at least
$$
 2\int_0^R F(u)\,du-\lambda^2-\Delta+
 (2g+h)(1-y)^2+(z-R)^2+\sum_j\big(J_j-2\ell_j F(u_j)\big).
$$
Indeed $2P-1-R^2-r=4g-r-\lambda^2$, $r\le2g+\Delta-h$, and $2g+h(1-2y-y^2)=(2g+h)(1-y)^2$.

## 3. Paying for the last resets

Define $K(u)=2(1+y)F(u)+F(u)^2$. At a reset with $u=u_j$ and length $l=\ell_j$,
$$
 J_j-2lF(u)\ \ge\ K(u+l)-K(u).                              \tag{3}
$$
If $u+l\ge R$, complete the square in $l-1-ye_j-F(u)$. This bounds the left side below by $-2(1+ye_j)F(u)-F(u)^2\ge-K(u)$, as needed.

If $u+l<R$, convexity and $F(R)=0$ give
$$
 F(u)-F(u+l)\ge l F(u)/(R-u).
$$
Since $h\le g+1/2$ and $g\ge1$, we have $y\ge4/5$ and thus $1+y\ge R$. Hence $K(u)-K(u+l)\ge 2lF(u)$ and $J_j\ge0$ suffices. This case allows any number of short reset intervals near the end.

Summing (3) telescopes to a lower bound of $-K(z)$, including the case of no resets with $z=P$. Finally
$$
 \begin{aligned}
 K(z)&=4F(z)+F(z)^2+2(y-1)F(z)\\
 &\le 4F(z)+\kappa F(z)^2+(2g+h)(y-1)^2\\
 &\le (z-R)^2+(2g+h)(y-1)^2 .
 \end{aligned}
$$
The middle inequality uses $1/(2g+h)\le \kappa-1$. This proves (2).

## 4. Constants

For $\kappa=3/2$ we have $\lambda=\sqrt6-2$, so $1.449<R<1.45$. The function $a\mapsto1/(2+\sqrt{4+\kappa a})$ is convex on $[0,\infty)$, by composition of a decreasing convex function with a concave one. Apply Jensen's inequality with density $3v^2/R^3$ on $[0,R]$ to obtain
$$
 2\int_0^R F(u)\,du-\lambda^2
 =2\int_0^R\frac{v^2\,dv}{2+\sqrt{4+\kappa v^2}}-\lambda^2
 \ge \frac{2R^3}{3(2+\sqrt{4+3\kappa R^2/5})}-\lambda^2
 >\frac{2(1.449)^3}{3(4.44)}-(0.45)^2>\frac14.
$$
Taking $g=(d-1/4)/3$ for $d\ge4$ now contradicts (1) whenever the proposed bound fails. For $d=1,2,3$ the [short-ballot bounds](SHORT.md) are already stronger.

For the limit take $\kappa=1+1/(2g)$. As $g\to\infty$, $R\to3/2$ and the right side of (1) converges by continuity to
$$
 2\int_0^{3/2}(\sqrt{4+v^2}-2)\,dv-\frac14=4\log 2-\frac52 .
$$
For each $d$ choose an actual gain $g_d>S_d-1/d$. The integral lower examples of the ballot-length theorem imply $g_d\to\infty$. Along indices where $d-3g_d\le1$ apply (1), and elsewhere the lower bound one already suffices. Since $d-3S_d>d-3g_d-3/d$, this proves the limit inferior claim.

## 5. The extra cost of a fractional deficit

A ballot contains an integer number of winners, and its total deficit is a sum of numbers between zero and one. Keeping track of these facts gives a further gain bound, uniform in the size of the electorate. For $j=0,1,2$ respectively, set
$$
 c_0=1/3,\qquad c_1=2/5,\qquad c_2=12/25.
$$
We claim that
$$
 G(W,x)<\frac{d-c_j}{3}\qquad(d\equiv j\pmod3).
$$
In particular the gap below $d/3$ is always at least $1/9$.

Write $\{t\}=t-\lfloor t\rfloor$ and $\phi(t)=\{t\}(1-\{t\})$. This continuous periodic function is 1-Lipschitz, symmetric about zero and bounded by $1/4$. We will strengthen (1) to
$$
 \Delta>2\int_0^R F(u)\,du-\lambda^2+
 \phi(g)-\frac{\phi(g)^2}{3g}.                               \tag{4}
$$

For each voter retain the nonnegative slack $\sigma=2g+\Delta-r-h=d-g-r-h$ in the last estimate of §2. Also the proof of (3) used only the square in $J_j$. Thus the row bound in §2 contains the additional terms
$$
 \sigma+y^2\sum_j e_j(1-e_j)\ge \sigma+y^2\phi(h).
$$
Indeed, at fixed sum the sum of squares of the deficits is maximized with at most one fractional entry, by transferring mass from a smaller to a larger fractional entry until one reaches an endpoint.

For $y\ge1$ the additional terms give at least $\sigma+\phi(h)$. For $y<1$ use the following sharper version of the final estimate of §3. The surplus after subtracting $K(z)$ there is at least
$$
 (2g+h)(y-1)^2-2(y-1)F(z)+(\kappa-1)F(z)^2
 \ \ge\ 3g(y-1)^2,
$$
since $y<1$ means $h>g$. Combining this with $y^2\phi(h)\ge\phi(h)+2(y-1)\phi(h)$ and completing the square shows that in both cases we may add at least
$$
 \sigma+\phi(h)-\phi(h)^2/(3g)
$$
to the right side of (2). The function $v\mapsto v-v^2/(3g)$ is increasing and 1-Lipschitz on $[0,1/4]$. Since $\phi(h)=\phi(g+\sigma)$, the last display is at least $\phi(g)-\phi(g)^2/(3g)$. Summing as before proves (4).

For $d\ge4$ take $g=(d-c_j)/3\ge1$, so $\Delta=c_j$. In residues $0,1,2$ the values of $\phi(g)$ are respectively $8/81$, $4/25$ and $1406/5625$. For every one of these three values $v$, substitution gives $1/4+v-5v^2/18>c_j$. This contradicts (4) and §4 because $g\ge6/5$. For $d\le3$ use the same short-ballot bounds as in §4.

Finally set $C=4\log 2-5/2$. Along the three residues, (4) yields
$$
 \liminf_{d\to\infty,\ d\equiv j\pmod3}(d-3S_d)\ \ge\
 \begin{cases}
  3\sqrt{1+C}-3 & j=0,\\
  \sqrt{27+9C}-5 & j=1,\\
  \sqrt{18+9C}-4 & j=2.
 \end{cases}
$$
Indeed all three constants lie between zero and one. If the limit inferior along one residue is less than one, use the near-maximizers of §4 on a subsequence where $d-3g_d\to L<1$ gives that limit inferior. Then $0\le L<1$ and $L\ge C+\phi((j-L)/3)$. Expanding the three quadratics gives the stated bounds.
