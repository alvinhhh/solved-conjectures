# Appendix. Port enumeration and the distribution of rank

Let $\epsilon=1$ for partial Brauer and $0$ for ordinary Brauer, and put
$d=2-\epsilon$. Count diagrams up to simultaneous column permutations,
keeping the rows distinct. In the partial case every horizontal pair
(hook) must face two transversal ends or one transversal end and one
singleton. In the ordinary case each hook faces two transversal ends
unless it coincides with an opposite hook. These are the reduced orbits.
The [reduction theorem](BRAUER.md) identifies these orbits with internal natural conjugacy classes.
We mark columns by $x$ and transversals in the reduced representative by
$y$, including the empty diagram. Write $F_\epsilon(x,y)=\sum a_{n,r}x^ny^r$.

## The product and its inverse construction

Give each transversal two ports, one of each row colour. A column shared
by two ports pairs opposite colours at cost one, allowing a loop. A hook
facing two ports pairs equal colours at cost two. In the partial case a
free port either faces a singleton at cost one or faces a hook whose other
column has a singleton on the port's row, at cost two. Record this choice
by a bit. All remaining columns form copies of one padding type of size
$d$, a double singleton or a coincident hook pair respectively.

Conversely allocate disjoint fresh columns for each of these instructions,
fill in the specified opposite entries, and join the two ports of each
transversal. The second column of a decorated free port is forced and
cannot be shared. Any two allocations differ by a column permutation.
Thus the data are exactly a padding multiplicity and a decorated port
matching modulo permutations of the transversals.

Set
$$
 t_l=(xy)^l,\quad v_l=\frac{(x^2y)^l}{1-t_l},\quad
 b_l=\epsilon(1+x^l)+\mathbf1_{2\mid l}.
$$
Then
$$
 F_\epsilon(x,y)=\frac1{1-x^d}
 \prod_{l\ge1}\frac{\exp\{b_l^2v_l/[l(1-v_l)]\}}
 {(1-t_l)\sqrt{1-v_l^2}}.                                      \tag{1}
$$
Indeed, under a permutation of transversals, a port cycle paired to a
distinct cycle must match the same length in one of $l$ phases. Within
one cycle only the antipodal matching is possible, for even $l$. A free
cycle has a constant bit, hence the extra cost is zero or $l$. This
explains $b_l$ relative to a base cost of one column per port. For $k$
cycles of one colour the remaining inventory satisfies
$$
 U_0=1,\quad U_1=b_l,\qquad U_k=b_lU_{k-1}+(k-1)lU_{k-2}.
$$
With $c$ cycles of length $l$ on the transversals, choosing $h$ opposite
colour matches saves $lh$ columns. Burnside's factor is therefore
$$
 \sum_{c\ge0}\frac{y^{lc}}{l^c c!}\sum_{h=0}^c
 \binom ch^2h!l^h x^{l(2c-h)}U_{c-h}^2
 =\frac1{1-t_l}\sum_{k\ge0}\frac{U_k^2}{k!}(v_l/l)^k,
$$
by summing over $h$ at fixed $k=c-h$. Superpose the two involutions
counted by $U_k^2$. A path on $m$ labels has $m!$ alternating orders
and colourings together, including the isolated vertex, with weight
$l^{m-1}b_l^2$. An alternating cycle on $2j$ labels has $(2j)!/(2j)$
possibilities, including the double edge, with weight $l^{2j}$.
Taking labelled sets exponentiates
$\sum_{m\ge1}b_l^2v_l^m/l+\sum_{j\ge1}v_l^{2j}/(2j)$, proving (1).

## An independent derivation by words

Traverse a connected component, writing the entering colour at each
transversal, starting at a free port for a path. The exit has the other
colour. Adjacent equal letters cost one column and a switch costs two.
For $r$ letters and $s$ switches the cost of a cycle is $r+s$ with the
closing switch included. A path costs $r+1+s+i+j$ with end bits $i,j$.
These rules reconstruct the component. Reversal reverses and complements
the word and swaps the end bits. Cycles also allow rotation. This covers
one-letter words and double edges. For an unoriented path the multiplicities
at extra costs $0,1,2$ are $1,2,1$, becoming $1,1,1$ exactly when the
word equals its reversed complement.

For a direct check put $T=xy$, $W=x^2y$, $L=W/(1-T-W)$ and use a subscript
$l$ for substitution $(x,y)\mapsto(x^l,y^l)$. The path inventory is
$$
 \epsilon\big((1+x)^2L+(1+x^2)L_2\big).
$$
The first term comes from the identity divided by two. Fixed words of
reversal have even length $2k$, a forced middle switch, arbitrary first
half and equal end bits. After division by two their weights are
$(1+x^2)W^2(T^2+W^2)^{k-1}$. For cycles the inventory is
$$
 -\frac12\sum_{l\ge1}\frac{\varphi(l)}l
   \log\big((1-T^l)^2-W^{2l}\big)+\frac12 L_2 ,
$$
where $\varphi$ is Euler's totient. A rotation of order $l$ repeats a
block $l$ times. Summing block lengths uses the trace of powers of the
two-colour matrix with diagonal $T^l$ and off-diagonal $W^l$. A reflection
fixing a vertex is impossible by complementation. At length $2k$ the
$k$ remaining reflections force two boundary switches, each giving
$2W^2(T^2+W^2)^{k-1}$ before division by $4k$.

For the multiset of components sum these inventories at $(x^m,y^m)$
with weight $1/m$ over $m\ge1$. The rotation terms simplify by
$\sum_{l\mid m}\varphi(l)=m$. The coefficient of $L_l/l$ from the
other terms is
$$
 \epsilon(1+x^l)^2+\mathbf1_{2\mid l}\big(2\epsilon(1+x^l)+1\big)=b_l^2.
$$
Since $L_l=v_l/(1-v_l)$, adjoining padding recovers (1).

## Sharp coefficient estimates

All quantities below are analytic for $y$ near 1, with branches positive
at 1. Let $R=R(y)$ solve $yR(1+R)=1$, $R(1)=\rho=(\sqrt5-1)/2$.
Define
$$
 c=yR^2,\qquad Q(x)=1-yx+yx^2,\qquad
 g(z)=\frac{\epsilon yR^2z^2(1+Rz)^2}{1+cz},\qquad
 A=g(1)=\frac{\epsilon R(1+R)^2}{1+2R}.
$$
Let $P_\epsilon(x,y)$ denote the product in (1) starting at $l=2$,
excluding padding. Put
$$
 C_\epsilon(y)=
 \frac{P_\epsilon(R,y)\exp\{A/2-g'(1)\}}
 {(1-R^d)\sqrt{(1+c)\,2c}},\qquad
 g'(1)=A\left(2+\frac{2R}{1+R}-\frac{c}{1+c}\right)
$$
where the derivative is in $z$. Uniformly on a complex neighbourhood of 1,
$$
 [x^n]F_\epsilon(x,y)=
 \frac{ C_\epsilon(y)R^{-n}}{(1+\epsilon)\sqrt{\pi n}}\,
 e^{2\sqrt{A}\sqrt n}\big(1+O(n^{-1/2})\big).                    \tag{2}
$$
In particular, with $\phi=1/\rho$ and $\mu=\phi/\sqrt5$ the totals are
$$
 a_n^{\rm partial}\sim
 \frac{C_1(1)\phi^n}{2\sqrt{\pi n}}e^{2\sqrt{\mu n}},
 \qquad
 a_n^{\rm ordinary}\sim\frac{C_0(1)\phi^n}{\sqrt{\pi n}} .
$$
Both constants are positive. Neither total has a leading periodic factor.

To prove (2), the $l=1$ factor equals
$$
 \frac{\exp\{\epsilon yx^2(1+x)^2/(1-yx-yx^2)\}}
 {\sqrt{(1-yx-yx^2)Q(x)}} .
$$
At $x=Rz$ the first polynomial is $(1-z)(1+cz)$ and $Q(R)=2c$.
Consequently
$$
 F_\epsilon(Rz,y)=H(z,y)(1-z)^{-1/2}e^{A/(1-z)},\qquad
 H=\frac{P_\epsilon(Rz,y)e^{(g(z)-A)/(1-z)}}
 {(1-(Rz)^d)\sqrt{(1+cz)Q(Rz)}}.
$$
Here $H$ is analytic on a common disk $|z|<1+\delta$. Indeed at $y=1$
the roots of $Q$ have modulus one in $x$, and for $\rho<r<\sqrt\rho$
and $|x|\le r$, $|v_l|\le r^{2l}/(1-r^l)<1$ for $l\ge2$.
Choose $M>1$ close enough to one that $(Mr)^2+(Mr^2)^2<1$.
For $|y|\le M$, the strict bound and geometric decay therefore persist,
so the tail logarithm converges normally. This also isolates the sole
dominant singularity at $y=1$.

For clarity, write $a=\sqrt A$ and
$q_n=[z^n]\,(1-z)^{-1/2}e^{A/(1-z)}$. Gaussian integration gives
$$
 q_n=\frac{2}{\sqrt\pi\,n!}\int_0^\infty
       t^{2n} e^{-t^2}\cosh(2at)\,dt
$$
by summing in $n$ near zero. Divide by $q_n(0)=\binom{2n}n4^{-n}$
and shift $t=\sqrt n+u$. The common density before normalization is
$$
 f_n(u)=\mathbf1_{u>-\sqrt n}(1+u/\sqrt n)^{2n}
          e^{-2\sqrt n\,u-u^2}\le e^{-u^2}.
$$
Replacing $f_n$ by $e^{-2u^2}$ in integrals against $1,e^{\pm 2au}$
costs $O(n^{-1/2})$ uniformly for bounded $a$. On $|u|\le\sqrt n/2$
the logarithms differ by $O(|u|^3/\sqrt n)$, so the density difference
is at most this bound times $e^{-u^2}$. Outside, use Gaussian tails.
The limiting normalized integrals against either exponential are
$e^{a^2/2}$. For the partial case $\Re a$ is bounded below by a positive
constant, so the negative exponential in the shifted cosh is negligible.
For ordinary $a=0$ both halves contribute. Stirling's formula gives
$$
 q_n=\frac{e^{A/2+2a\sqrt n}}{(1+\epsilon)\sqrt{\pi n}}
       (1+O(n^{-1/2})).
$$
For $0\le j\le n/2$, $q_{n-j}/q_n=1+O((j+1)/\sqrt n)$ by this estimate
and $\Re a\ge0$. For larger $j$ the ratio is $O(\sqrt n)$, including
bounded $n-j$. Thus convolution with the exponentially decaying
coefficients of $H$ multiplies $q_n$ by $H(1,y)+O(n^{-1/2})$.
Since $H(1,y)e^{A/2}=C_\epsilon(y)$ this proves (2).

## Rank and parity

Choose a size-$n$ orbit uniformly and let $K_n$ be its rank. Put
$$
 \lambda(s)=\log(\rho/R(e^s)),\quad B(s)=2\sqrt{A(e^s)},\quad
 D(s)=\log C_\epsilon(e^s).
$$
By (2) the log moment generating function is
$$
 n\lambda(s)+\sqrt n(B(s)-B(0))+D(s)-D(0)+O(n^{-1/2}).
$$
The error is analytic and uniform on a fixed small disk, so its derivatives
at zero satisfy the same bound by Cauchy's formula. In particular the
first two cumulants are $n\lambda^{(j)}(0)+\sqrt n B^{(j)}(0)+
D^{(j)}(0)+O(n^{-1/2})$ for $j=1,2$. Since
$dR(e^s)/ds=-R(1+R)/(1+2R)$,
$$
 \lambda'(0)=\mu,\qquad \lambda''(0)=\sigma^2=\frac1{5\sqrt5},
 \qquad B'(0)=\beta_\epsilon=-\epsilon\sqrt\mu\left(\mu+\frac{2\rho^2}{5}\right).
$$
For $\epsilon=1$, $A(1)=\mu$ and the logarithmic derivative of $A(e^s)$
is $-(1+R)/(1+2R)-2R^2/(1+2R)^2$. This gives the displayed shift.
Taylor expansion at $s=t/(\sigma\sqrt n)$ gives
$$
 \frac{K_n-\mu n-\beta_\epsilon\sqrt n}{\sigma\sqrt n}
   \ \Longrightarrow\ \mathcal N(0,1).
$$
The partial shift matters on the scale of the standard deviation.

Ordinary cycles have even switch count and padding has size two, hence
$K_n\equiv n\pmod 2$ exactly. For partial orbits there is a small parity
bias. Indeed $F_1(-x,-1)$ has the same square root as $F_1(x,1)$ in
its first factor, but its exponent is $-x^2(1-x)^2/(1-x+x^2)$.
The analytic multiplier argument with $a=0$ therefore gives
$$
 \mathbb E[(-1)^{K_n}]
 \sim (-1)^n\frac{2C_*}{C_1(1)}e^{-2\sqrt{\mu n}},\qquad
 C_*=\frac{P_1(-\rho,-1)\exp\{-(1-\rho)^2/2\}}
 {(1+\rho)\sqrt{(1+\rho^2)\,2\rho^2}}.
$$
