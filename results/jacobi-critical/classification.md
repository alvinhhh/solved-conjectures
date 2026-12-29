# A sharp transition in degree seven

Keep the [degree-seven construction](PROOF.md), with a variable
denominator $x^2+b$, $b>0$. There is a unique number $B>0$ with
$$
       0.159036544329<\sqrt B<0.159036544330.
$$
Here the uniqueness refers to the transition described below.
For any choice of the additive constant, the derivative has the following
complete list of zeros, with multiplicity.

| Denominator parameter | Zeros of $Q_7'$ |
|---|---|
| $0<b<B$ | Four simple interior zeros and a simple purely imaginary pair |
| $b=B$ | Four simple nonzero interior zeros and a double zero at the origin |
| $b>B$ | Six simple interior zeros, strictly interlacing the seven ordinary zeros |

At the transition $L_7$ itself has a simple zero at the origin.
Thus the proposed simplicity can also fail in an example where all
critical points are inside the interval.

## The mixing coefficient

Let $d\mu_b=dx/(x^2+b)$ on $[-1,1]$. Put
$$
 M_k=\int x^k\,d\mu_b,\quad J_j=\int xp_j\,d\mu_b,\quad
 c(b)=-J_7/J_5,\qquad c_*=\frac{105}{572}.
$$
Here $p_j$ is the monic Legendre polynomial. Reduction of $p_5$
modulo $x^2+b$ leaves $(b^2+10b/9+5/21)x$. On multiplying by
$p_5$ and integrating, the quotient disappears by ordinary Legendre
orthogonality. Hence
$$
     (b^2+10b/9+5/21)J_5=\int p_5^2\,d\mu_b>0.
$$
The odd polynomial $P=p_7+c(b)p_5$ is orthogonal for $\mu_b$ to
all polynomials of degree below seven. Indeed division by $x^2+b$
leaves a quotient of degree at most four and a linear remainder.
The quotient contributes zero by Legendre orthogonality. Parity and
the definition of $c$ dispose of the remainder. Thus $P=L_7$.

One factor in the norm of $P$ can be replaced by any other monic
polynomial of degree seven, in particular $(x^2+b)x^5$. It follows that
$$
 \int P^2\,d\mu_b=\int_{-1}^1 P(x)x^5\,dx
        =c(b)\int_{-1}^1p_5^2\,dx=\frac{128}{43659}c(b).
$$
This proves $c(b)>0$. The norm on the left is minimal among monic
polynomials of degree seven by orthogonality. For $0<a<b$, the
minimizer at $a$ has strictly smaller squared norm under $\mu_b$
than under $\mu_a$. Taking the minimum at $b$ therefore proves
$c(b)<c(a)$. All moments, hence also $c$, are continuous on $b>0$
by local domination.

For clarity, the elementary rational bounds used in the formal proof
are given here. For $0<b\le10^{-4}$ we have $91/50\le M_2\le 2$,
since $x^2/(x^2+b)\ge25/26$ on $|x|\ge1/20$. For even $k$,
$M_{k+2}=2/(k+1)-bM_k$. In
$$
 J_5=M_6-\tfrac{10}9 M_4+\tfrac5{21} M_2,\qquad
 J_7=M_8-\tfrac{21}{13}M_6+\tfrac{105}{143} M_4-\tfrac{35}{429}M_2
$$
use $0\le bM_2\le2/10000$ and $0\le bM_4,bM_6\le1/10000$.
Substituting the recurrence once for each of $M_4,M_6,M_8$ gives
$$
 -J_7-J_5/5\ \ge\ 1781/2362500,\qquad
 J_7+3J_5/10\ \ge\ 572567/90090000.
$$
Thus $1/5<c(b)<3/10$ throughout this interval, and $c(b)<3/10$
everywhere by monotonicity. At $b=1$, $M_0=\pi/2$ and the same
recurrence gives
$$
 J_7+c_*J_5=\frac{3\pi}{2}-\frac{16328}{3465}>0.
$$
Since $c_*<1/5$, there is a unique $B\in(10^{-4},1)$ such that
$c(B)=c_*$.

## Location and interlacing

Write $c=c(b)$. As in the [counterexample](PROOF.md),
$Q_7=p_7+(56/30)c\,p_5+\mathrm{constant}$. Then $Q_7'(x)=D_c(x^2)$,
where
$$
 D_c(u)=7u^3+\left(-\tfrac{105}{13}+\tfrac{28}3c\right)u^2
       +\left(\tfrac{315}{143}-\tfrac{56}9c\right)u
       +\tfrac49(c-c_*).
$$
At $-1,1/10,1/2,1$ the signs are respectively $-,+,-,+$
for every $0<c<3/10$, by checking the endpoints of the coefficient
interval. Each of the three intervening open intervals therefore contains
one simple root. The first root is negative, zero or positive according as
$c>c_*, c=c_*$ or $c<c_*$. Taking square roots gives the table.
At equality one can also check
$$
   Q_7'=x^2(7x^4-70x^2/11+35/33),\qquad L_7'(0)=-5/132.
$$
When the six critical points are simple and interior, augment the list
by $-1,1$. The flux $(1-x^2)Q_7'$ vanishes at all eight points,
and its derivative is $-56L_7$. Rolle's theorem in the seven gaps
accounts for every root of $L_7$ and proves strict interlacing.
The other two rows rule out strict interlacing by their root multisets.

## A certified interval for the scale

Set $t=\sqrt b$, $U(t)=\sum_{j=0}^6(-1)^jt^{2j+1}/(2j+1)$.
The finite geometric identity integrated from zero to $t$ gives
$U(t)-t^{15}/15\le\arctan t\le U(t)$.
Since $M_2=2-t(\pi-2\arctan t)$, the recurrence gives
$$
\begin{aligned}
 F(t)&=J_7(t^2)+c_*J_5(t^2)\\
 &=\frac27-\frac25(t^2+63/44)
    +\frac23(t^4+63t^2/44+35/66)\\
 &\qquad -(t^6+63t^4/44+35t^2/66+5/132)
             \big[2-t(\pi-2\arctan t)\big].
\end{aligned}
$$
The expression increases with the value used for $\pi$ and decreases
with the value used for $\arctan t$. At $t=159036544329/10^{12}$
use $3.14159265358979323847$ and $U(t)-t^{15}/15$ to obtain
a negative upper bound. At $t=159036544330/10^{12}$ use
$3.14159265358979323846$ and $U(t)$ to obtain a positive lower
bound. These are rational comparisons. The strict decrease of $c$
and $J_5>0$ now yield the claimed enclosure.
