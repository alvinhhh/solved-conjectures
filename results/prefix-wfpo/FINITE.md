# A finite proof of the eight-ninths bound

This gives a second argument for [the $8/9$ theorem](SHARPER.md). It uses two minimax problems and a rational function in place of the logarithmic objective and the integral estimate. We use the notation and the two selection criteria of the [basic proof](BASIC.md). In this argument $\delta=5/18$. An empty ballot is handled as in the main proof.

## A supporting lottery by minimax

A point $x=(q_x,b_x)$ consists of a probability distribution over the candidates and a number $b_x$ between zero and the least approval probability $p_i(x)$. Write $K_d$ for the subset with $b_x\ge d$. Put $d=1/(4|C|)$. The uniform lottery with common bound $4d$ belongs to $K_{4d}$.

On $K_d\times K_0$ use the payoff
$$
 H(y,x)=(1-\delta)b_x/b_y+\delta\sum_i\mu_i p_i(x)/p_i(y).
$$
The minimizing player chooses $y$ and the maximizing player chooses $x$. The domains are compact and convex and the payoff is continuous, convex in $y$ and affine in $x$. Each $x$ admits a response of value at most one. Take $y=x$ if $b_x\ge d$. Otherwise mix $x$ equally with the uniform point just described, mixing the common bounds too. Then $b_y\ge2d$ and $p_i(y)\ge p_i(x)/2$, so the payoff is at most $(1-\delta)/2+2\delta\le1$. Sion's minimax theorem now gives one $y$ with $H(y,x)\le1$ for all $x$.

Fix $y$. In the second game, let $x$ range over candidate lotteries and replace $b_x$ by $\sum_i\rho_i p_i(x)$, with the minimizing player choosing a voter lottery $\rho$. Against any $x$ one can concentrate on a minimizing voter to obtain payoff at most one. Finite minimax gives a common $\rho$. Taking $x=q_y$ shows the payoff is exactly one there, since $p_i(y)\ge b_y$. Thus the weights
$$
 w_i=(1-\delta)\rho_i/b_y+\delta\mu_i/p_i(y)
$$
give every candidate score at most one and every candidate in the support of $q_y$ score one. In particular (2)–(4) of the main proof apply with $b=b_y$. The JR proof is unchanged.

## A rational estimate

For $M\ge0$, define
$$
 z(M)=1/\max(1,M),\qquad R(M)=(z(M)-3/8)_+,
$$
$$
 A(x)=1-\frac1x+\frac9{64}(x-1)-\frac94\frac{x^2-1}{x^2+4x+1},\qquad
 P(M)=\frac{25}{64}\min(M,1)+A(\min(\max(M,1),8/3)).
$$
Then $P(0)=0$ and for $0\le x\le y$,
$$
 P(y)-P(x)\ge(y-x)R(y)^2.
 \tag{11}
$$
Indeed, on $1\le x\le y\le8/3$ subtract $(y-x)(1/x-3/8)(1/y-3/8)$ from $A(y)-A(x)$. Multiplying the difference by $8xy(x^2+4x+1)(y^2+4y+1)$ gives
$$
 3(y-x)\big[6(xy+1)(x-y)^2+(x+y)(x-1)^2(y-1)^2\big]\ge0.
$$
The claim follows on this interval. Below one the slope is $25/64$, and above $8/3$ both the slope and $R$ vanish. Split any crossing interval and use that $R$ is nonincreasing.

## One invariant over all steps

Write $a=1/L$, $B=20/81$ and $C_0=81/170$. After $j$ steps let $r$ denote represented mass and $e$ the number of score steps times $a$. Set
$$
 M=\sum_{i\ \mathrm{unrepresented}}\mu_i v_i,\qquad
 f=\sum_{i\ \mathrm{unrepresented}}\mu_i/v_i,\qquad
 X=a\,(\text{number of coverage steps})-\delta F_U.
$$
Here $U$ comprises voters first represented on coverage steps so far. At the next step let $h$ be the new mass, $m$ the decrease of $M$ and $y$ the decrease of $f$. Then
$$
 h^2\le my,\qquad h\ge aM,\qquad M\ge1-r
$$
by Cauchy–Schwarz and (3). Put $\Delta P=P(M)-P(M-m)$, $z=z(M)$ and $R=R(M)$. For $D,p>0$ with $p^2\le4DC_0$ we have
$$
 pRh\le Dy+C_0\Delta P.
$$
This follows from (11) and $2\sqrt{Dy\,C_0mR^2}\le Dy+C_0mR^2$. Taking $(D,p)=(B+\delta,1)$ and $(B,17/25)$ respectively, and using $(4/5)z-3/8\le(17/25)R$ for $0\le z\le1$, gives
$$
 (z-3/8)h\le(B+\delta)y+C_0\Delta P,\qquad
 ((4/5)z-3/8)h\le By+C_0\Delta P.
 \tag{12}
$$

Let $Q(e)=(1/5-e)_+^2/2$. We maintain two inequalities,
$$
 ja\le(1+e)r,\qquad
 X+Q(e)+Bf+C_0P(M)+e(1-r)-\tfrac38r
 \le \frac1{50}+BF+C_0P(8/3).
 \tag{13}
$$
Initially $Q(0)=1/50$, $X=r=e=0$, $f=F$ and $P(M)\le P(8/3)$.

On a coverage step $jh>r$, so $j>0$ and the first inequality gives $a\le(1+e)h$. In fact $a\le(z+e)h$, since when $M>1$ we have $a\le h/M$. This proves the new first inequality. The change in the left side of the second is
$$
 a-(B+\delta)y-C_0\Delta P-(e+3/8)h\le0
$$
by (12).

On a score step put $e'=e+a$ and $u=1-r$. Then $au\le zh\le h$, using $aM\le h$ for $M\le1$ and $a\le h/M$ otherwise. This advances the first inequality. We also have
$$
 au\le ((4/5)z+e')h+a(1/5-e')_+
    \le ((4/5)z+e')h+Q(e)-Q(e').
$$
Indeed the first difference $au-((4/5)z+e')h$ is at most $(1/5-e')au$, and the last inequality follows by squaring the positive parts. The change in the left side of the second inequality in (13) is
$$
 au-(e'+3/8)h-By-C_0\Delta P+Q(e')-Q(e)\le0
$$
by (12).

Finally discard the nonnegative terms in (13) and use $r\le1$. Rational arithmetic gives
$$
 X\le \frac1{50}+\frac38+C_0P(8/3)+BF
   \le \frac{52}{81}+\frac{20}{81}F
   = \frac89(1-\delta+\delta F).
$$
By (4) and (2) this is precisely the desired guarantee against every fractional challenger. This argument involves only finite sums, compact minimax and rational inequalities.
