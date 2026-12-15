# A sharp threshold at fixed site sizes

[Statement and sources](README.md) · [Formal theorem](../../../lean/AllocAnswer.lean)

## The uniform variable

Let $G$ be the common component CDF. At time $s$ the probability that all $a$ components at the first site have failed is $G(s)^a$. Independence across sites gives the system CDF

$$
P_{a,b}(G(s)),\qquad P_{a,b}(x)=1-(1-x^a)(1-x^b).
$$

Each $P_{a,b}$ has bounded derivative on $[0,1]$, hence is Lipschitz there. Thus $P_{a,b}\circ G$ is absolutely continuous whenever $G$ is. Ordinary differentiation gives its density almost everywhere. Write $p_{a,b}=P'_{a,b}$. This is positive for $0<x<1$. The system density is $p_{a,b}(G(s))G'(s)$ wherever $G$ is differentiable. Hence monotonicity of $p_{c,d}/p_{a,b}$ on $(0,1)$ gives the desired cross-product inequality. Zero derivatives cause no problem. At a finite point where $G$ takes value zero or one, any existing derivative is zero by extremality. Conversely, taking uniform lifetimes recovers the whole interval $(0,1)$.

Under $x=e^{-t}$, $t>0$, define

$$
f_{a,b}(t)=e^{-t}p_{a,b}(e^{-t})
 =\frac{d}{dt}\big[(1-e^{-at})(1-e^{-bt})\big].
$$

The change of variable reverses order and taking the reciprocal reverses it back. We need $f_{a,b}/f_{c,d}$ to be nondecreasing in $t$.

## A lower bound uniform in the larger size

Write

$$
E(x)=\frac{e^x-1}{x},\qquad
K(x,y)=\frac{yE(x)+xE(y)-2}{E(x)+E(y)}.
$$

Direct differentiation gives $tf'_{a,b}/f_{a,b}=-K(at,bt)$. At a given $t$, the comparison therefore requires $K(at,bt)\le K(ct,dt)$.

We first show that if $0<x\le y$, $x\le u\le v$, and $x+y\le u+v$, then

$$
K(u,v)\ \ge\ \min\{K(x,y),u\}. \tag{1}
$$

Here are the monotonicity details. The representation $E(x)=\int_0^1 e^{sx}\,ds$ shows that $E$ and $E-E'$ are increasing and $E(x)>1$ for $x>0$. After multiplication by $(E(x)+E(y))^2$, the first partial of $K$ is

$$
(y-x)E'(x)E(y)+(E(x)+E(y))E(y)+2E'(x).
$$

This is positive for $x\le y$. The difference of the first and second partials, after the same multiplication, is

$$
(y-x)\big(E'(x)E(y)+E'(y)E(x)\big)
+(E(y)-E(x))(E(y)+E(x))-2(E'(y)-E'(x)).
$$

It is nonnegative by the two monotonicities. Thus raising the smaller coordinate or balancing at fixed sum increases $K$ weakly. Also $K(x,x)=x-1/E(x)$ increases.

For fixed $u$, one has

$$
K(u,v)-u=\frac{(v-u)E(u)-2}{E(u)+E(v)}.
$$

While the numerator is negative the fraction increases. Afterwards $K(u,v)\ge u$.

If $v<y$, balance to $(x+y-v,v)$ and raise the first coordinate to $u$. If $u\le y\le v$, raise the first coordinate to $u$ and then apply the fraction bound. If $y<u$, first increase to $(y,y)$, continue up the diagonal to $(u,u)$, and again apply the fraction bound. This proves (1).

Now $K(ct,dt)\to ct$ as $d\to\infty$ for any fixed $t>0$, since $E(dt)$ grows faster than $dt$. Using (1) at $(x,y,u,v)=(at,bt,ct,dt)$ gives the equivalence

$$
\text{Every admissible }d\text{ works}
\quad\Longleftrightarrow\quad
K(at,bt)\le ct\quad\text{for every } t>0. \tag{2}
$$

A strict violation at just one $t$ persists against every sufficiently large integer $d$. The ratio then has negative derivative there. This proves the asserted eventual failure.

## Removing the continuous variable

If $c\ge b$, the cap in (2) is automatic since $K(at,bt)<bt$. If $c=a<b$, then $(b-a)tE(at)>2$ for sufficiently large $t$, so (2) fails. The integer test fails too, since $j=0$.

Suppose $a<c<b$. Put $h=b-a$, $j=c-a$, $k=b-c$ and $D=(a+b)(b-j)$. Clearing positive denominators, the cap becomes

$$
Q(t)=bk e^{at}-aj e^{bt}\le D.
$$

On the whole real line $Q'(t)=ab e^{at}(k-je^{ht})$ changes from positive to negative at $t_*=\log(k/j)/h$. The maximum there is $hk e^{at_*}$. If $t_*\le0$, this maximum is at most $hk<D$, because $D-hk=a(a+b+2k)>0$. Thus comparison with the whole-line maximum is exact even though (2) tests only positive $t$.

Raise $hk e^{at_*}\le D$ to the positive integer power $h$, use $e^{ht_*}=k/j$, and multiply by $j^a$. This yields exactly $(hk)^h k^a\le D^h j^a$, including equality.

## The two readings of the counterexample

For $p_{a,b}(x)=ax^{a-1}+bx^{b-1}-(a+b)x^{a+b-1}$, both rows satisfy

$$
\frac{p_{c,d}(3/4)}{p_{a,b}(3/4)}
-\frac{p_{c,d}(4/5)}{p_{a,b}(4/5)}>\frac1{300}.
$$

| Interpretation | $(a,b)$ | $(c,d)$ |
|---|---|---|
| Redundancies plus the originals | $(13,21)$ | $(14,41)$ |
| Exponents as printed in §4 | $(12,20)$ | $(13,40)$ |

The [rational check](verify.py) verifies the margin by cross multiplication. [AllocCases.lean](../../../lean/AllocCases.lean) proves the strict order failures. Both old and new densities are positive and continuous on the open interval, so the reversals persist on neighborhoods of the two points.

## Comparison with the earlier region

[Haidari, Sattari and Barmalzan (2022), pp. 115–117, equation (4)](https://www.researchgate.net/publication/363188947_On_Likelihood_Ratio_Ordering_of_Parallel_Systems_with_Two_Generalized_Exponential_Components/fulltext/6393719411e9f00cda30ee37/On-Likelihood-Ratio-Ordering-of-Parallel-Systems-with-Two-Generalized-Exponential-Components.pdf#page=7) reproduce the sufficient region $\Gamma=\Theta_2\cup\Theta_3\cup\Theta_5\cup\Theta_6\cup\Theta_7$ attributed to [Wang and Laniado (2015)](https://doi.org/10.1016/j.orl.2015.01.012). For an old pair $(a,b)$, the first three of those pieces require respectively $d\le b$, $d-b\le c-a$ or $d-b\le(c-a)/2$. The last two require $c\ge b$ or $c\ge(a+b)/2$.

The comparison $(2,5)\to(3,100)$ proved by the integer test satisfies none of these conditions. Even chaining those comparisons with [Wang and Cheng's directions of slope at most ten](https://www.columbia.edu/~bc2159/LRO2.pdf#page=5) cannot reach that target. Along any such chain the smaller size never decreases and the total never decreases, so the smaller size stays at most three and the total at least seven. The last two pieces remain unavailable. Every remaining step increases the larger size by at most ten times the increase of the smaller size. Telescoping would give a final larger size at most fifteen.
