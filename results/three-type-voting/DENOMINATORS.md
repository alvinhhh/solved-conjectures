# Every denominator occurs at the unique optimum

[Freixas and Kurz, §6, p. 27](https://arxiv.org/pdf/1103.0868v2#page=27) report denominators $2,3,5$ at fractional real optima and suggest they are unbounded. In fact for **every $d\ge2$** there is a three-type weighted game for which each of the three optimal weights has reduced denominator $d$. The optimal quota has reduced denominator $d/\gcd(d,2)$.

The optimization is the margin-one real linear program (6) in their paper. Our vector minimizes all coordinates simultaneously. In particular this is the unique solution when minimizing the sum of the voter weights, with multiplicities.

## The family

Set
$$
 p=d+1,\qquad b=dp-1,\qquad a=d^2+pb,\qquad
 l=\frac{ba+pa-d}{pb},\qquad f=a-l .
$$
These integers satisfy
$$
 p<b<a,\qquad ba\equiv d\pmod p,\qquad pa\equiv d\pmod b .
$$
Indeed $b\equiv-1$, $a\equiv1$ modulo $p$ and $pd\equiv1$ modulo $b$. The integers $p,b,a$ are pairwise coprime. These facts give $l\in\mathbb Z$, and $0<l<a$ since $1/p+1/b<1$ and $a(p+b)>d$.

Take class sizes $p,b,a$. Let $N=(ba,pa,pb)$. Give the classes weights $N$ and use quota $2pba$. Equivalently, subtract the profile $(p-1,b-1,l)$ from each voter count triple. In these translated coordinates the box and winning condition are
$$
 \mathcal B=[1-p,1]\times[1-b,1]\times[-l,f],\qquad
 N\cdot X\ge d.
$$
For $v=(1,1,f)$ and $r=(p,b,a)$ the three points $M_i=v-r_i e_i$ all have score $d$, since $N\cdot v=pba+d$. The origin loses.

## An empty interval of scores

No integer profile of $\mathcal B$ has $N$-score $t$ with $1\le t<d$. In fact reduction modulo $p,b$ forces its first two coordinates to be
$$
 x=-t,\qquad y=\frac{t-(d-t)b}{d}.
$$
Both values lie strictly between the endpoints of their intervals, hence are the unique representatives. For the second value use $b\equiv-1\pmod d$. Solving the score equation for $z$ then gives
$$
 z-f=(d-t)\left(\frac a{pd}+\frac a{db}-\frac1{pb}\right)>0 .
$$
Thus $w=N/d$ is feasible at margin one. Its untranslated quota is $2pba/d$, forced by the origin and the three $M_i$ in the translated box.

## Simultaneous optimality

The inverse of the matrix with rows $M_i$ has columns
$$
 C_i=(v_i w-e_i)/r_i.
$$
This follows by pairing each column with each row. All entries are positive since $v_i\ge1$ and $w_i>1$. Every feasible $w'$ satisfies $M_i\cdot w'\ge1$ by the losing origin, so
$$
 w'=w+\sum_i(M_i\cdot w'-1) C_i\ge w.
$$
Each class is pivotal since its positive unit vector belongs to the translated box and wins. The three different weights also belong to distinct voter types. Otherwise averaging two equivalent classes across all their members would retain the gap while decreasing a coordinate, contradicting the lower bound.

Finally $p,b,a$ are congruent to $1,-1,-1$ respectively modulo $d$. Thus no factor of $d$ cancels from any weight and precisely $\gcd(2,d)$ cancels from the quota. The least common denominator of the entire solution is $d$.

## Integer weights on the same family

For comparison, the least integer weights are $Z=w+C_2$. They are integral since
$$
 Z\cdot X=\frac{(b+1)N\cdot X-dy}{db}
$$
has integral coefficients by the congruences above. On winners this is at least one by $y\le1$, and on losers it is less than one by $y\ge1-b$.

Every integral solution to the three tight constraints has form $w+\sum k_i C_i$, $k_i\in\mathbb Z_{\ge0}$. Modulo $\mathbb Z^3$ the columns have residues $w,-w,w$ by $p\equiv1$, $b\equiv-1$ modulo $d$ and $\sum C_i=w$. If $k_2=0$ then $k_1+k_3\ge d-1$. Also $C_1,C_3\ge C_2$. The only entries needing comparison follow from
$$
 w_1(1-p/b)=a(b-p)/d>1,\qquad
 w_3(f-a/b)>1 .
$$
For the second use $f-a/b=a(1-1/p-2/b)+d/(pb)$, where $p\ge3,b\ge5,a\ge19$. Thus every feasible integer vector dominates $Z$. Its original quota is $1+Z\cdot(p-1,b-1,l)$, forced by zero and $M_1$ in the translated box.
