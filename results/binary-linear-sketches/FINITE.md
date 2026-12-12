# The exact finite region for binary linear sketches

For a fixed number $k$ of retained coordinates, **every length $n>k$ has the same optimality region**. One matrix with $k+1$ columns detects every failure of truncation. To prove the converse, we construct a channel that simulates each longer sketch by combining two shorter ones.

## The criterion

Let $Z\in\mathbb F_2^n$ have independent $\mathrm{Bernoulli}(p_i)$ coordinates under hypothesis $i\in\{0,1\}$, with $p_i\in[0,1]$ and $\rho_i=1-2p_i$. An observation dominates another if a single stochastic kernel produces the second law from the first under both hypotheses. Truncation reveals the first $k$ coordinates, where $0\le k\le n$.

**Theorem.** Truncation dominates every binary linear sketch of rank at most $k$ if $k=0$, $k=n$, $p_0=p_1$, or $\rho_0\rho_1\le0$. In all other cases put

$$
a=\frac{1-\max(|\rho_0|,|\rho_1|)}2,\qquad
b=\frac{1-\min(|\rho_0|,|\rho_1|)}2.
$$

Then $0\le a<b<1/2$, and truncation dominates every such sketch if and only if

$$
\boxed{g_k(a)\le g_k(b)},\qquad
g_j(p)=1-p+p\left(\frac p{1-p}\right)^j. \tag{1}
$$

This also gives the finite region asked for by [Cung, Girish and Telatar, §1.3](https://arxiv.org/pdf/2611.03979v1#page=4). Let $X$ be uniform on $\mathbb F_2^n$ independently of $Z$, and set $Y=X+Z$. For linear encoders $AX,BY$ of ranks $k_A,k_B\le n$, use $k=\min(k_A,k_B)$ and retain the same first $k$ coordinates of $X$ and $Y$.

Indeed, suppose $k_A=k$. Given $AZ$, draw an independent uniform $W$ and return $(AZ+AW,BW)$. This has the law of $(AX,BY)$ because $Y$ is uniform independently of $Z$. Conversely, both encoders can use the same rank-$k$ matrix, extending its rows to a basis of the required dimension at the larger encoder if needed. Summing the common outputs recovers $AZ$. The same equivalence holds for truncation, and interchanging parties covers $k_B=k$. See [Proposition 1](https://arxiv.org/pdf/2611.03979v1#page=7) and [the experiment in the companion proof](PROOF.md#the-experiment).

Rank zero gives a constant sketch, and full input permits direct evaluation. For identical parameters, ignore the input and sample the target's common law. The case $\rho_0\rho_1\le0$ is [Cung, Girish and Telatar, Theorem 1](https://arxiv.org/pdf/2611.03979v1#page=7). Any lower rank is covered by extending a row basis and postprocessing. For the remaining cases, complement all noise bits if both correlations are negative, then order the hypotheses. Complementation translates each sketch by a known vector, so the resulting parameters are precisely $a,b$ above.

**Necessity.** On $k$ raw bits the likelihood ratio under $a$ relative to $b$ is at most $((1-a)/(1-b))^k$, attained at zero. The same bound holds for any simulated event by multiplying the atom inequalities by conditional event probabilities and summing. For $[I_k\mid\mathbf 1\mid 0]$, padded with zero columns to length $n$, the output vanishes exactly when the first $k+1$ bits all agree. Its probability is

$$
(1-p)^{k+1}+p^{k+1}=(1-p)^k g_k(p).
$$

The event bound gives (1). In particular (1) excludes $a=0$ since $g_k(0)=1>g_k(b)$.

## Induction and the first extra column

Assume (1) and write

$$
s=\frac a{1-a},\qquad t=\frac b{1-b},\qquad \beta=1-2a.
$$

We have $0<s<t<1$. For every $1\le j\le k$ we also have $g_j(a)\le g_j(b)$. Indeed, this is equivalent to $(1-t^j)/(1-s^j)\le a/b$. The ratio is $(1-t)/(1-s)$ times the weighted mean of $(t/s)^i$ with weights $s^i$ for $0\le i<j$, so it increases with $j$.

We induct on $n$ for all budgets $k$ with $k=0$ or $g_k(a)\le g_k(b)$ and all linear maps $A:\mathbb F_2^n\to V$ with $\dim V\le k$. Taking $V$ to be the image covers every sketch of the stated rank. For $k=0$ or $n\le k$ the simulation is immediate. Deleting a column $c$ leaves a map $B$ on $n-1$ bits. If $F_p$ denotes its output law, the target mass at $y$ is

$$
(1-p)F_p(y)+pF_p(y+c),\qquad p\in\{a,b\}. \tag{2}
$$

First let $n=k+1$. The columns are dependent since $\dim V\le k$. Delete a column in a nonzero dependence, so $c=Bh$ for some $h\in\mathbb F_2^k$. It suffices to imitate translation of the raw word by $h$ with probability $p$, then apply $B$. For $h=0$ do nothing. Otherwise partition the words into pairs $\{x,x+h\}$ and leave equal-weight pairs unchanged. For a positive Hamming weight gap $j$, flip the heavier word to the lighter with probability $H$ and the lighter to the heavier with probability $L$, where

$$
H=\frac{g_j(b)-g_j(a)}{t^j-s^j},\qquad
L=a(1-s^j)+Hs^j.
$$

Here $H\ge0$ by (1) at $j$, and $H=b-(b-a)(1-s^j)/(t^j-s^j)<b$. Thus $L$ is a convex combination of two probabilities. For $p=a,b$, the heavier word has mass $r_p=(p/(1-p))^j$ times the lighter one's mass. The definitions give $L-p=(H-p)r_p$ at both parameters. Hence the net mass moved from light to heavy, in units of the lighter mass, is $L-Hr_p=p(1-r_p)$ as required.

## Reinstating a deleted column

Let $n\ge k+2$ and $k\ge1$. We will find a column for which the deletion law satisfies

$$
F_b(y+c)\ge\beta F_b(y)\quad\text{for all }y\in V. \tag{3}
$$

First we show how (3) closes the induction. A zero column can simply be discarded. Otherwise let $\pi:V\to V/\langle c\rangle$ be the quotient, whose fibers are pairs $\{y,y+c\}$. By induction we have two kernels.

* $K$ simulates $B$ using all $k$ raw bits.
* $J$ simulates $\pi B$ using the first $k-1$ bits, since the quotient has dimension at most $k-1$. The last bit is independent of this simulation.

Both yield the same pair masses $M_p(y)=F_p(y)+F_p(y+c)$. We use the spare bit in the second simulation to adjust how this mass splits within each pair. Set

$$
v_y=\frac{F_b(y)-F_b(y+c)}{M_b(y)}
$$

with value zero for an empty pair. Then $v_{y+c}=-v_y$ and (3) in both directions gives $|v_y|\le(1-\beta)/(1+\beta)=s$. Define

$$
R=2(1-b)s,\qquad D_y=(b-a)(s+v_y),\qquad
E_e(y)=R/2+(b-e)v_y\quad(e=0,1).
$$

On input $(z,e)$, where $e$ is the last bit, give output $y$ probability

$$
(1-R-D_y)K((z,e),y)
+D_{y+c}K((z,e),y+c)
+E_e(y)J(z,\pi y). \tag{4}
$$

All weights are nonnegative. Indeed $0\le D_y\le2(b-a)s$, so $R+D_y\le2(1-a)s=2a<1$, and $|b-e|\le1-b$ gives $E_e(y)\ge0$. The two $K$ terms sum over outputs to $1-R$ by translation, while $E_e(y)+E_e(y+c)=R$ gives total $R$ for the $J$ term.

At parameter $p$, independence of the last bit gives output mass

$$
\begin{aligned}
&(1-R-D_y)F_p(y)+D_{y+c}F_p(y+c)
 +\bigl(R/2+(b-p)v_y\bigr)M_p(y)\\
&\qquad=(1-a)F_p(y)+aF_p(y+c)+(a-p)v_yM_p(y),
\end{aligned}
$$

using $R/2+(b-a)s=a$. At $p=a$ the correction vanishes. At $p=b$ we have $v_yM_b(y)=F_b(y)-F_b(y+c)$, even for empty pairs. Thus (4) gives (2) under both hypotheses with no knowledge of which one holds.

## Choosing the column

Restrict $A$ to any $k+2$ columns. By rank-nullity the restricted map has two linearly independent kernel vectors $u,v$, which we extend by zeros. Write $|x|$ for Hamming weight. We will use either a short dependence or two dependencies together.

**A short dependence.** If some $x\in\{u,v,u+v\}$ has $2|x|\le k+2$, delete a column in its support. Removing the corresponding coordinate from $x$ leaves $h$ with $Bh=c$ and $2d\le k$ for $d=|h|$. Translation by $h$ carries each fiber of $B$ bijectively to the fiber shifted by $c$. Each flipped bit multiplies its probability by $t$ or $1/t$, so

$$
F_b(y+c)\ge t^d F_b(y).
$$

**Two dependencies.** Otherwise partition the union of the supports of $u,v$ according to the three nonzero patterns $(u_i,v_i)$. The three pairwise unions are exactly the supports of $u,v,u+v$. If a class were empty, the two others would each have size greater than $(k+2)/2$, which is impossible.

Choose a smallest class $S$ and call the others $T,U$. Delete a column in $S$. Let $h$ and $w$ be the indicators of $S\cup T$ and $T\cup U$ with the deleted coordinate removed. Then $Bh=c$, $Bw=0$, and

$$
d=|S|-1,\qquad m=|T|+|U|,\qquad
3d+1\le k,\qquad d+m\le k+1.
$$

Partition each fiber into pairs $\{x,x+w\}$. Up to the common factor $(1-b)^{n-1}$, the mass of such a pair is

$$
t^\ell(t^i+t^{m-i}),
$$

where $\ell$ and $i$ count the ones of $x$ outside and inside the support of $w$, respectively. The parenthesis lies between $2t^{m/2}$ and $1+t^m$ by AM–GM and $(1-t^i)(1-t^{m-i})\ge0$. Translation by $h$ takes pairs bijectively to pairs in the shifted fiber and increases $\ell$ by at most $d$. Summing the pair bounds gives

$$
F_b(y+c)\ge \frac{2t^{d+m/2}}{1+t^m}F_b(y).
$$

For fixed $d$ the factor decreases with $m$, since $2z/(1+z^2)$ increases for $0\le z\le1$ and $z=t^{m/2}$ decreases. Substituting $m=k+1-d$ gives $2t^{(k+1+d)/2}/(1+t^{k+1-d})$, which decreases with $d$. Taking $d=(k-1)/3$ therefore gives the lower bound

$$
B_k(t)=\frac{2t^{(2k+1)/3}}{1+t^{(2k+4)/3}}.
$$

It remains to prove $t^d\ge\beta$ when $2d\le k$, and $B_k(t)\ge\beta$ for all $k\ge1$. These inequalities will establish (3) and finish the proof.

## Scalar bounds

For every $1\le j\le k$, (1) at $j$ gives $b-a\le bt^j-as^j$. Thus $a\ge b(1-t^j)$, giving the first bound below since $b=t/(1+t)$. For the second, use $a(t-s)=(b-a)(1+t)s$ to obtain

$$
bt^j-as^j=(b-a)t^j+a(t^j-s^j)
\le (b-a)t^j+aj(t-s)t^{j-1}
\le (b-a)t^j[1+j(1+t)].
$$

Consequently

$$
\beta\le C_j(t)=\frac{1-t+2t^{j+1}}{1+t},
\qquad
1\le t^j[1+j(1+t)]. \tag{5}
$$

### Short dependence

The case $d=0$ is immediate. For $1\le d\le k/2$, use AM–GM on the geometric sum and then (5) at $2d$ to get

$$
d(1-t^2)t^{d-1}
\le (1-t^2)\sum_{i=0}^{d-1}t^{2i}
=1-t^{2d}\le 2d(1+t)t^{2d}.
$$

Thus $1-t\le2t^{d+1}$, so

$$
(1+t)(t^d-C_{2d}(t))
=(1-t^d)(2t^{d+1}-(1-t))\ge0.
$$

It follows that $t^d\ge\beta$.

### Two dependencies

To prove $B_k(t)\ge C_k(t)$, put $x=t^{1/3}$ and write

$$
\begin{aligned}
H_k(x)&=x^{3k}\bigl(1+k(1+x^3)\bigr),\\
P_k(x)&=2x^{2k+1}(1+x^3)
 -(1+x^{2k+4})(1-x^3+2x^{3k+3}).
\end{aligned}
$$

By (5), $H_k(x)\ge1$. Clearing the positive denominators, we need $P_k(x)\ge0$. For $k=1$ this is immediate from

$$
P_1(x)=(1-t)\bigl(2t^3+H_1(x)-1\bigr).
$$

For $k\ge2$ let $S_j(x)=1+x+\cdots+x^{j-1}$. Expanding $(1-x)S_j(x)=1-x^j$ gives

$$
\begin{aligned}
\frac{P_k(x)}{x^2(1-x)}
={}&-x^{-2}-x^{-1}-1+2x^{2k-1}S_{k+2}(x)\\
&+x^{2k+2}S_{3k+3}(x)+x^{2k+5}S_{3k}(x).
\end{aligned}
$$

Every term is nondecreasing on $(0,1)$. Thus it suffices to find $0<q\le x$ with $P_k(q)\ge0$.

**Ranks 2 through 9.** Take $q=m/100$ from the table. Since $H_k$ is strictly increasing and $H_k(q)<1$, we have $q<x$.

$$
\begin{array}{c|rrrrrrrr}
k&2&3&4&5&6&7&8&9\\ \hline
m&78&82&84&86&87&88&89&90\\
\lfloor1000 H_k(q)\rfloor&889&947&909&955&892&871&893&963\\
\lfloor1000 P_k(q)\rfloor&10&52&41&66&45&41&52&76
\end{array}
$$

For an integer check, set $N=100$, $A_j=m^j$ and $D_j=N^j$. The two rows are obtained by multiplying the following numerators by $1000$ and taking the integer quotients by $D_{3k+3}$ and $D_{5k+7}$, respectively.

$$
\begin{aligned}
D_{3k+3} H_k(q)
 &=A_{3k}\bigl(D_3+k(D_3+A_3)\bigr),\\
D_{5k+7} P_k(q)
 &=2A_{2k+1}(D_3+A_3)D_{3k+3}\\
 &\quad -(D_{2k+4}+A_{2k+4})
 \bigl((D_3-A_3)D_{3k}+2A_{3k+3}\bigr).
\end{aligned}
$$

**Ranks 10 and above.** Take the unique $q\in(0,x]$ with $H_k(q)=1$, which exists by continuity and strict increase from zero. We have $q>9/10$ since

$$
H_k(9/10)\le (9/10)^{3k}(1+2k)<1.
$$

Indeed $21\cdot9^{30}<10^{30}$, and the ratio of successive upper bounds is at most $(9/10)^3\cdot23/21<1$. Set $L=q^{-k}$. Then $L^3=1+k(1+q^3)>(5/2)^3$. At this root,

$$
\begin{aligned}
\frac{B_k(q^3)}{q^{3k}}
 &=\frac{2qL^3}{L^2+q^4}
 \ge \frac{45}{29}L,\\
\frac{C_k(q^3)}{q^{3k}}
 &=1+\frac{1-q^3}{1+q^3}(L^3-1)
 =1+k(1-q^3)\le 1+3\log L.
\end{aligned}
$$

The first bound uses $L^2/(L^2+1)\ge25/29$ and $q>9/10$. The last uses $1-q^3\le-\log(q^3)$. Finally,

$$
1+3\log L\le \frac{45}{29}L\qquad(L\ge5/2).
$$

At $5/2$ this follows from $\log(5/2)<19/20$, since for $z=19/20$ we have $e^z\ge1+z+z^2/2+z^3/6=122119/48000>5/2$. For larger $L$ the derivative of the left side is $3/L\le6/5<45/29$.

Thus $P_k(q)\ge0$ in every remaining case. Monotonicity of the normalized polynomial gives $P_k(x)\ge0$, so $B_k(t)\ge C_k(t)\ge\beta$. This proves (3), completes the induction, and establishes the criterion at every length.
