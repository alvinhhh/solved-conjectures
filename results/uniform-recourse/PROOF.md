# A uniform square-root law for batch recourse of ordinal EF1 lotteries

## 1. Result

Two agents share $m$ goods and rank them identically. A lottery over complete allocations must give each good to each agent with probability $1/2$ and must split every full pair of consecutive ranks. When the common ranking is edited by moving at most $h$ goods, the lottery changes, and the recourse $R_h(m)$ is the least worst-case expected number of goods that change owner. We prove that $R_h(m)$ equals $\sqrt{(h-1/2)m}$ up to a relative error of order $(h/m)^{1/8}$, uniformly in $h$ and $m$. This answers [OP-4472](https://rainwangphy.github.io/aftd-platform/problems/#OP-4472) affirmatively.

**Definitions.** A ranking $\pi$ places the $m$ goods at ranks $0,1,\dots,m-1$. A *valid lottery* for $\pi$ is a probability law on the functions from goods to the two owners $0$ and $1$ such that

* each good has each owner with probability $1/2$, and
* every allocation of positive probability gives different owners to the goods at ranks $2i$ and $2i+1$ whenever $2i+1 \lt m$.

For odd $m$ the good at rank $m-1$ is therefore only required to be marginally fair. Two rankings are called $h$-neighbors if there is a set $D$ of at most $h$ goods such that the goods outside $D$ appear in the same order in both. A *rule* assigns a valid lottery to every ranking. It *achieves* $r$ if, for every pair of $h$-neighbors, the two assigned lotteries have a coupling whose expected Hamming distance is at most $r$. The coupling may depend on the pair. Finally $R_h(m)$ is the infimum of the values $r$ achieved by some rule. This is the published definition of [batch recourse](https://rainwangphy.github.io/aftd-platform/d/ordinal_ef1_batch_recourse/).

**Theorem 1.1.** Let $1\le h\le m$ be integers and put $S=\sqrt{(h-1/2)m}$. Then

$$\left|\frac{R_h(m)}{S}-1\right|^8\le 46^8 \frac hm .$$

More precisely, if $\eta=(h/m)^{1/8}\le 1/2$, then

$$(1-13\eta)S\le R_h(m)\le(1+15\eta)S .$$

**Relation to OP-4259.** The constant $\sqrt{h-1/2}$ comes from [OP-4259](https://rainwangphy.github.io/aftd-platform/problems/#OP-4259), which gives $R_h(m)/\sqrt m\to\sqrt{h-1/2}$ for each fixed $h$ as $m\to\infty$ through even integers. Theorem 1.1 is a quantitative form of that law which also covers every regime $h=o(m)$ and odd $m$. The rotation tests of Section 3 and the use of zones with tapered block lengths in Section 2 are ideas from the work on OP-4259. Two changes make the estimates uniform in $h$. In the upper bound, the randomness that places the blocks is attached to the goods themselves, so it follows them under arbitrarily large shifts. In the lower bound, an averaging argument over pairs of bins replaces a fixed finite set of windows. The proof below is self-contained.

**Notation.** Throughout, $\lambda=h/m$, $\eta=\lambda^{1/8}$ and $X=\sqrt{hm}$. Since $h\le 2(h-1/2)$, we have $S\le X\le\sqrt2 S$. We also use $h=\eta^4X$ and $m=\eta^{-4}X$. The indicator of an event $E$ is written $\mathbf 1[E]$.

**The dense range.** Suppose $\eta \gt 1/2$, that is, $\lambda \gt 2^{-8}$. Valid lotteries exist, for example by independently orienting the rank pairs with fair coins and tossing another fair coin for the last good when $m$ is odd. Hamming distance is at most $m$. Hence $0\le R_h(m)\le m$. Since $h-1/2\ge h/2$,

$$0\le\frac{R_h(m)}S\le\sqrt{\frac{2}{\lambda}} \lt \sqrt{512} \lt 23 \lt 46\eta .$$

The relative error is thus less than $46\eta$. It remains to prove the two-sided estimate when $\eta\le 1/2$, because $15\le46$. This is done in Sections 2 and 3.

## 2. Upper bound

### 2.1 A finite estimate

**Proposition 2.1.** Let $1\le h\le m$ and $w\ge2$ be integers, let $\Delta\ge2$ be an even integer, and let $0 \lt \varepsilon\le1$. Put $L=w\Delta$ and assume $w(w-1)\Delta^2/2\le m-1$. Then

$$R_h(m)\le\frac m{2L}+\left(h-\frac12\right)\frac L2+\frac\Delta4+\frac{\varepsilon m}2+\frac{(2w+1)h}{2\varepsilon\Delta}+5wh .$$

The proof occupies Sections 2.2 to 2.6. Put $n=2w-1$.

### 2.2 Zones and the rule

Split the ranks into $n$ consecutive zones with block lengths

$$\Delta,\ 2\Delta,\ \dots,\ (w-1)\Delta,\ w\Delta,\ (w-1)\Delta,\ \dots,\ 2\Delta,\ \Delta .$$

Write $L_t$ for the block length of zone $t$ and $s_t$ for its first rank. A zone with block length $i\Delta$ and $i \lt w$ has $i\Delta^2/2$ ranks, which is an even number, except that the last zone receives one more rank when $m$ is odd. The middle zone receives all other ranks. The side zones use $w(w-1)\Delta^2/2\le m-1$ ranks before the possible extra one, so the middle zone has a nonnegative even number of ranks. It may be empty. Every zone starts at an even rank.

Each good $g$ receives a mark, which is present with probability $\varepsilon$, a uniform shift $U_g\in[0,1)$, and fair coins $C(g,t,i)$ in $\lbrace0,1\rbrace$ indexed by zones $t$ and integers $i\ge0$. Each zone $t$ also has a virtual good $\star_t$, placed at rank $s_t$, with its own shift and coins. All these variables are independent.

Fix a ranking. For a rank $x$ in zone $t$ let $z(x)=2\lfloor x/2\rfloor$. The *reference* $y$ of $x$ is the last marked good with rank in $[s_t,z(x)]$, or $\star_t$ if no such good exists. The *block* of $x$ is the triple

$$k=(y,t,i),\qquad i=\left\lfloor\frac{z(x)-\mathrm{rank}(y)+\lfloor L_tU_y\rfloor}{L_t}\right\rfloor .$$

The good at rank $x$ goes to owner $C(k)+x$ modulo $2$.

Ranks $2i$ and $2i+1$ have the same value $z$, hence the same block, and so they have different owners. Given the marks and shifts, every owner is a fair coin. The rule therefore assigns a valid lottery to each ranking. As $x$ increases within a zone the reference moves forward, and while the reference is constant the index $i$ does not decrease. Each block is thus an interval of ranks.

### 2.3 The coupling

Let $\pi$ and $\sigma$ agree outside $D$ with $|D|\le h$. If $D$ is empty then $\pi=\sigma$ and the cost is $0$, so let $|D|\ge1$. Use the same marks, shifts and coins for both rankings, with one modification. In $\pi$ replace each coin $C(k)$ by $C(k)+f_\pi(k)$, and in $\sigma$ replace it by $C(k)+f_\sigma(k)$, where the corrections $f_\pi,f_\sigma$ depend only on the marks, the shifts and the triple $(\pi,\sigma,D)$. Given the marks and shifts, the modified coins are still independent and fair. Both marginal laws are therefore correct.

The correction $f_\pi(k)$ is defined as follows. Let the block $k$ occupy the ranks from $k^-$ to $k^+$ in $\pi$, and let $T_e$ be the rank of $e\in D$ in $\pi$. Then $f_\pi(k)$ is the parity of the number of $e\in D$ which either lie in an earlier block, or lie in block $k$ and satisfy $T_e-k^-\le k^+-T_e$. If $k$ does not occur in $\pi$, put $f_\pi(k)=0$. The correction $f_\sigma$ is defined in the same way from $\sigma$.

For a good $g$ let $N_\pi(g)$ be the number of goods of $D$ before $g$ in $\pi$. For $g\notin D$ let $a(g)$ be the number of goods outside $D$ before $g$. This number is the same in both rankings, and the rank of $g$ in $\pi$ is $a(g)+N_\pi(g)$. For $g\notin D$ let $e_\pi(g)$ be the indicator that $f_\pi$ at the block of $g$ differs from $N_\pi(g)$ modulo $2$. The quantity $e_\pi(g)$ is defined only for goods outside $D$.

If $e_\pi(g)=1$, then some $e\in D$ in the block of $g$ is counted by exactly one of $f_\pi$ and $N_\pi(g)$. Either $T_e$ is at least as near to $k^-$ as to $k^+$ and $g$ comes before $e$, or $T_e$ is nearer to $k^+$ and $g$ comes after $e$. In both cases $g$ lies in the block strictly on the nearer side of $e$. Hence

$$\sum_{g\notin D}e_\pi(g)\le\sum_{e\in D}\min(T_e-k_e^-,\ k_e^+-T_e), \tag{2.1}$$

where $k_e$ is the block of $e$. The same holds for $\sigma$.

The restriction to $g\notin D$ matters. An edited good at the first rank of its block contributes $0$ to the right side, although its own correction parity can disagree with $N_\pi$. Edited goods are paid for separately.

Let $g\notin D$. If $g$ has the same block $k$ in both rankings and $e_\pi(g)=e_\sigma(g)=0$, then both owners equal $C(k)+a(g)$ modulo $2$. If its blocks $k_\pi(g)$ and $k_\sigma(g)$ differ, its owners use two different coins and disagree with conditional probability $1/2$. Therefore the expected Hamming distance $H$ of the coupling satisfies

$$H\le|D|+\frac12 \mathbb E \bigl|\lbrace g\notin D \mid k_\pi(g)\ne k_\sigma(g)\rbrace\bigr|+\mathbb E\sum_{g\notin D}\bigl(e_\pi(g)+e_\sigma(g)\bigr). \tag{2.2}$$

### 2.4 End costs

An *edited position* is the rank of a good of $D$ in $\pi$ or in $\sigma$. There are $2|D|$ edited positions, counted with multiplicity.

Condition on the marks. Let $e\in D$ have rank $T$ in zone $t$ of one of the rankings, let $y$ be its reference, and let $z=z(T)$. The integer

$$v=\bigl(z-\mathrm{rank}(y)+\lfloor L_tU_y\rfloor\bigr)\bmod L_t$$

is uniform on $\lbrace0,\dots,L_t-1\rbrace$. The block of $e$ is contained in the ranks from $z-v$ to $z+L_t-v$, since other references and the end of the zone can only shorten it. As $T\in\lbrace z,z+1\rbrace$, the corresponding minimum in (2.1) is at most $\min(v+1,L_t-v)$. Its mean is at most $L_t/4+1/2$ because $L_t$ is even. Summing over edited positions, the last term of (2.2) is at most

$$\sum_{\text{edited positions}}\frac{L_t}4+|D| . \tag{2.3}$$

### 2.5 Goods whose blocks differ

We bound the expected number of $g\notin D$ with $k_\pi(g)\ne k_\sigma(g)$ in three steps.

**Step 1. Different zones.** Consider a zone boundary at rank $s$. The goods outside $D$ with rank less than $s$ form an initial segment of the common order in each ranking, and each segment has between $s-h$ and $s$ goods. At most $h$ goods outside $D$ therefore change sides. There are $n-1$ boundaries, so at most $(n-1)h$ goods outside $D$ change zones. Let $Y$ consist of $D$ and these goods. Then $|Y|\le nh$.

**Step 2. Exceptional goods.** From now on consider goods $g\notin D$ which have the same zone $t$ in both rankings. Call $g$ *exceptional* if it is marked, or if its reference in $\pi$ or its reference in $\sigma$ belongs to $Y$.

A real good $y$ is a reference only if it is marked. Given this, a rank $x\ge\mathrm{rank}(y)$ has reference $y$ only if there is no mark at the ranks from $\mathrm{rank}(y)+1$ to $z(x)$, and $z(x)\ge x-1$. The expected number of ranks with reference $y$, given that $y$ is marked, is at most

$$1+\sum_{j\ge0}(1-\varepsilon)^j=1+\frac1\varepsilon .$$

Allowing for both rankings, the expected number of exceptional goods is at most

$$\varepsilon m+2nh \varepsilon\left(1+\frac1\varepsilon\right)\le\varepsilon m+4nh .$$

A good that is not exceptional has the same reference in both rankings. To see this, suppose its reference $y$ in $\pi$ is real. Since $y\notin Y$, the good $y$ is outside $D$ and lies in zone $t$ in both rankings. Since $g$ is unmarked, $y\ne g$, so $y$ precedes $g$ in $\pi$ and hence also in $\sigma$. If $g$ has rank $x'$ in $\sigma$, then $y$ has rank at most $x'-1\le z(x')$ there. The reference $y'$ of $g$ in $\sigma$ is therefore real and is equal to $y$ or comes after $y$. By symmetry $y$ is equal to $y'$ or comes after $y'$. The goods $y,y'$ are both outside $D$, so their order is the same in both rankings, and $y=y'$. If neither reference is real, both are $\star_t$.

**Step 3. Different indices.** Let $g$ be a good that is not exceptional. Let $x,x'$ be its ranks in $\pi,\sigma$, let $y$ be its common reference, and put

$$\delta=\bigl(z(x)-\mathrm{rank}_\pi(y)\bigr)-\bigl(z(x')-\mathrm{rank}_\sigma(y)\bigr).$$

Both rankings use the same integer shift $\lfloor L_tU_y\rfloor$, which is uniform on $\lbrace0,\dots,L_t-1\rbrace$ given the marks. The two block indices therefore differ with conditional probability at most $|\delta|/L_t$.

Let $p_{\min}$ and $p_{\max}$ be the least and greatest edited positions. If $x\ne x'$, then $p_{\min}\le x\le p_{\max}$. Indeed, let $x \lt p_{\min}$. Then $N_\pi(g)=0$ and $x=a(g)$. If some good of $D$ preceded $g$ in $\sigma$, the first such good would have rank at most $a(g)=x \lt p_{\min}$, which is impossible. So $x'=a(g)=x$. The case $x \gt p_{\max}$ follows by reversing the order.

Suppose first that $y$ is real. Then $y\notin D$, because $g$ is not exceptional. The number of goods outside $D$ between $y$ and $g$ is the same in both rankings. If $N_\pi(y,g)$ and $N_\sigma(y,g)$ count the goods of $D$ between $y$ and $g$, then

$$\delta=N_\pi(y,g)-N_\sigma(y,g)-\bigl((x\bmod2)-(x'\bmod2)\bigr),$$

and hence $|\delta|\le N_\pi(y,g)+N_\sigma(y,g)+\mathbf 1[p_{\min}\le x\le p_{\max}]$. This formula could fail if $y$ were itself an edited good. That is why every good with a reference in $D$ was counted as exceptional, including the case where the two references agree.

If $e\in D$ is counted by $N_\pi(y,g)$, then there is no mark at the ranks from $T_e+1$ to $z(x)$. Since $z(x)\ge x-1$, the expected number of such ranks $x \gt T_e$ is at most $1/\varepsilon$. Summing over $e\in D$ and both rankings, and using $L_t\ge\Delta$, the terms $N_\pi$ and $N_\sigma$ contribute at most $2h/(\varepsilon\Delta)$ to the expected number of index changes.

Suppose next that $y=\star_t$. Then $\delta=z(x)-z(x')$, and $|x-x'|\le h$ gives $|\delta|\le h+\mathbf 1[p_{\min}\le x\le p_{\max}]$. A rank $x$ in zone $t$ has reference $\star_t$ with probability at most $(1-\varepsilon)^{x-s_t}$, so the expected number of such ranks is at most $1/\varepsilon$ in each zone. The terms $h$ contribute at most $nh/(\varepsilon\Delta)$ in total.

The indicator terms contribute at most $1/L_{t(x)}$ for each rank $x$ in $[p_{\min},p_{\max}]$, where $t(x)$ is the zone of $x$.

Adding the three steps, half of the expected number of goods $g\notin D$ whose blocks differ is at most

$$\frac{(n-1)h}2+\frac{\varepsilon m}2+2nh+\frac{(n+2)h}{2\varepsilon\Delta}+\sum_{x=p_{\min}}^{p_{\max}}\frac1{2L_{t(x)}} . \tag{2.4}$$

### 2.6 The main terms

The main terms in (2.3) and (2.4) are bounded by

$$Q=\sum_{\text{edited positions}}\frac{L_t}4+\sum_t\rho_t,\qquad \rho_t=\frac{|\text{zone }t|}{2L_t},$$

where the second sum runs over the zones from that of $p_{\min}$ to that of $p_{\max}$. For a side zone $\rho_t=\Delta/4$, with an extra $1/(2\Delta)$ in the last zone if $m$ is odd. For the middle zone

$$0\le\rho_w\le\frac{m-w(w-1)\Delta^2/2}{2L}=\frac m{2L}-\frac L4+\frac\Delta4 . \tag{2.5}$$

We claim that

$$Q\le\frac{hL}2+\rho_w+\frac1{2\Delta} . \tag{2.6}$$

Bound every edited position other than one copy each of $p_{\min}$ and $p_{\max}$ by $L/4$. These contribute at most $(h-1)L/2$. The last term of (2.6) covers the extra rank for odd $m$, so take $\rho_t=\Delta/4$ on all side zones. Let $p_{\min}$ lie in zone $b$ and $p_{\max}$ in zone $c$.

* If $b\le w\le c$, the position $p_{\min}$ together with the zones from $b$ to $w-1$ costs $b\Delta/4+(w-b)\Delta/4=L/4$. This also holds when $b=w$. By symmetry $p_{\max}$ and the zones after $w$ up to $c$ cost $L/4$. The middle zone adds $\rho_w$.
* If $c \lt w$, the position $p_{\min}$ and all zones from $b$ to $c$ cost $(c+1)\Delta/4\le L/4$, and $p_{\max}$ costs at most $L/4$. The case $b \gt w$ is symmetric.

This proves (2.6). By (2.5) and $\Delta\ge2$,

$$Q\le\frac m{2L}+\left(h-\frac12\right)\frac L2+\frac\Delta4+\frac14 .$$

The terms of (2.2) not yet counted are $|D|\le h$ from edited goods, $|D|\le h$ from (2.3), and the first four terms of (2.4). With $n=2w-1$, the terms that are multiples of $h$ alone, together with the $1/4$, satisfy

$$2h+\frac{(n-1)h}2+2nh+\frac14=5wh-h+\frac14\le5wh .$$

Also $n+2=2w+1$. Since the pair $\pi,\sigma$ was arbitrary, Proposition 2.1 follows.

### 2.7 Choice of parameters

Let $\eta\le1/2$. Put

$$w=\left\lceil\frac1\eta\right\rceil,\qquad L_0=\sqrt{\frac m{h-1/2}},\qquad \Delta=2\left\lfloor\frac{L_0}{2w}\right\rfloor,\qquad L=w\Delta,\qquad \varepsilon=w\lambda^{3/4}=w\eta^6 .$$

We have $w\ge2$ and $w\le2/\eta$. Since $L_0\ge\lambda^{-1/2}=\eta^{-4}$,

$$\frac{2w}{L_0}\le4\eta^3\le\frac12 .$$

Thus $\Delta$ is even and at least $4$. Also $L_0-2w \lt L\le L_0$, so $L=(1-\theta)L_0$ with $0\le\theta\le4\eta^3\le1/2$. Next, $L^2\le L_0^2\le2m$ gives

$$\frac{w(w-1)\Delta^2}2=\left(1-\frac1w\right)\frac{L^2}2\le m-\frac mw\le m-1,$$

because $w\le2\eta^{-1}\le2m^{1/8}\le m$. Finally $\varepsilon\le2\eta^5\le1$. Proposition 2.1 applies.

**Main terms.** We have $m/(2L_0)=(h-1/2)L_0/2=S/2$. Hence

$$\frac m{2L}+\left(h-\frac12\right)\frac L2=\frac S2\left(\frac1{1-\theta}+1-\theta\right)=S\left(1+\frac{\theta^2}{2(1-\theta)}\right)\le\left(1+\frac\theta2\right)S\le\left(1+\frac\eta2\right)S ,$$

where the last step uses $\theta/2\le2\eta^3\le\eta/2$.

**Errors.** Since $\lfloor u\rfloor\ge u/2$ for $u\ge1$, we have $\Delta\ge L_0/(2w)\ge\eta^{-4}/(2w)$. With $m=\eta^{-4}X$, $h=\eta^4X$, $2w+1\le3w$ and $w\le2/\eta$, the remaining terms are bounded as follows.

$$\frac{\varepsilon m}2=\frac{w\eta^2X}2\le\eta X$$

$$\frac{(2w+1)h}{2\varepsilon\Delta}\le\frac{3w^2\eta^4h}{\varepsilon}=3w\eta^2X\le6\eta X$$

$$5wh=5w\eta^4X\le10\eta^3X\le\frac{10}4\eta X$$

$$\frac\Delta4\le\frac{L_0}{4w}\le\frac{\sqrt2 X}{4wh}\le0.36 \eta X$$

The last line uses $L_0\le\sqrt{2m/h}=\sqrt2 X/h$ and $1/w\le\eta$. The sum of the errors is at most

$$\left(7+\frac{10}4+0.36\right)\eta X=9.86 \eta X\le9.86\sqrt2 \eta S\le14\eta S,$$

because $2\cdot9.86^2=194.4392 \lt 196=14^2$. Together with the main terms this gives

$$R_h(m)\le(1+15\eta)S .$$

## 3. Lower bound

Let $\eta\le1/2$ and let $r$ be achieved by some rule. We prove $r\ge(1-13\eta)S$. The same bound then holds for the infimum $R_h(m)$.

### 3.1 One law on words

Let $\rho$ be a permutation of the ranks that preserves the order of all but at most $h$ ranks. For every $\pi$, moving the good at each rank $x$ to rank $\rho(x)$ gives an $h$-neighbor of $\pi$. Choose $\pi$ uniformly at random and use the coupling of the two lotteries. Let $V_x$ be the owner of the good at rank $x$ before the move and $V'_x$ the owner of the good at rank $x$ after it. The new ranking is also uniform, so the words $V$ and $V'$ in $\lbrace0,1\rbrace^m$ have the same law. This law does not depend on $\rho$. Moreover

$$\sum_x\Pr\bigl(V_x\ne V'_{\rho(x)}\bigr)\le r ,$$

and $V_{2i}\ne V_{2i+1}$ almost surely whenever $2i+1 \lt m$.

Let $s(x,y)=\Pr(V_x=V_y)$. If the pairs $\lbrace x_j,y_j\rbrace$ are pairwise disjoint, then

$$\sum_j\bigl|s(x_j,y_j)-s(\rho(x_j),\rho(y_j))\bigr|\le r , \tag{3.1}$$

since the $j$-th term is at most the probability that $V$ and $V'\circ\rho$ differ at $x_j$ or at $y_j$, which is at most the sum of the two probabilities.

Put $q=\lfloor m/2\rfloor$ and

$$F(i)=\sum_{j \lt i}s(2j+1,2j+2),\qquad 0\le i\le q-1 .$$

This function is nondecreasing. If $V_{2j+1}\ne V_{2j+2}$ for all $j$ with $\lfloor x/2\rfloor\le j \lt \lfloor y/2\rfloor$, then $V$ alternates between ranks $x$ and $y$. By a union bound, for $x\le y \lt 2q$,

$$\bigl|s(x,y)-\mathbf 1[x\equiv y \bmod 2]\bigr|\le F(\lfloor y/2\rfloor)-F(\lfloor x/2\rfloor). \tag{3.2}$$

### 3.2 Bins

Put

$$K=\frac1\eta\ge2,\qquad J=\lceil hK^2\rceil,\qquad N=2J,\qquad W=\left\lfloor\frac qN\right\rfloor .$$

Since $hK^2\ge4$ we have $J\le2hK^2$, and $N\ge2h$. Since $q\ge(m-1)/2$ and $NW\ge q-N$,

$$NW\ge\frac m2\left(1-\frac1m-\frac{8hK^2}m\right)\ge\frac m2\bigl(1-\eta^8-8\eta^6\bigr) \gt 0 , \tag{3.3}$$

where $1/m\le\lambda=\eta^8$. In particular $W\ge1$.

For $0\le i \lt N$, bin $i$ consists of the rank pairs $\lbrace2c,2c+1\rbrace$ with $d_i\le c\le d_i+W-1$, where $d_i=iW$. Its mass is $a_i=F(d_i+W-1)-F(d_i)\ge0$. Put

$$\alpha_i=a_i+K,\qquad b_i=\frac W{4\alpha_i} .$$

**Lemma 3.1.** Let $E$ be a set of $2h$ bins. List $E$ in increasing order and match the first bin with the second, the third with the fourth, and so on. Then

$$\sum_{i\in E}b_i+\sum_{i\text{ inside}}\alpha_i\le R_*,\qquad R_*=\frac{r+4h+NK}{1-1/K} ,$$

where the second sum runs over the bins strictly between two matched bins. Moreover $\sum_i\alpha_i\le r+NK$.

*Proof.* In each bin of $E$ choose an even rank, to be specified below. If $A \lt B$ are the chosen ranks in two matched bins, let $\rho$ send $A$ to $B$ and send $x$ to $x-1$ for $A \lt x\le B$. All other ranks are fixed. Only the $h$ ranks of type $A$ need to be deleted to make $\rho$ order preserving. We apply (3.1) to the following pairs.

*Inside bins.* If bin $i$ lies strictly between two matched bins, use the pairs $(2j+1,2j+2)$ with $d_i\le j \lt d_i+W-1$. They move to $(2j,2j+1)$, which is always split. Their total contribution is $a_i$.

*Endpoint bins.* Let $l\ge0$ be an integer with $2l \lt W$, and let the chosen rank be $2c$ with $c-l$ and $c+l$ both in the bin. At a left endpoint $A=2c$ use the pairs $(A-u,A+u)$ for $1\le u\le2l$. At a right endpoint $B=2c$ use the pairs $(B+1-u,B+u)$ for $1\le u\le2l$. In each pair one rank is fixed and the other moves back by one, so the parity relation between the two ranks is reversed. By (3.2) the contribution of each pair is at least $1$ minus one increment of $F$ before the move and one after it. Each increment has the form $F(c+u')-F(c-v')$ with $0\le u',v'\le l$, and $u'+v'$ is its length. For $u=2t$ and $u=2t-1$ the four lengths are

$$2t,\ 2t-1,\ 2t-1,\ 2t-1\quad\text{at a left endpoint},\qquad 2t,\ 2t,\ 2t-2,\ 2t-1\quad\text{at a right endpoint}.$$

Both lists have sum $8t-3$, and

$$\sum_{t=1}^l(8t-3)=4l^2+l\le2l(2l+1).$$

There are $W-2l$ admissible values of $c$. On average over them, an increment of length $p$ is at most $p a_i/(W-2l)$, because each unit step of $F$ in the bin is covered at most $p$ times. The law of $V$ does not depend on $c$, so some admissible $c$ gives a contribution of at least

$$\beta_i(l)=2l\left(1-\frac{(2l+1)a_i}{W-2l}\right).$$

Contributions are also nonnegative.

*Choice of $l$.* We claim that in each bin some $l\ge0$ with $2l \lt W$ satisfies

$$\max(\beta_i(l),0)\ge\left(1-\frac1K\right)b_i-2 . \tag{3.4}$$

If $\alpha_i\ge W/4$ then $b_i\le1$ and $l=0$ works. Otherwise let $y=W/(2\alpha_i)$, so that $2 \lt y\le W/(2K)$, and let $2l$ be the largest even integer with $2l\le y$. Put $\kappa=1/(2K)\le1/4$. Then $W-2l\ge(1-\kappa)W$ and $2l\alpha_i\le W/2$. Since $a_i\le\alpha_i$,

$$\beta_i(l)\ge2l\left(1-\frac1{2(1-\kappa)}\right)-\frac{2l\alpha_i}{(1-\kappa)W}\ge2l \frac{1-2\kappa}2-\frac23 .$$

Here $1-2\kappa=1-1/K$, while $2l\ge y-2$ and $y/2=b_i$. The right side is therefore at least $(1-1/K)(b_i-1)-2/3$, which proves (3.4).

*Conclusion.* All pairs used stay inside their own bins and are pairwise disjoint. By (3.1) and (3.4),

$$\left(1-\frac1K\right)\sum_{i\in E}b_i-4h+\sum_{i\text{ inside}}(\alpha_i-K)\le r .$$

At most $N$ bins are inside. Moving $4h$ and $NK$ to the right and using $1-1/K\le1$ gives the first assertion.

For the second assertion let $\rho$ send $0$ to $2q-1$ and $x$ to $x-1$ for $1\le x\le2q-1$. The pairs $(2j+1,2j+2)$ with $0\le j\le q-2$ move to pairs that are always split, so (3.1) gives $\sum_ia_i\le F(q-1)\le r$. $\square$

### 3.3 Dominoes

For $0\le j \lt J$ let domino $j$ consist of the bins $2j$ and $2j+1$. Put

$$M_j=\alpha_{2j}+\alpha_{2j+1},\qquad \gamma_j=\frac W{2M_j},\qquad\text{so that}\qquad M_j\gamma_j=\frac W2 . \tag{3.5}$$

By the inequality of arithmetic and harmonic means, $b_{2j}+b_{2j+1}\ge W/M_j=2\gamma_j$.

Let $\mathcal T$ be a set of $h-1$ dominoes of least mass, let

$$\mu=\frac KJ\sum_i\alpha_i ,$$

and let $\mathcal G$ be the set of dominoes outside $\mathcal T$ with $M_j\le\mu$. Fewer than $J/K=\eta J$ dominoes have mass greater than $\mu$, and $h-1\le\eta^2J$. Therefore

$$|\mathcal G|\ge(1-\eta-\eta^2)J \gt 0 . \tag{3.6}$$

Let $A=\sum_{j\in\mathcal G}M_j$ and $P=\max_{j\in\mathcal G}\gamma_j$. For $j\in\mathcal G$ let $A_j^-$ and $A_j^+$ be the total masses of the dominoes of $\mathcal G$ before and after $j$. Define

$$\beta_1=\max_{j\in\mathcal G}(\gamma_j-A_j^-),\qquad\beta_2=\max_{j\in\mathcal G}(\gamma_j-A_j^+),$$

and let the maxima be attained at $j_1$ and $j_2$. The first and last dominoes of $\mathcal G$ show that $\beta_1,\beta_2\ge0$, and clearly $\beta_1,\beta_2\le P$.

**Lemma 3.2.** With $Y=\beta_1+\beta_2+2(h-1)P+A$ we have $Y\le R_*+2\mu$.

*Proof.* Every domino of $\mathcal T$ has mass at most that of any domino of $\mathcal G$, so the values $b_i$ of its two bins sum to at least $2P$.

Suppose $j_1\ne j_2$. Let $E$ consist of all bins of dominoes in $\mathcal T$ and, from each of $j_1$ and $j_2$, a bin with $b_i\ge\gamma_j$. This is a set of $2h$ bins. Dominoes of $\mathcal T$ outside the range between $j_1$ and $j_2$ are matched internally, with nothing inside. Between the two chosen bins the matched intervals leave out only the bins of dominoes in $\mathcal T$, so every domino of $\mathcal G$ strictly between $j_1$ and $j_2$ is inside.

If $j_1 \lt j_2$, the mass of these dominoes is

$$A-A_{j_1}^--A_{j_2}^+-M_{j_1}-M_{j_2}\ge A-A_{j_1}^--A_{j_2}^+-2\mu .$$

If $j_2 \lt j_1$, it is at least $A-A_{j_2}^--A_{j_1}^+-2\mu$, which is no smaller because $A_{j_2}^-\le A_{j_1}^-$ and $A_{j_1}^+\le A_{j_2}^+$. In both cases Lemma 3.1 gives

$$\gamma_{j_1}+\gamma_{j_2}+2(h-1)P+A-A_{j_1}^--A_{j_2}^+-2\mu\le R_* ,$$

which is the assertion.

Suppose $j_1=j_2=j$. Let $E$ consist of all bins of dominoes in $\mathcal T$ and both bins of $j$. Lemma 3.1 gives $2\gamma_j+2(h-1)P\le R_*$. Moreover $\beta_1+\beta_2+A=2\gamma_j-A_j^--A_j^++A=2\gamma_j+M_j\le2\gamma_j+\mu$. The assertion follows. $\square$

### 3.4 Optimization

For $j\in\mathcal G$ we have $\gamma_j\le\min(P,\beta_1+A_j^-,\beta_2+A_j^+)$. Lay the dominoes of $\mathcal G$ in order as consecutive intervals of lengths $M_j$ on $[0,A]$. For $u$ in the interval of $j$ we have $A_j^-\le u$ and $A_j^+\le A-u$. By (3.5),

$$\frac{|\mathcal G|W}2=\sum_{j\in\mathcal G}M_j\gamma_j\le I,\qquad I=\int_0^A\min(P,\ \beta_1+u,\ \beta_2+A-u) du . \tag{3.7}$$

**Lemma 3.3.** We have $4(2h-1)I\le Y^2$.

*Proof.* Let $p_i=P-\beta_i\in[0,P]$ and $p=p_1+p_2\le2P$. Put $v=A-p$. Then $Y=2hP+v$.

If $v\ge0$, the two sloping parts of the integrand do not overlap, so

$$I=PA-\frac{p_1^2+p_2^2}2\le PA-\frac{p^2}4=Pv+\left(Pp-\frac{p^2}4\right)\le Pv+P^2 .$$

Consequently

$$Y^2-4(2h-1)I\ge(2hP+v)^2-4(2h-1)(Pv+P^2)=\bigl(v-2(h-1)P\bigr)^2\ge0 .$$

If $v \lt 0$, put $u_0=\beta_1+\beta_2+A=2P+v$, so $0\le u_0\le2P$. The integral is at most the area of the full tent $\min(\beta_1+u,\beta_2+A-u)$ over $[-\beta_1,A+\beta_2]$, which is $u_0^2/4$. Also $Y=u_0+2(h-1)P\ge hu_0$. Since $h^2\ge2h-1$, we get $4(2h-1)I\le(2h-1)u_0^2\le Y^2$. $\square$

Combining (3.7) with Lemmas 3.2 and 3.3,

$$(2h-1)\cdot2W|\mathcal G|\le Y^2\le(R_*+2\mu)^2 . \tag{3.8}$$

### 3.5 Errors

We have $NK=2JK\le4hK^3=4\eta X$ and $4h=4\eta^4X\le\eta X/2$. By Lemma 3.1 and $J\ge hK^2$,

$$\mu\le\frac{K(r+NK)}J\le\frac{\eta(r+4\eta X)}h\le\eta(r+4\eta X).$$

Since $1/(1-\eta)\le1+2\eta$ for $\eta\le1/2$,

$$R_*+2\mu\le(1+2\eta)(r+4.5 \eta X)+2\eta(r+4\eta X)\le(1+4\eta)(r+4.5 \eta X).$$

On the other side, (3.3), (3.6), $N=2J$ and $(2h-1)m/2=S^2$ give

$$(2h-1)\cdot2W|\mathcal G|\ge(2h-1)NW(1-\eta-\eta^2)\ge S^2(1-\eta^8-8\eta^6)(1-\eta-\eta^2)\ge S^2(1-\eta-\eta^2-8\eta^6-\eta^8).$$

The last factor is at least $1-2\eta$, because $\eta+8\eta^5+\eta^7\le1$ for $\eta\le1/2$. Taking square roots in (3.8) and using $\sqrt{1-2\eta}\ge1-2\eta$ and $X\le\sqrt2 S$,

$$r\ge\left(\frac{1-2\eta}{1+4\eta}-4.5\sqrt2 \eta\right)S\ge\bigl((1-2\eta)(1-4\eta)-6.4 \eta\bigr)S\ge(1-13\eta)S .$$

This proves the lower bound and completes the proof of Theorem 1.1. $\blacksquare$

## 4. Remarks

1. The constant $46$ is needed only for the crude estimate in the dense range $h/m \gt 2^{-8}$. No attempt was made to optimize any constant, and we do not claim that the exponent $1/8$ is best possible.
2. For fixed $h$ and even $m\to\infty$, Theorem 1.1 recovers the limit in OP-4259. It also gives $R_h(m)\sim\sqrt{(h-1/2)m}$ along every sequence with $h/m\to0$. If in addition $h\to\infty$, this is $R_h(m)\sim\sqrt{hm}$.
3. An accompanying program, which uses only the Python standard library, tests the individual steps on finite cases. It enumerates all mark patterns for small $m$ in exact arithmetic and compares the resulting cost with Proposition 2.1. It also samples the coupling, including (2.1) by itself, and tests the rotations, the choice of $l$ in (3.4), Lemmas 3.2 and 3.3, and the final constants. These tests support the written argument and are not part of it.
