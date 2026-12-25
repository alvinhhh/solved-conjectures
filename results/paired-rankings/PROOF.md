# Simultaneous recourse bounds for two rankings

## The question

Two agents rank the same $m$ goods, where $m\ge 4$ is even. A planner allocates the goods by a lottery that gives each good to each agent with probability $1/2$ and always separates the first and second good of each ranking, the third and fourth, and so on. When the rankings are revised, the lottery must change with them. We ask how many goods change owner when the planner has to fix one rule in advance, without knowing how much the agents disagree or how large a revision will be.

This is problem OP-4471 of the AFTD list [1]. Let $K$ bound the Kendall distance between the two rankings of a profile, and let $h$ bound the number of goods that move in each ranking. The problem asks whether, up to absolute constants, the best achievable cost curves are described by

$$
B_L(K,h)=\min\left(m,\ K+\frac{m}{L}+hL\right),\qquad L\in\lbrace 1,\dots,m\rbrace .
$$

We prove that the answer is yes in the following sense. Each curve is achieved, up to an absolute constant, by a rule that uses one random seed for all profiles, and every rule is bounded below by one of the curves, even if an optimal coupling is chosen separately for each revision.

## Definitions and results

Positions in a ranking are numbered $0,\dots,m-1$ and $n=m/2$. A ranking $\pi$ maps positions to goods, and its *pairs* are $\pi(2i),\pi(2i+1)$ for $0\le i\le n-1$. A *profile* is an ordered pair of rankings $P=(\pi_1,\pi_2)$. Its Kendall distance $\mathrm{kd}(P)$ is the number of pairs of goods that $\pi_1$ and $\pi_2$ order differently.

An *allocation* gives each good an owner in $\lbrace 0,1\rbrace$. It *splits* a ranking if the two goods of every pair of that ranking have different owners. A *rule* $\mu$ assigns to every profile $P$ a probability law $\mu_P$ on allocations that split both rankings of $P$, with each good owned by each agent with probability $1/2$.

Let $h\ge1$. Two rankings are *within* $h$ *moves* of each other if they order the remaining goods in the same way after some set of at most $h$ goods is deleted. This describes a revision that moves at most $h$ goods. Two profiles are within $h$ moves of each other if this holds for their first rankings and for their second rankings.

Write $\mathrm{Ham}(a,b)$ for the number of goods with different owners in $a$ and $b$. Let $W(\mu_P,\mu_Q)$ be the minimum of the expectation of $\mathrm{Ham}(a,b)$ over all couplings of $a\sim\mu_P$ and $b\sim\mu_Q$. This is a metric on laws. The worst-case cost of $\mu$ is

$$
C_\mu(K,h)=\max W(\mu_P,\mu_Q),
$$

where the maximum is over all profiles $P,Q$ within $h$ moves of each other with $\mathrm{kd}(P)\le K$ and $\mathrm{kd}(Q)\le K$. A *common-seed rule* has the form $a=F(P,\omega)$, with one function $F$ and one random seed $\omega$ whose law does not depend on $P$. The seed couples all the laws at once, and for every fixed $P$ and $Q$

$$
W(\mu_P,\mu_Q)\le \mathbb E\left[\mathrm{Ham}(F(P,\omega),F(Q,\omega))\right].
$$

**Theorem 1.** Let $m\ge 4$ be even.

(a) For every integer $1\le L\le m$ there is a common-seed rule $F_L$ such that, for all real $K\ge 0$ and $h\ge 1$ and all profiles $P,Q$ within $h$ moves of each other and with Kendall distance at most $K$,

$$
\mathbb E\left[\mathrm{Ham}(F_L(P,\omega),F_L(Q,\omega))\right]\le \min\left(m,\ 8K+\frac{m}{L}+2hL\right)\le 8B_L(K,h).
$$

(b) For every rule $\mu$ there is an integer $1\le L\le m$ such that, for all real $K\ge 0$ and $h\ge 1$,

$$
C_\mu(K,h)\ge \frac{1}{203}B_L(K,h).
$$

In (b) the number $L$ depends on $\mu$ but not on $K$ or $h$.

**Corollary 2 (known budgets).** For real $K\ge 0$ and $1\le h\le m$, the smallest possible value of $C_\mu(K,h)$ over all rules lies between $1/203$ and $8$ times $\min(m,K+\sqrt{hm})$.

**Corollary 3 (unknown $h$).** For every rule $\mu$ there is an integer $1\le h\le m$ with

$$
C_\mu(0,h)\ge \frac{m^{1/6}}{96\sqrt2}\sqrt{hm}.
$$

Conversely, the rule $F_L$ with $L=\lceil m^{1/3}\rceil$ has worst-case cost at most $5m^{1/6}\sqrt{hm}$ at $K=0$ for all real $1\le h\le m$.

So even when the agents always agree, not knowing $h$ costs a factor of exact order $m^{1/6}$ compared with the best rule for a known $h$.

### How the statement is read

* **Order of maximum and expectation.** The cost is a maximum of expectations. The two profiles are fixed before the seed is drawn. Nothing is claimed about the expected cost of the worst revision chosen after seeing the seed.
* **Real and integer budgets.** Kendall distances and numbers of moved goods are integers, so $C_\mu(K,h)=C_\mu(\lfloor K\rfloor,\lfloor h\rfloor)$. The curve $B_L$ does change between integers. The theorem covers all real budgets $K\ge 0$ and $h\ge1$, and in particular all integer ones. In the lower bound we work with integer $h$ first and pay a factor of $2$ to pass to real $h$.
* **Deletion sets.** The two rankings may use different deletion sets. The theorem is also true, with the same proof, if one set of at most $h$ goods must serve both rankings. The upper bound covers a larger class of revisions, and every revision used in the lower bound has a common deletion set.

## The upper bound

Compare the two pairings of a profile by drawing an edge between two goods for each ranking that pairs them. Every good has one edge from each ranking, so the graph is a disjoint union of even cycles that alternate between the two rankings. Two goods paired by both rankings form a cycle of length $2$. The other cycles are called *long*.

**Lemma 1.** At most $4 \mathrm{kd}(P)$ goods lie on long cycles.

*Proof.* Let $\tau=\pi_2^{-1}\pi_1$, a permutation of the positions with $\mathrm{kd}(P)$ inversions. Every position moved by $\tau$ takes part in an inversion. Indeed, if $\tau(i)>i$, then the positions after $i$ cannot all be sent to values above $\tau(i)$, because there are too few such values, so some $j>i$ has $\tau(j) < \tau(i)$. The case $\tau(i) < i$ is symmetric. Each inversion involves two positions, so at most $2 \mathrm{kd}(P)$ goods have different positions in the two rankings. If both goods of a pair of $\pi_1$ keep their positions, then they are also a pair of $\pi_2$. Hence at most $2 \mathrm{kd}(P)$ pairs of $\pi_1$ lie on long cycles, and these contain at most $4 \mathrm{kd}(P)$ goods. $\square$

**The seed.** For each good $g$ draw a mark, present with probability $1/L$, and a uniform bit $\xi_g$. Draw one more uniform bit $\xi_\ast$. All these choices are independent. The marks belong to the goods and not to the positions.

**The base rule $G$.** Let $\pi$ be a ranking. For the pair at positions $2i,2i+1$, let $\gamma$ be the last position $\gamma\le 2i+1$ that holds a marked good. The good at position $j\in\lbrace 2i,2i+1\rbrace$ receives the owner

$$
\xi_{\pi(\gamma)}+(j-\gamma)\pmod 2 .
$$

If no such $\gamma$ exists, it receives $\xi_\ast+j$ modulo $2$. The two goods of a pair use the same bit and have opposite parities, so $G(\pi,\omega)$ splits $\pi$. The bits are independent of the marks, so each owner is uniform.

**The rule $F_L$.** Start from $G(\pi_1,\omega)$. On each long cycle, keep the owner of the good that comes first in $\pi_1$ and let the owners alternate around the cycle from there. On cycles of length $2$ change nothing. The result splits both rankings. The good that is kept on each cycle depends only on $P$, so every owner is still uniform. By Lemma 1,

$$
\mathrm{Ham}(F_L(P,\omega),G(\pi_1,\omega))\le 4 \mathrm{kd}(P)\qquad\text{for every }\omega. \tag{1}
$$

**Lemma 2.** If $\pi$ and $\pi'$ are within $h$ moves of each other, where $h$ is an integer, then

$$
\mathbb E\left[\mathrm{Ham}(G(\pi,\omega),G(\pi',\omega))\right]\le \frac mL+2hL .
$$

*Proof.* Fix a deletion set $D$ with at most $h$ goods, and let $S$ be the set of remaining goods, which both rankings put in the same order. For $g\in S$ let $\eta(g)$ be the last marked good of $S$ that is equal to $g$ or before it. If there is none, then $\eta(g)$ is undefined. Call $g$ *clean* in $\pi$ if two conditions hold.

1. No good of $D$ lies between $\eta(g)$ and $g$ in $\pi$. If $\eta(g)$ is undefined, no good of $D$ lies before $g$.
2. The partner of $g$ in $\pi$ is not a marked good placed after $g$.

Suppose that $g$ is clean in $\pi$. By condition 2, the marked good used for the pair of $g$ is the last marked good that is equal to $g$ or before it in $\pi$. By condition 1 this good is $\eta(g)$, or there is none if $\eta(g)$ is undefined. The difference between the positions of $g$ and $\eta(g)$ is the number of goods of $S$ after $\eta(g)$ up to and including $g$. If $\eta(g)$ is undefined, the position of $g$ is the number of goods of $S$ before $g$. These numbers depend only on the order of $S$. Therefore a good that is clean in both rankings receives the same owner in both.

It remains to count the other goods. Condition 2 can fail only for the first good of a pair, and then with probability at most $1/L$. This gives at most $m/(2L)$ expected failures in each ranking. For condition 1, fix $e\in D$ and let $g$ be good number $k$ among the goods of $S$ after $e$ in $\pi$. The good $e$ spoils condition 1 for $g$ exactly when the first $k$ goods of $S$ after $e$ are all unmarked, which has probability $(1-1/L)^k$. Summing over $k\ge1$ gives at most $L-1$. So condition 1 fails for at most $h(L-1)$ goods in expectation in each ranking. Adding both rankings and the goods of $D$ gives

$$
\frac mL+2h(L-1)+h\le \frac mL+2hL. \qquad\square
$$

**Proof of Theorem 1(a).** Let $P=(\pi_1,\pi_2)$ and $Q=(\pi_1',\pi_2')$ be within $h$ moves of each other, with Kendall distance at most $K$. Lemma 2 applies with $\lfloor h\rfloor$ in place of $h$. The triangle inequality, (1) for both profiles and Lemma 2 for $\pi_1$ and $\pi_1'$ bound the expected distance by $8K+m/L+2hL$. It is also at most $m$. $\square$

## The lower bound

Fix a rule $\mu$. For integers $h\ge1$ let $f(h)=C_\mu(0,h)$. This cost only involves profiles of the form $(\pi,\pi)$, and it is nondecreasing in $h$. Put $A=f(1)$.

### Averaging over the names of the goods

Let $\nu_\pi=\mu_{(\pi,\pi)}$. Choose a uniformly random ranking $\pi$, then draw $a\sim\nu_\pi$, and let $X_j=a(\pi(j))$ be the owner of the good at position $j$. Let $p$ be the law of the word $X=(X_0,\dots,X_{m-1})$. Since $X_{2i}\ne X_{2i+1}$, the word is determined by its *spins* $s_i=X_{2i}$, and $X_{2i+1}=1-s_i$.

**Lemma 3.** Let $\rho$ be a permutation of the positions that is within $h$ moves of the identity. Then there are words $X$ and $Z$ on a common probability space, both with law $p$, such that

$$
\mathbb E\left[\text{number of } j \text{ with } X_{\rho(j)}\ne Z_j\right]\le f(h).
$$

*Proof.* For each $\pi$ the rankings $\pi$ and $\pi\rho$ are within $h$ moves of each other, so there is a coupling of $a\sim\nu_\pi$ and $b\sim\nu_{\pi\rho}$ with expected distance at most $f(h)$. Choose $\pi$ uniformly and then use this coupling. Put $X_j=a(\pi(j))$ and $Z_j=b(\pi\rho(j))$. Since $\pi\rho$ is also uniform, both words have law $p$. The good $\pi\rho(j)$ has owners $X_{\rho(j)}$ and $Z_j$, so the number of differing positions is $\mathrm{Ham}(a,b)$. $\square$

The word $Y_j=X_{\rho(j)}$ is the old allocation read along the new ranking. The word $Z$ is the new allocation read along the same ranking. Let

$$
d_i=\mathbb P(s_i\ne s_{i+1})\quad(0\le i\le n-1),\qquad \Delta=d_0+\dots+d_{n-1},
$$

where the spins have law $p$ and the index $i+1$ is taken modulo $n$.

### One moved good

**Lemma 4.** We have $A\ge\Delta$ and $A\ge1$.

*Proof.* Move the good at position $0$ to the end. Then $Y=(X_1,\dots,X_{m-1},X_0)$, and its pair number $i$ is $(1-s_i,s_{i+1})$, with $s_n=s_0$. The two entries are equal exactly when $s_i\ne s_{i+1}$. The word $Z$ has different entries in every pair, so it differs from $Y$ in each pair of $Y$ with equal entries. Lemma 3 with $h=1$ gives $A\ge\Delta$.

A cyclic binary word changes value an even number of times. If $s_0\ne s_1$, there are therefore at least two changes, and so $\Delta\ge 2\mathbb P(s_0\ne s_1)$. Next exchange the goods at positions $1$ and $2$, which also moves only one good. The first two pairs of $Y$ are now $(s_0,s_1)$ and $(1-s_0,1-s_1)$. If $s_0=s_1$, both have equal entries, and hence $A\ge2\mathbb P(s_0=s_1)$. Adding the two bounds gives $2A\ge2$. $\square$

### Many moved goods

**Lemma 5.** Let $h,R\ge1$ be integers with $\lfloor n/(2R)\rfloor\ge h+4A$. Then $f(h)\ge hR/2$.

*Proof.* Cut the pair indices into $\lfloor n/(2R)\rfloor$ disjoint windows of $2R$ consecutive indices, and ignore the rest. For a window with first index $u$, let $w$ be the sum of $d_i$ over $u\le i\le u+2R-2$. The sum of $w$ over all windows is at most $\Delta\le A$, so fewer than $4A$ windows have $w>1/4$. Choose $h$ windows with $w\le1/4$. This choice depends only on $p$ and $h$.

In each chosen window let $c=u+R$ and move the good at position $2c$ to the last position $2u+4R-1$ of the window. In total $h$ goods move. The first half of the window is unchanged, and the entries of the second half shift by one position. For $1\le r\le R$ put $i=c-r$ and $i'=c+r-1$. Then

$$
Y_{2i}=s_i,\qquad Y_{2i'}=X_{2i'+1}=1-s_{i'} .
$$

The indices $i$ and $i'$ lie in the same window, so the spins $s_i$ and $s_{i'}$ differ with probability at most $w$. Hence $Y_{2i}=Y_{2i'}$ has probability at most $w$. The word $Z$ has law $p$, so $Z_{2i}\ne Z_{2i'}$ also has probability at most $w$. If neither event occurs, then $Y$ and $Z$ differ at position $2i$ or at position $2i'$. Under any coupling this happens with probability at least $1-2w\ge1/2$. The $hR$ pairs of positions $2i,2i'$ are disjoint, so the expected number of differences is at least $hR/2$. Lemma 3 completes the proof. $\square$

**Lemma 6.** For every integer $h\ge1$,

$$
f(h)\ge\frac1{96}\min\left(m,\frac{hm}{A}\right).
$$

*Proof.* Put $H=h+4A+1$.

*Case 1. Suppose that $4H\le m$.* Let $R=\lfloor m/(4H)\rfloor$. Then $R\ge1$ and $R\ge m/(8H)$. Moreover $n/(2R)=m/(4R)\ge H$, so $\lfloor n/(2R)\rfloor\ge h+4A$. Lemma 5 and $A\ge1$ give

$$
f(h)\ge\frac{hR}2\ge\frac{hm}{16H}\ge\frac{hm}{16(h+5A)} .
$$

This is at least $hm/(96A)$ if $h\le A$, and at least $m/96$ if $h>A$.

*Case 2. Suppose that $4H>m$.* If $A\ge m/40$, then $f(h)\ge A\ge m/40$ and we are done. Otherwise $A < m/40$, and $m>40$ because $A\ge1$. Let $h_0=\lfloor m/4-4A-1\rfloor$. Then $h_0 < h$, and

$$
h_0>\frac m4-\frac m{10}-2\ge\frac m{10}>4A .
$$

Thus $h_0$ is a positive integer that falls under Case 1 and exceeds $A$. Therefore $f(h)\ge f(h_0)\ge m/96$. $\square$

### Disagreement between the agents

**Lemma 7.** Let $K$ be real and $M=\min(K,m)\ge8$. Then $C_\mu(K,1)\ge M/9$.

*Proof.* Let $\ell=2\lfloor M/4\rfloor$. Then $\ell\ge4$ is even and $2\ell\le M$. Also $\ell\ge M/3$, since $\lfloor x\rfloor\ge2x/3$ for $x\ge2$. Let the first ranking always be the identity and let

$$
\sigma_1=(1,2,\dots,\ell-1,0,\ \ell+1,\ell+2,\dots,2\ell-1,\ell,\ 2\ell,\dots,m-1).
$$

Define three more second rankings by adjacent exchanges.

* $\sigma_2$ is $\sigma_1$ with the goods at positions $\ell$ and $\ell+1$ exchanged.
* $\sigma_0$ is $\sigma_1$ with the goods at positions $\ell-1$ and $\ell$ exchanged.
* $\sigma_3$ is $\sigma_2$ with the goods at positions $\ell-1$ and $\ell$ exchanged.

The Kendall distances of $\sigma_0,\sigma_1,\sigma_2,\sigma_3$ from the identity are $2\ell-1$, $2\ell-2$, $2\ell-1$ and $2\ell$, all at most $K$. Consecutive rankings in this list differ by moving one good.

For $\sigma_1$ the blocks $\lbrace0,\dots,\ell-1\rbrace$ and $\lbrace\ell,\dots,2\ell-1\rbrace$ each form one long cycle. Passing to $\sigma_0$ replaces the pairs $\lbrace\ell-1,0\rbrace$ and $\lbrace\ell+1,\ell+2\rbrace$ by $\lbrace\ell-1,\ell+1\rbrace$ and $\lbrace0,\ell+2\rbrace$. The ranking $\sigma_2$ has the same pairs as $\sigma_1$, and $\sigma_3$ has the new pairs $\lbrace\ell-1,\ell+2\rbrace$ and $\lbrace0,\ell+1\rbrace$ instead. In $\sigma_0$ and in $\sigma_3$ each block has lost one edge of its cycle and is still connected by a path. So any allocation that splits both rankings has owners

$$
a(i)\equiv\alpha+i,\qquad a(\ell+i)\equiv\beta+i\pmod2\qquad(0\le i\le\ell-1)
$$

for some bits $\alpha$ and $\beta$. The new pairs force $\beta\ne\alpha$ for $\sigma_0$ and $\beta=\alpha$ for $\sigma_3$. An allocation for $\sigma_0$ and an allocation for $\sigma_3$ therefore differ on all of one of the two blocks, that is, on at least $\ell$ goods.

Hence the laws that $\mu$ gives to the profiles with second rankings $\sigma_0$ and $\sigma_3$ are at distance at least $\ell$ in the metric $W$. Since $W$ is a metric, one of the three steps between them costs at least $\ell/3\ge M/9$. $\square$

### Choice of $L$

**Proof of Theorem 1(b).** Since $1\le A\le m$, the integer $L=\lfloor m/A\rfloor$ satisfies $1\le L\le m$. It depends only on $\mu$. We have $L\le m/A$ and $L\ge m/(2A)$, so $m/L\le2A$.

Let $K\ge0$ and $h\ge1$ be real, and write $C=C_\mu(K,h)$. Then $C\ge f(\lfloor h\rfloor)\ge A\ge1$. Since $h < 2\lfloor h\rfloor$, Lemma 6 gives

$$
\min\left(m,\frac{hm}A\right)\le2\min\left(m,\frac{\lfloor h\rfloor m}A\right)\le192 C .
$$

It follows that

$$
\min\left(m,\frac mL+hL\right)\le2A+\min\left(m,\frac{hm}A\right)\le194 C .
$$

Moreover $\min(m,K)\le9C$. If $\min(m,K)\ge8$, this is Lemma 7. Otherwise $\min(m,K) < 8\le8C$. Adding the two estimates,

$$
B_L(K,h)\le\min(m,K)+\min\left(m,\frac mL+hL\right)\le203 C. \qquad\square
$$

## Proofs of the corollaries

**Corollary 2.** For every $L$ we have $m/L+hL\ge2\sqrt{hm}$, so Theorem 1(b) gives the lower bound. For the upper bound take $L=\lceil\sqrt{m/h}\rceil$. Then $1\le L\le m$ and $L\le2\sqrt{m/h}$, because $m/h\ge1$. Theorem 1(a) gives a cost of at most $\min(m,8K+5\sqrt{hm})$. $\square$

**Corollary 3.** Multiplying Lemma 6 by $A$ gives, for every integer $h\ge1$,

$$
f(1)f(h)\ge\frac m{96}\min\left(h,f(1)\right). \tag{2}
$$

Suppose first that $A\ge m^{2/3}$. For $h=1$ the ratio of $f(h)$ to $\sqrt{hm}$ is $A/\sqrt m\ge m^{1/6}$. Now suppose that $A < m^{2/3}$, and take $h=\lceil A\rceil$. Then $1\le h\le m$ and $h\le2A < 2m^{2/3}$. Since $h\ge A$, Lemma 6 gives $f(h)\ge m/96$, and so

$$
\frac{f(h)}{\sqrt{hm}}\ge\frac{m}{96\sqrt{2m^{5/3}}}=\frac{m^{1/6}}{96\sqrt2} .
$$

For the converse let $L=\lceil m^{1/3}\rceil\le2m^{1/3}$. If $h\le m^{2/3}$, Theorem 1(a) with $K=0$ bounds the cost by $m^{2/3}+4hm^{1/3}$. After division by $\sqrt{hm}$ the two terms are at most $m^{1/6}$ and $4\sqrt h m^{-1/6}\le4m^{1/6}$. If $h>m^{2/3}$, the cost is at most $m$, and $m/\sqrt{hm}=\sqrt{m/h} < m^{1/6}$. $\square$

The minimum in (2) cannot be replaced by $h$. The rule $F_L$ with $L=\lceil\sqrt m\rceil$ has $f(1)\le5\sqrt m$ and $f(m)\le m$. Their product is at most $5m^{3/2}$, which is far below $m\cdot m$ when $m$ is large.

## Relation to other work

The nearest result is OP-4259 [2]. It concerns the case $K=0$, where both agents share one ranking, with a fixed integer $h$ and a separate optimal coupling for each revision. It states that the smallest worst-case cost is asymptotic to $\sqrt{(h-1/2)m}$ as $m\to\infty$. For $K=0$ and known $h$, Corollary 2 gives the same order $\sqrt{hm}$ with weaker constants, uniformly for $1\le h\le m$. Theorem 1 adds disagreement between the agents, asks one rule to serve all budgets at once, and compares common seeds with arbitrary couplings. It does not recover the sharp constant.

Two neighbouring problems on the same list ask different questions. OP-4470 [3] is about online adjustments when goods arrive in batches, where the allocation may depend on the past. OP-4472 [4] asks for an error rate in the sharp law of OP-4259.

Counting changed owners as a measure of disruption follows Konev, Ponitka, de Keijzer and Polukarov [5], who study how many goods must be reassigned to restore envy-freeness up to one good after a change in the valuations. OP-4471 is listed as building on that paper, which does not itself ask the question. Yang [6] studies the number of adjustments needed to keep allocations fair as goods arrive over time. Lotteries that are fair on average and whose every outcome is approximately fair are studied by Freeman, Shah and Vaish [7]. The arguments above are self-contained and use no result from these papers.

## Finite checks

The accompanying program `verify.py` tests the ingredients of the proof on small cases in exact arithmetic. It evaluates the rule $F_L$ over the full law of the seed, for all transitions with $m=4$, for all common rankings with $m=6$, and for a fixed sample with $m\le10$. It also checks the moves in Lemmas 4, 5 and 7 and the constants in the lower bound. The program illustrates the proof and is not part of it.

## References

1. AFTD list of open problems, OP-4471, *Simultaneous recourse tradeoffs for two rankings under all edit budgets*. <https://rainwangphy.github.io/aftd-platform/problems/#OP-4471>
2. AFTD list of open problems, OP-4259, *ordinal ef1 lottery batch recourse sqrt law*. <https://rainwangphy.github.io/aftd-platform/problems/#OP-4259>
3. AFTD list of open problems, OP-4470, *Tight adjustment cost for ordinal EF1 under batched arrivals, even with foresight*. <https://rainwangphy.github.io/aftd-platform/problems/#OP-4470>
4. AFTD list of open problems, OP-4472, *Uniform sharp recourse with a power error throughout the sublinear edit regime*. <https://rainwangphy.github.io/aftd-platform/problems/#OP-4472>
5. A. Konev, T. Ponitka, B. de Keijzer and M. Polukarov, *The Fragility of EF1 Allocations*, arXiv:2612.18859, 2026. <https://arxiv.org/abs/2612.18859>
6. M. Yang, *Fairly Allocating (Contiguous) Dynamic Indivisible Items with Few Adjustments*, arXiv:2209.03286, 2022. <https://arxiv.org/abs/2209.03286>
7. R. Freeman, N. Shah and R. Vaish, *Best of Both Worlds: Ex-Ante and Ex-Post Fairness in Resource Allocation*, arXiv:2005.14122, 2020. <https://arxiv.org/abs/2005.14122>
