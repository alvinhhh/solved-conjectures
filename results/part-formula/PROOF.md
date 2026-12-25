# The game chromatic number of every complete multipartite graph

Alice and Bob take turns properly colouring one uncoloured vertex from a fixed palette. Alice starts and wins if the whole graph is coloured. The least palette size for which she can force this is $\chi_g$.

[Obszarski, Turowski and Zięba, Open problem 2 in version 2, p. 11](https://arxiv.org/pdf/2304.12073v2#page=11) ask for an exact formula for complete multipartite graphs. [Version 3, Theorem 25](https://arxiv.org/pdf/2304.12073v3) gives a polynomial algorithm. Here is a piecewise formula in the sorted part sizes. The main step is the case where both singleton parts and pairs occur. Its proof uses the [optimal opening rule for Bob](../largest-opening/PROOF.md). The other cases are identified below with their sources.

## 1. How to evaluate the formula

Take any nonempty list of positive part sizes. Let $K$ be its length, $N$ its sum and $A,B,C$ the counts of sizes $1,2,3$, respectively. Write $s_1\ge\cdots\ge s_L\ge3$ for the sizes at least three, so $K=A+B+L$ and the triples are included in $L$. Use brackets for indicators and $z^+=\max(z,0)$. Put

$$
P=\sum_{\text{all parts }r}\lceil r/2\rceil,\qquad
R_j=\sum_{i=1}^j s_i,\qquad o_j=\sum_{i=1}^j [s_i\text{ odd}],\qquad \omega=o_L .
$$

In particular $R_0=o_0=0$. Define

$$
q_j=\left\lceil\frac{(R_j+1-A)^+}{2}\right\rceil,\qquad F_j=2K-2j-3+q_j .
$$

Apply the first applicable rule.

1. **One part or all singletons.** Return $K$.
2. **Two parts.** Return $2$ if $A>0$, and $3$ otherwise.
3. **No singleton.** Put $M=2K-1-[C>0]$. Return $\min(M,P)$ if $B>0$ and $N$ is odd. Otherwise return $M$. These first three rules are [Turowski, Obszarski and Zięba, version 3, Table 1](https://arxiv.org/pdf/2304.12073v3#page=4).
4. **Singletons and pairs.** Let $\varepsilon=[A\equiv\omega\pmod 2]$. Return
   $$
   \boxed{\displaystyle
   \min\left\{P+\varepsilon(B-1),\
        \min_{\substack{0\le j\le \max(0,L-1)\\o_j<A}} F_j\right\}.}
   $$
   The index $0$ is always allowed. Sections 2–4 prove this rule.
5. **Singletons, no pairs, at least one triple.** Set $\delta=[A<\omega]+[A\le\omega+1]$. Return $P-\delta$ if $L=1$, and otherwise
   $$
   \min\left\{P-\delta,\ \min_{0\le j\le\max(0,L-C-1)}F_j\right\}
   $$
   by [the triples formula, Theorems 1 and 2](../triple-parts/PROOF.md).
6. **Singletons and parts of size at least four only.** If $L=1$, return $\min(2A-1,P)$. If $L=2$ and $A=s_1=s_2$ is odd, return $2A$. In all remaining cases return
   $$
   \min\left\{P,\ \min_{0\le j\le L-2} F_j\right\}.
   $$
   This is [Jayasinghe, Theorems 4.1–4.3](https://arxiv.org/pdf/2610.12508v1#page=6). See Section 5 for the exceptional case.

The minima use only running sums and counts. Once the sizes are sorted, the evaluation takes $O(K)$ arithmetic operations and constant auxiliary storage. The [implementation](verify.py) also accepts unsorted sizes.

**Why restrict the prefix in rule 4?** For $(1,2,3,3,3)$, the answer is $7$. Taking $j=2$ would give $6$, but that prefix has two odd sizes and only one singleton is available. For $(1,1,2,3,3)$, the prefix $j=1$ is feasible and gives $6$, improving on both $F_0$ and $P$. Families with sizes confined to $\{1,2,3\}$ were already considered by [Furtado, Dantas, de Figueiredo and Del-Rio-Palma](https://pesc.coppe.ufrj.br/~celina/ftp/j/j.disc.2026.115291.pdf). We use these small graphs as examples only.

## 2. The pool and its phases

For the rest of the proof of rule 4 suppose $A,B\ge1$ and $K\ge3$. The excluded graph $K_{1,2}$ has value two. Call a part of size at least three large. Put

$$
h(s)=\lceil s/2\rceil-1,\qquad H=\sum_{i=1}^L h(s_i),\qquad P=K+H .
$$

Use the numerical game of [version 3, Theorem 17](https://arxiv.org/pdf/2304.12073v3). The pool consists of uncoloured vertices in parts already opened. Opening a part of size $r$ adds $r-1$ to the pool. Playing in the pool removes one. Stop when the last part opens. Each opening costs one colour, Alice can reuse a colour in the pool, and Bob can spend a fresh one there. Once all parts are open, each remaining vertex can reuse a colour in its own part. Thus $\chi_g=K+\beta$, where $\beta$ is the minimax number of Bob's pool moves. Alice minimises that number.

By [the opening theorem, Sections 2–5](../largest-opening/PROOF.md), Bob optimally takes a pool move whenever possible. Otherwise he opens a largest part if any large part remains, then prefers a singleton to a pair. With Bob to move at an empty pool and only $x$ singletons and $y$ pairs left, $x+y>0$, his remaining score is

$$
[x\text{ odd}]\,(y-1)^+
$$

by equation (8) there. We fix this Bob strategy throughout. Its optimality is needed only for the upper bound.

Phase zero starts with Alice's first move. Each subsequent phase under consideration starts with a large opening by Bob. A phase is complete when Bob next faces an empty pool with a part still unopened, immediately before his next opening. Write $t_0=1$, and $t_i$ for the size of Bob's $i$-th large opening. In a completed phase $i$ let Alice open $x_i$ singletons, any number of pairs and a multiset $Q_i$ of large parts, and play $e_i$ pool moves.

The initial pool for Alice is $t_i-1$. Every Alice move except the last in the phase gets a pool reply. Charging a fictitious pool reply also to her last move makes the final balance $-1$. An opening of $r$ then contributes $r-2$ and a pool move contributes $-2$. Consequently

$$
x_i+2e_i=t_i+\sum_{r\in Q_i}(r-2). \tag{1}
$$

In particular, writing $o(Q)$ for the number of odd occurrences in a multiset,

$$
[t_i\text{ odd}]\le x_i+o(Q_i). \tag{2}
$$

Conversely, for $x_i+2e_i=t_i$ Alice can realise the phase by playing the $e_i$ pool moves first and opening the $x_i$ singletons last, provided she has these singletons and a part remains in reserve. If $x_i=0$, her last pool move removes the last vertex. Otherwise the pool has size $x_i-1$ after the paired pool moves, enough for exactly the replies before the last singleton.

## 3. Two ways for Alice to play

### Finish by opening a part on every turn

Fix an allowed $j$ in rule 4 and put $S=1+R_j$. The largest integer $X\le\min(A,S)$ of the same parity as $S$ satisfies

$$
X\ge1+o_j,\qquad (S-X)/2=q_j .
$$

Indeed $1+o_j$ is itself a candidate. For $s_0=1$ choose $x_i$ of the same parity as $s_i$ between $0$ and $s_i$, for $0\le i\le j$, summing to $X$. Start from the parity bits and increase by twos. This reaches every such total up to $S$.

With $e_i=(s_i-x_i)/2$, Alice plays the phases just described, using only singletons and pool moves. Bob's first $j$ openings are therefore $s_1,\ldots,s_j$. He now opens one more part. Through this opening Bob has made $X+q_j$ moves, including $j+1$ openings. The number still unopened is

$$
m=K-X-j-1\ge1 .
$$

For $L\ge1$ we have $j+1\le L$, so all $B$ pairs remain. For $L=0$ we have $j=0$, $X=1$ and $m=K-2$.

Alice now opens a part on every turn, allowing Bob at most $m-1$ more pool moves. Thus

$$
K+\beta\le K+X+q_j-j-1+m-1=F_j .
$$

### Keep the pairs for the end

Use a singleton in each odd phase, including phase zero, and none in even phases. Take pool moves for the balance of each phase. Phase zero costs nothing, and each subsequent completed phase costs $x_i+e_i-1=h(t_i)$ Bob pool moves. No pair has been used.

If $A\ge1+\omega$, all these phases can be completed. Bob now faces an empty pool with $A-1-\omega$ singletons and $B$ pairs. The final cost is $(B-1)[A-1-\omega\text{ odd}]=\varepsilon(B-1)$.

Suppose instead $A\le\omega$. The last singleton is spent by the end of the first $A-1$ odd large openings. When Bob opens his $A$-th odd large part, play only in the pool until it is empty. This costs $h(t_i)$ as before, but now **Alice** faces the empty pool. From here on, whenever she faces an empty pool with an odd part remaining, she opens one such part. Both players always take pool moves when available during this procedure.

An odd opening of size $2u+1$ leaves $2u$ vertices. Bob gets $u$ pool moves and the player who did not open the part faces the empty pool. An even opening of size $2u$ by Bob leaves $2u-1$ vertices, so Bob gets $u-1$ pool moves and again faces the empty pool. In each case the cost is $h$ of the size opened. There are $\omega-A$ further odd openings.

- If $\omega-A$ is odd, Bob faces the empty pool after the last odd part. He opens the remaining even large parts at their usual costs and then faces just the pairs, at cost zero.
- If $\omega-A$ is even, Alice faces the empty pool after the last odd part. Let $E$ be the remaining multiset of even large parts. She opens on every turn, at cost at most $|E|+B-1\le\sum_{s\in E}h(s)+B-1$.

This gives $\beta\le H+\varepsilon(B-1)$, proving the other upper bound.

## 4. Why Alice cannot do better

Fix any play by Alice. Write $z$ for Bob's final score on this play. We show that $K+z$ is at least one of the terms in the minimum in rule 4.

### I. Bob never faces an empty pool with only singletons or pairs left to open

All $b$ of Bob's openings are large. If Alice plays $e$ pool moves in total, she makes $K-b+e$ moves. Bob makes at least $K-b+e-1$ moves, giving $z\ge K-2b-1+e$. For $b=0$ this already gives $K+z\ge F_0$.

Take $j=b-1$, so $0\le j\le L-1$. The phases $0,\ldots,j$ are complete. Let $T$ be the multiset of Bob's first $j$ openings, $Q$ the multiset of Alice's large openings in these phases, and $X\le A$ the number of singletons used in them. Summing (1) yields

$$
2e\ge 1-X+\sum_{t\in T}t+\sum_{r\in Q}(r-2). \tag{3}
$$

The first $j$ largest sizes can be selected from $T\cup Q$, counting occurrences. For $j=0$ this is vacuous. Otherwise each part outside $T\cup Q$ was available at every one of Bob's first $j$ openings, so its size is at most every member of $T$. Break ties in favour of $T\cup Q$.

**If $o_j<A$**, suppose $k$ of these selected occurrences are in $Q$. Then $k$ members of $T$ lie outside the selection. They contribute at least $3k$, more than offsetting the deductions of $2k$ from the selected members of $Q$. The two sums in (3) therefore total at least $R_j$, which implies $e\ge q_j$. Hence $K+z\ge F_j$.

**If $o_j\ge A$**, let $J<j$ be the last index with $o_J<A$. Then $o_J=A-1$. Write $g(s)=s-4+[s\text{ odd}]$. On integers $s\ge3$ this is nonnegative and nondecreasing, and $s-2-[s\text{ odd}]\ge g(s)$. Put $w=o(Q)$. From (2), $1+o(T)\le X+w$, where the one comes from phase zero. Substituting in (3) gives

$$
\begin{aligned}
2e-4j
&\ge 1-X+\sum_{t\in T}g(t)-o(T)+\sum_{r\in Q}(r-2)\\
&\ge 2-2X+\sum_{t\in T}g(t)+\sum_{r\in Q}(r-2-[r\text{ odd}])\\
&\ge 2-2A+\sum_{i=1}^J g(s_i).
\end{aligned}
$$

In the last line retain the $J$ largest sizes from $T\cup Q$. Since $R_J\equiv A-1\pmod2$ and $R_J\ge3(A-1)$,

$$
2q_J-4J=R_J-A+1-4J=2-2A+\sum_{i=1}^J g(s_i).
$$

Thus $e-2j\ge q_J-2J$ and $K+z\ge 2K-2j-3+e\ge F_J$.

### II. Bob faces an empty pool with at least one part left and every remaining size at most two

Stop at the first such moment. Bob and Alice have opened multisets $T$ and $Q$ of large parts, respectively. Together these account for all large parts. Let Alice have used $X$ singletons, $c$ pairs and $e$ pool moves so far. Write $w=o(Q)$. All phases up to this moment are complete, so

$$
2e=1-X+\sum_{t\in T}t+\sum_{r\in Q}(r-2).
$$

Alice has made $X+c+|Q|+e$ moves and Bob one fewer, including $|T|$ openings. His score so far is $E=X+c+|Q|+e-1-|T|$. Substituting the balance above and $2H=\sum_{s\in T\cup Q}(s-2+[s\text{ odd}])$ gives

$$
2(E-H-c)=X-1-o(T)+2|Q|-w
\ \ge\ X+w-1-o(T)\ \ge\ 0
$$

by $w\le|Q|$ and (2). The balance also gives $X\equiv 1+\omega\pmod2$. Hence the remaining singleton count $A-X$ is odd exactly when $\varepsilon=1$. The endgame value from Section 2 yields

$$
z\ge H+c+\varepsilon(B-c-1)^+\ge H+\varepsilon(B-1).
$$

This proves the lower bound in all cases, and completes the proof of rule 4.

## 5. The odd exception in rule 6

For $L=2$ and $A=s_1=s_2$ odd, the unrestricted comparison of $F_0$ and $P$ would give $2A+1$. Jayasinghe's Theorem 4.3 instead gives $2A$. Here is a direct check of the upper bound using the optimal opening rule. Alice opens $A-1$ singletons in succession. Bob opens a large part on his first move and then takes $A-2$ pool moves in it. Alice removes the last pool vertex. Bob opens the other large part, and Alice opens the last singleton. Thus the score is $A-2$, giving $K+A-2=2A$ colours. The matching lower bound is the $L=2$ comparison in that theorem. For example, the answer for seven singletons and two parts of size seven is fourteen.
