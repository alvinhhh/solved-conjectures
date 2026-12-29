# The game chromatic number of $K_{1^A,3^C,r_1,\dots,r_D}$

This note concerns Open problem 5.1 of L. Jayasinghe, *The game chromatic number of complete multipartite graphs with singletons and large parts* [J]: find $\chi_g$ for all complete multipartite graphs $K_{1^A,3^C,r_1,\dots,r_D}$ with $r_1\ge\dots\ge r_D\ge 4$.

## 1. Statement

**The game.** Alice and Bob alternately colour an uncoloured vertex of a graph $G$ properly with one of $k$ fixed colours. Alice moves first. Alice wins if all of $G$ gets coloured, otherwise Bob wins. The game chromatic number $\chi_g(G)$ is the least $k$ for which Alice has a winning strategy.

**Notation.** The graph has $A$ singleton parts, $C$ parts of size $3$ (*triples*) and $D$ parts of sizes $r_1\ge\dots\ge r_D\ge 4$. Put $n=C+D$ and let $s_1\ge\dots\ge s_n\ge 3$ be the sizes of all non-singleton parts, so $s_i=r_i$ for $i\le D$ and $s_i=3$ for $i\gt D$. Write $x^+=\max(x,0)$ and

$$K=A+n,\qquad R_j=s_1+\dots+s_j\quad (R_0=0),\qquad h(s)=\lceil s/2\rceil-1,\qquad H=\sum_{i=1}^n h(s_i),$$

$$P=A+\sum_{i=1}^n\lceil s_i/2\rceil=K+H,$$

$$F_j=2A+2n-2j-3+\left\lceil\frac{(R_j-A+1)^+}{2}\right\rceil,\qquad F^{\ast}=\min_{0\le j\le \max(0,D-1)}F_j .$$

Let $\omega$ be the number of odd $s_i$ (triples included) and

$$\delta=\begin{cases}2,& A\le\omega-1,\\ 1,& A\in\lbrace\omega,\omega+1\rbrace,\\ 0,& A\ge\omega+2.\end{cases}$$

$K$ is the number of parts. The symbols $P$, $R_j$ and $F_j$ are the quantities of [J], with $n$ in place of $D$.

**Theorem 1.** Let $A\ge 1$, $C\ge 1$ and $n=C+D\ge 2$. Then

$$\chi_g\left(K_{1^A,3^C,r_1,\dots,r_D}\right)=\min\lbrace F^{\ast},\ P-\delta\rbrace .$$

**Theorem 2.** Let $A\ge 1$ and $n=C=1$. Then $\chi_g(K_{1^A,3})=A+1$ for $A\le 2$ and $\chi_g(K_{1^A,3})=A+2$ for $A\ge 3$. (This is $P-\delta$ with $\omega=1$.)

**The remaining cases.** They are covered by earlier work, which is not reproved here.

- $A=0$: Obszarski, Turowski and Zięba [OTZ] determined $\chi_g$ for all complete multipartite graphs without singletons.
- $C=0$, $A\ge 1$, $D\ge 1$: Theorems 4.1–4.3 of [J]. For $C=D=0$ the graph is complete and $\chi_g=A$.
- For $D=0$, [FDFD, Theorem 2.1] credits Dunn et al., Theorem 3. This includes Theorem 2 above. We recover these cases as part of the same proof.

Several cases with larger parts are known as well. For $A=1$, [FDFD, Theorem 3.2 and the observation after Theorem 4.1] give $2n-1$ for $n\ge2$. For $A=2$, $C\ge3$, $D=1$, their Theorem 5.1 gives $2C+2$ when $r_1=4$, and the paragraph following its proof states $2C+3$ when $r_1=5$. The contribution here is a uniform formula across all the sizes and multiplicities.

**The hypothesis $C\ge 1$ is needed.** For $C=0$ and $D\ge3$ the minimum in [J] stops at $j=D-2$. The cases $D=1,2$ have separate formulas, with value $2A$ in the exceptional case $A=r_1=r_2$ odd. For example $K_{1,1,1,4,4}$ has $\chi_g=7$ by Theorem 4.3 of [J], while $F_1=6$. With $C\ge1$ and $n\ge2$, Alice has opened only singletons at the trigger in Section 4, and Bob has opened $j+1\le n-1$ parts. At least one non-singleton therefore remains. It need not be a triple. Likewise $n\ge 2$ is needed: for $K_{1,3}$, $F_0=1$.

**Examples.** For $K_{1,1,1,3,3}$: $K=5$, $H=2$, $P=7$, $F^{\ast}=F_0=7$, $\omega=2$, $\delta=1$, so $\chi_g=6$. For $K_{1,1,3,3,3,3,4,4,4}$: $K=9$, $H=7$, $P=16$, $F_0=F_1=F_2=15$, $\omega=4$, $\delta=2$, so $\chi_g=14$.

**Credits.** The reduction in Section 2 is the fixing-move principle of [J, §1.2]. The numerical pool game in Lemma 2.2 also appears in [OTZ, v3, Theorem 17]. Their Theorem 25 gives a polynomial algorithm for arbitrary part sizes. Here we seek a formula in the ordered sizes. The strategy of Section 3 refines the pairing strategy (A4) of [J]. Section 4 is the limited-reuse strategy (A5) of [J] with $n$ in place of $D$. In Section 5 Bob plays strategy (B1) of [OTZ], as in [J, §3], and bound (I) follows the count of [J, §3.1].

## 2. Reduction to the fixing move

A player *opens* a part by colouring its first vertex. Following [J], the *fixing move* is the move after which every part has a coloured vertex. Vertices of different parts are adjacent, so every colour lives in one part and an opening always uses a new colour.

Consider the same game with unlimited colours, stopped at the fixing move. Let $M$ be the number of colours used up to and including the fixing move. Alice minimises $M$, Bob maximises it. Let $M^{\ast}$ be the value of this game.

**Lemma 2.1.** $\chi_g=M^{\ast}$.

*Proof.* Let $k\ge M^{\ast}$. Alice follows a strategy that guarantees $M\le M^{\ast}$. Every continuation from a position with $c$ colours before the fixing move ends with at least $c+1$ colours, since the fixing move adds one. Thus $c\le k-1$ throughout this part of the play and even a fresh colour is available on every turn. After the fixing move every uncoloured vertex can take a colour of its own part, and this remains true, so the graph gets coloured.

Let $k\lt M^{\ast}$. Bob follows a strategy that guarantees $M\ge k+1$. The number of colours grows by at most one per move and the fixing move adds one, so $k$ colours are in use at some moment before the fixing move. Until that moment a new colour is available, so the play is a legal play of both games. At that moment some part is unopened, and all $k$ colours appear on its neighbours, so it can never be coloured. $\square$

**Lemma 2.2.** Call a move that colours a vertex of an opened part an *inner move*, and let $T$ be the number of uncoloured vertices in opened parts. Then

$$\chi_g=K+\beta^{\ast},$$

where $\beta^{\ast}$ is the value of the following game. Initially $T=0$ and all parts are unopened; Alice starts. A move either opens a part of size $s$ ($T$ grows by $s-1$) or, if $T\gt 0$, is an inner move ($T$ drops by $1$). The game ends when all parts are opened. Bob maximises and Alice minimises the number $\beta$ of Bob's inner moves.

*Proof.* The $K$ openings use $K$ distinct colours. An inner move may repeat a colour of its part or use a new colour. Both lead to the same set of unopened parts and the same $T$, hence to the same future choices of openings and inner moves, with the same possible increments in the number of colours used. So Alice always repeats and Bob never does, as in [J, §1.2], and $M=K+\beta$. $\square$

A position is described by the number $a$ of unopened singletons, the unopened non-singleton parts ($m$ of them), $T$, and the player to move. If $T=0$ the player to move must open a part.

## 3. Upper bound $\chi_g\le P-\delta$

**Proposition 3.** Let $A\ge 1$, $n\ge 1$ and $s_i\ge 3$ for all $i$. Then $\chi_g\le P-\delta$.

Triples are not required here. Since $P=K+H$, we must show that Alice can keep $\beta\le H-\delta$.

**Strategy $\tau$.** On her turn Alice applies the first rule that fits.

1. If exactly one part is unopened, open it.
2. If $a\ge 1$: make an inner move if $T\gt 0$; open a singleton if $T=0$.
3. If $a=0$: if $T\ge 2$ open any part; if $T=1$ make an inner move; if $T=0$ open a smallest part of odd size, or any part if none is odd.

Rule 2 adapts step (2) of (A4) in [J]. It uses the whole pool, even if Bob just played in a singleton. Unlike (A4), $\tau$ does not always rush once the singletons are gone.

**Potential.** Let

$$\Phi=\sum_{\text{unopened non-singletons}}h(s)+\begin{cases}\lceil T/2\rceil,&\text{Bob to move},\\ \lfloor T/2\rfloor,&\text{Alice to move}.\end{cases}$$

Initially $\beta+\Phi=H$. The *first stage* uses rule 2 on Alice's turns. It ends immediately when either player opens the last singleton, or just before rule 1 opens the only remaining singleton in E3.

**Lemma A.** In the first stage $\beta+\Phi$ drops by exactly $1$ when Bob opens a part of odd size (a singleton or an odd non-singleton) while $T$ is odd, and is unchanged by every other move.

*Proof.* Alice's inner move: $\lfloor T/2\rfloor=\lceil (T-1)/2\rceil$. Alice's singleton is opened at $T=0$. Bob's inner move: $1+\lfloor (T-1)/2\rfloor=\lceil T/2\rceil$. Bob's singleton: $\lceil T/2\rceil$ becomes $\lfloor T/2\rfloor$. Bob opening a part of size $s\ge 3$: since $h(s)=\lfloor (s-1)/2\rfloor$, the change is $\lfloor (T+s-1)/2\rfloor-\lceil T/2\rceil-\lfloor (s-1)/2\rfloor$, which is $-1$ if $T$ and $s$ are both odd and $0$ otherwise. $\square$

Let $\lambda$ be the number of these drops. Then $\beta+\Phi=H-\lambda$ throughout the first stage.

**Lemma B.** Say a position is of class X if (Bob is to move and $T$ is even) or (Alice is to move and $T$ is odd), and of class Y otherwise. Suppose that in the first stage Alice has opened $x$ singletons, Bob has opened $y$ singletons and $o$ odd non-singleton parts. Then

$$o=x-y-1+2\lambda\ \text{ in class X},\qquad o=x-y+2\lambda\ \text{ in class Y}.\tag{1}$$

*Proof.* The start is of class Y. Inner moves and Bob's openings of even parts keep the class. Bob's opening of a part of odd size changes the class: from X to Y without a drop, from Y to X with a drop. Alice's singleton, opened at $T=0$, changes Y to X. So there are $x+\lambda$ changes from Y to X and $y+o-\lambda$ changes from X to Y. $\square$

Alice opens no non-singleton part in the first stage.

**Lemma C (second stage).** Let $a=0$ and $m\ge 1$, and let $\beta'$ be the number of Bob's inner moves from this position on, when Alice follows $\tau$. Note that $\Phi\ge m+\lfloor T/2\rfloor$.

- (C0) Alice to move, $T\ge 2$: $\beta'\le m-1\le\Phi-2$.
- (C1) Bob to move, $T=0$: $\beta'\le\Phi-1$, and $\beta'\le m-2\le\Phi-2$ if $m\ge 2$.
- (C2) Alice to move, $T=1$: $\beta'\le\Phi-1$, and $\beta'\le\Phi-2$ if $m\ge 2$.
- (C3) Alice to move, $T=0$: $\beta'\le m-1\le\Phi-1$, and $\beta'\le\Phi-2$ if $m\ge 3$ and some odd part is unopened.

*Proof.* (C0) Alice opens a part at every turn, because $T\ge 2$ persists at her turns. So Bob has at most $m-1$ further moves, and $\Phi\ge m+1$.

(C1) Bob must open. If $m=1$ the game ends and $\beta'=0\le\Phi-1$. If $m\ge 2$, (C0) applies with $m-1$ parts, so $\beta'\le m-2\le\Phi-2$.

(C2) If $m=1$ Alice ends the game and $\beta'=0\le\Phi-1$. If $m\ge 2$ she makes an inner move and (C1) applies.

(C3) If $m=1$ Alice ends the game. Let $m\ge 2$. She opens a part of size $s$ and $m-1$ parts remain. If Bob opens, the game ends or (C0) gives $\beta'\le\max(0,m-3)$. If Bob makes an inner move and $T\ge 2$ remains, (C0) gives $\beta'\le 1+(m-2)=m-1$. If he makes an inner move and $T=1$ remains (so $s=3$), then for $m=2$ Alice ends the game and $\beta'=1=m-1$, while for $m\ge 3$ she makes an inner move and (C1) with $m-1$ parts gives $\beta'\le 1+(m-3)=m-2$. Hence $\beta'\le m-1$. Now let $m\ge 3$ and let an odd part be unopened; then $s$ is odd. If $s=3$, all branches give $\beta'\le m-2\le\Phi-2$. If $s\ge 5$, then $h(s)\ge 2$, so $\Phi\ge m+1$ and $\beta'\le m-1\le\Phi-2$. $\square$

**How the first stage ends.** Exactly one of the following happens.

- **E1.** Alice opens the last singleton (at $T=0$) and $m\ge 1$. Then Bob is to move, the class is X and $x+y=A$.
- **E2.** Bob opens the last singleton. Then $x+y=A$ and $y\ge 1$. If $m=0$ the game is over.
- **E3.** Alice is to move with $a=1$, $m=0$. She ends the game by rule 1. Here $x+y=A-1$ and $o=\omega$, since Bob opened all non-singleton parts.

Indeed, on Alice's turn with $a\ge 1$, the only position with one unopened part is $(a,m)=(1,0)$, which is E3; otherwise rule 2 applies. The number $a$ reaches $0$ only by Alice's singleton (E1; here $m\ge 1$, because two parts were unopened) or by Bob's (E2).

Define the *saving* as $H-\beta$ at the end of the game. If the first stage ends with $\beta+\Phi=H-\lambda$ and afterwards $\beta'\le\Phi-c$, the saving is at least $\lambda+c$. In E2 with $m=0$ the saving is at least $\lambda$, and in E3 it is $\lambda+\lfloor T/2\rfloor$. So the saving is never negative, and $\chi_g\le P$.

In case E3 we also have:

$$\text{if } y=0 \text{ then } T\ge 2.\tag{2}$$

*Proof.* When Bob opened the last non-singleton part, Alice was to move with $T\ge 2$. If $a=1$ at that point, this position is E3. If $a\ge 2$ and $y=0$, then $a$ stays at least $2$ until Alice opens a singleton, which she does only at $T=0$. Then Bob faces $T=0$, $m=0$ and must open a singleton, contrary to $y=0$. $\square$

**Claim 1.** If $A\le\omega+1$, the saving is at least $1$.

*Proof.* Suppose $\lambda=0$.

- E1, and E2 with $m\ge 1$: Lemma C gives a saving of at least $1$.
- E2 with $m=0$: $o=\omega$, and (1) gives $\omega\le x-y=A-2y\le\omega-1$, a contradiction.
- E3: in class X, (1) gives $\omega=A-2-2y\le\omega-1$, a contradiction. In class Y, $\omega=A-1-2y\le\omega-2y$, so $y=0$, and (2) gives a saving of $\lfloor T/2\rfloor\ge 1$. $\square$

**Claim 2.** If $A\le\omega-1$, the saving is at least $2$.

*Proof.* Suppose $\lambda\le 1$.

- E1: by (1), $o=A-1-2y+2\lambda$. If $\lambda=1$, (C1) saves one more. If $\lambda=0$, then $o\le\omega-2$, so $m\ge 2$ and (C1) saves $2$.
- E2 with $m=0$: $\omega=o\le A-2y+2\lambda\le\omega-3+2\lambda$, so $\lambda\ge 2$, a contradiction.
- E2 with $m\ge 1$: Alice is to move with $a=0$. If $T\ge 2$, (C0) saves $2$. If $T=1$, Bob's singleton was opened at odd $T$, so $\lambda=1$, and (C2) saves one more. If $T=0$ and $\lambda=1$, (C3) saves one more. If $T=0$ and $\lambda=0$, the class is Y and $o=A-2y\le\omega-3$; so at least three odd parts are unopened and (C3) saves $2$.
- E3: in class X, $\omega=A-2-2y+2\lambda\le\omega-3+2\lambda$, so $\lambda\ge 2$, a contradiction. In class Y, $\omega=A-1-2y+2\lambda\le\omega-2-2y+2\lambda$, so $\lambda=1$ and $y=0$, and (2) saves one more. $\square$

Claims 1 and 2 give $\beta\le H-\delta$, hence $\chi_g\le K+H-\delta=P-\delta$. This proves Proposition 3.

## 4. Upper bound $\chi_g\le F^{\ast}$

**Proposition 4.** Let $A\ge 1$, $C\ge 1$ and $n\ge 2$. Then $\chi_g\le F^{\ast}$.

Let $q_j=\lceil (R_j-A+1)^+/2\rceil$, so $q_0=0$.

**Lemma 4.1** ([J, Lemma 2.2]). Some $j$ with $0\le j\le\max(0,D-1)$ satisfies $F_j=F^{\ast}$ and $q_j\le 1$.

*Proof.* Take the smallest minimising $j$. If $j\ge 1$ and $q_j\ge 2$, then $F_j-F_{j-1}=q_j-q_{j-1}-2$. This is nonnegative if $q_{j-1}=0$. If $q_{j-1}\ge 1$, then $q_j\ge q_{j-1}+2$ because $s_j\ge 4$ (as $j\le D-1$), so it is again nonnegative. Both contradict the choice of $j$. $\square$

Fix such a $j$ and put $q=q_j\in\lbrace 0,1\rbrace$. Then $R_j\le A+2q-1$.

**Strategy** ((A5) of [J]). On her turn Alice applies the first rule that fits.

1. If Bob has opened $j+1$ parts (singletons included), rush: open an unopened part at this and every later turn.
2. If $T\gt 0$ and she has made fewer than $q$ inner moves, make an inner move.
3. Open a singleton.

*Rule 3 is always possible.* Suppose Alice is to move, rules 1 and 2 do not apply and no singleton is left. Let Bob have opened $u$ singletons and $l$ non-singleton parts, $u+l\le j$.

If she has made $q$ inner moves, each player has made $A-u+q$ moves, so $A-2u+2q$ vertices are coloured in the $l$ parts opened by Bob. Parts $l+1,\dots,j$ have size at least $4$, so

$$A-2u+2q\le R_l\le R_j-4(j-l)\le R_j-4u\le A+2q-1-4u,$$

which is impossible.

If $q=1$ and she has made no inner move, then $T=0$ at all her turns, so $l=0$, all moves were singleton openings and $A=2u\le 2j$. But $q=1$ gives $R_j\ge A$, so $j\ge 1$ and $A\ge R_j-1\ge 4j-1\gt 2j$, a contradiction.

*Count.* Before the rush Alice opens only singletons, and Bob cannot open all $n$ non-singleton parts without opening $j+1$ parts, so the rush starts. Here $j+1\le n-1$: if $D\ge 1$ then $j+1\le D\le n-1$ because $C\ge 1$, and if $D=0$ then $j=0$ and $n\ge 2$. Hence at the start of the rush a non-singleton part is unopened. Let Alice have opened $g$ singletons and made $y\le q$ inner moves; then $p=K-g-j-1\ge 1$ parts are unopened. Bob has made $g+y$ moves and makes at most $p-1$ more, each adding at most one colour. Alice opens at most $g+p=K-j-1$ parts and adds no other colour. Therefore

$$M\le (K-j-1)+(g+y+p-1)=2K-2j-3+y\le F_j=F^{\ast}.\qquad\square$$

## 5. Lower bound $\chi_g\ge\min\lbrace F^{\ast},P-\delta\rbrace$

**Proposition 5.** Let $A\ge 1$, $C\ge 1$ and $n\ge 2$. Then $\chi_g\ge\min\lbrace F^{\ast},P-\delta\rbrace$.

**Strategy** ((B1) of [OTZ], as in [J, Definition 3.1]). In the pool version of this strategy, Bob makes an inner move if $T\gt 0$ and opens a largest unopened part otherwise. He always uses a new colour. By Lemma 2.2 we can take Alice to repeat an existing colour on every inner move. For a fixed sequence of parts, any extra colours Alice uses can only increase $M$.

Fix a play against this strategy. Suppose first that Bob opens no singleton. Let $b$ be the number of his openings and $e$ the number of Alice's inner moves. Alice opens $K-b$ parts and makes $K-b+e$ moves. Every move of Bob adds a colour. So

$$M=2K-2b-1+e\ \text{ if Alice makes the fixing move},\qquad M=2K-2b+e\ \text{ if Bob does}.\tag{3}$$

If $b=0$, then $M\ge 2K-1\gt 2K-3=F_0\ge F^{\ast}$. Let $b\ge 1$ and $j=b-1$. Let $t_i$ be the size of Bob's $i$-th opening; then $t_1\ge\dots\ge t_b$. Phase $0$ is the play before his first opening, and phase $i$ runs from his $i$-th opening to just before the next one. In phase $i$ Alice opens $x_i$ singletons and a multiset $Q_i$ of non-singleton sizes and makes $e_i$ inner moves. Each of the phases $0,\dots,j$ ends with $T=0$ and Bob to move. Counting the vertices that enter and leave $T$ gives

$$x_0+2e_0=1+\sum_{t\in Q_0}(t-2),\qquad x_i+2e_i=t_i+\sum_{t\in Q_i}(t-2)\quad (1\le i\le j).\tag{4}$$

**(I) $M\ge F_j$.** If $j=0$, (3) gives $M\ge 2K-3=F_0$. Suppose $j\ge1$. Let $B$ list the sizes $t_1,\dots,t_j$ with multiplicity and let $Q=Q_0\uplus\dots\uplus Q_j$. Throughout this count each occurrence denotes a separate part and unions add multiplicities. Every non-singleton part outside $B\cup Q$ was unopened at Bob's $j$-th opening, so its size is at most $t_j=\min B$. Hence $R_j$ is the sum of the $j$ largest parts of $B\cup Q$. If $k$ of them lie in $Q$, then $k$ members of $B$, each of size at least $3$, are not among them, so

$$\sum_{t\in B}t+\sum_{t\in Q}(t-2)\ge R_j+3k-2k\ge R_j .$$

Summing (4) and using $\sum x_i\le A$ gives $2e\ge R_j+1-A$, so $e\ge q_j$. By (3), $M\ge 2K-2j-3+e\ge F_j$.

**(II) If $t_b=3$, then $M\ge P-2$.** Since $h(t)-1\le (t-3)/2$, with equality for odd $t$ and $h(t)-1=(t-4)/2$ for even $t$, (4) gives for $1\le i\le j$

$$e_i-2-\Big(h(t_i)-1+\sum_{t\in Q_i}(h(t)-1)-x_i\Big)\ \ge\ \tfrac12\big(x_i+\lvert Q_i\rvert-[t_i\text{ odd}]\big)\ \ge 0 .$$

The last inequality holds because, if $t_i$ is odd and $Q_i$ is empty, $x_i$ is odd by (4). Similarly

$$e_0-\Big(1+\sum_{t\in Q_0}(h(t)-1)-x_0\Big)\ \ge\ \tfrac12\big(x_0+\lvert Q_0\rvert-1\big)\ \ge 0,$$

because Alice's first move is an opening. All parts of size at least $4$ were opened before Bob's $b$-th opening, and $h(3)-1=0$. Summing over $0\le i\le j$,

$$e-2j\ \ge\ 1-A+(H-n).$$

By (3), $M\ge 2K-2j-3+e\ge A+n+H-2=P-2$.

Now we distinguish cases.

**Case 1: $t_b\ge 4$.** Then $b\le D$, so $j\le D-1$, and (I) gives $M\ge F^{\ast}$.

**Case 2: $t_b=3$ and $j\le n-2$.** If $j\le\max(0,D-1)$, (I) gives $M\ge F^{\ast}$. Otherwise $D\le j\le n-2$ and $j\ge 1$, so $C\ge 2$. For $i\ge D$ we have $s_{i+1}=3$, so $q_{i+1}-q_i\le 2$ and $F_{i+1}\le F_i$. Hence, with $G=F_{n-2}$, (I) and (II) give $M\ge\max(P-2,G)$. We show that this is at least $P-\delta$. This is clear if $\delta=2$. Let $A\ge\omega$ and $R=R_{n-2}$. The last two parts are triples, so $R\equiv\omega \pmod 2$, $P=A+3+(R+\omega)/2$ and $G=2A+1+\lceil (R-A+1)^+/2\rceil$.

- If $R\ge A-1$, then $G-(P-2)=\lceil (A-\omega+1)/2\rceil$.
- If $R\lt A-1$, then $G-(P-2)=\tfrac12\big((A-R)+(A-\omega)\big)$ with $A-R\ge 2$.

In both cases $G-(P-2)\ge 1$, and $G-(P-2)\ge 2$ if $A\ge\omega+2$. So $G\ge P-\delta$.

**Case 3: $t_b=3$ and $j=n-1$.** Bob opened all non-singleton parts, so every $Q_i$ is empty. (II) settles $\delta=2$. Let $A\ge\omega$, $R=R_{n-1}$, $x=x_0+\dots+x_{n-1}$ and $e'=e_0+\dots+e_{n-1}$. Then (4) gives $x+2e'=R+1$, and $P=A+2+(R+\omega-1)/2$.

- Bob makes the fixing move. It is his $n$-th opening, so $e=e'$. No singleton is left and Bob opened none, so $x=A$. By (3), $M=2A+e'$ and $P-M=1+(\omega-A)/2$. This is at most $1$, and at most $0$ if $A\ge\omega+2$.
- Alice makes the fixing move. It opens a singleton, so $x\le A-1$. By (3), $M\ge 2A-1+e'$ and $P-M\le 2-A+(\omega+x)/2\le (\omega-A+3)/2$. As $P-M$ is an integer, it is at most $1$, and at most $0$ if $A\ge\omega+2$.

So $M\ge P-\delta$.

**Case 4: Bob opens a singleton.** At the first such moment $T=0$ and no non-singleton part is unopened, so all non-singleton parts are fully coloured and only singletons are opened later. Every vertex of a non-singleton part received a new colour except at Alice's inner moves, so $M=A+\sum s_i-e$. All phases up to this moment satisfy (4). Since $(t-2)/2\le\lfloor t/2\rfloor-\tfrac12$, and $e_i$ is an integer,

$$e_i\le\lfloor t_i/2\rfloor+\sum_{t\in Q_i}\lfloor t/2\rfloor,\qquad e_0\le\sum_{t\in Q_0}\lfloor t/2\rfloor$$

(if $Q_0$ is empty, then $x_0=1$ and $e_0=0$). Each non-singleton part is some $t_i$ or lies in some $Q_i$, so $e\le\sum\lfloor s_i/2\rfloor$ and $M\ge A+\sum\lceil s_i/2\rceil=P$.

In every case $M\ge\min\lbrace F^{\ast},P-\delta\rbrace$. This proves Proposition 5. $\square$

**Proof of Theorem 1.** By Lemma 2.1, $\chi_g=M^{\ast}$. Propositions 3 and 4 give $M^{\ast}\le\min\lbrace F^{\ast},P-\delta\rbrace$, and Proposition 5 gives the reverse inequality. $\square$

## 6. Proof of Theorem 2

Here $K=A+1$, $H=1$, $P=A+2$ and $\omega=1$. We use Lemma 2.2: $\chi_g=K+\beta^{\ast}$.

**$A\le 2$.** Always $\chi_g\ge K$. If $A=1$, Alice opens the singleton and Bob must open the triple, which is the fixing move. If $A=2$, Alice opens a singleton. If Bob opens the triple, Alice opens the second singleton; if Bob opens the second singleton, Alice opens the triple. In each case her second move is the fixing move and Bob has made no inner move. So $\chi_g=K=A+1$.

**$A\ge 3$, lower bound.** Bob plays (B1). If Alice first opens the triple, $T=2$ and Bob makes an inner move while $A$ singletons are unopened. If Alice first opens a singleton, Bob opens the triple and $T=2$. If Alice now makes an inner move, Bob makes one too, with $A-1\ge 2$ singletons unopened. If Alice instead opens a second singleton, Bob makes an inner move with $A-2\ge 1$ singletons unopened. So $\beta\ge 1$ and $\chi_g\ge K+1$.

**$A\ge 3$, upper bound.** Proposition 3 gives $\chi_g\le P-\delta=A+2$, since $\delta=0$. Directly: Alice plays $\tau$. She opens the triple only as the last part. If Bob opens it, Alice either ends the game or makes an inner move at once, leaving $T=1$, so Bob makes at most one inner move. $\square$

## How the Lean proof works

[The graph reduction](../../lean/BobAnswer.lean) lets us count Bob's inner moves and assume he opens a largest part when the pool is empty. [The savings argument](../../lean/TripleSaving.lean) bounds Alice's cost by $P-\delta$. For the other upper bound, [the schedule](../../lean/TripleSchedule.lean) treats **every** allowed prefix. After Alice opens a singleton, let $a$ be the number left and budget $e$ inner moves by Alice for a prefix of length $j$ and sum at most $a+2e$. If $e\ge2j$ she can already afford to rush after Bob's next opening. Otherwise the first size $u$ leaves at least $4(j-1)$ in the tail. She can therefore spend $f=\min(1,e)$ inner moves and $u-2f$ singletons, returning Bob to an empty pool with the tail still affordable.

For the lower bound, [split play into phases](../../lean/TriplePhase.lean) as in Section 5. At an empty pool with Bob to move write $a$ for the number of singletons, $M$ for the multiset of other sizes and $v$ for Bob's future score. Use $H$ and $\omega$ for this remaining multiset. [The inductive bound](../../lean/PoolTripleBoundary.lean) has two alternatives.

* Either $H\le v$, or both $H\le v+2$ and $2H+a\le 2v+\omega+2$. These are the [parity bounds](../../lean/TripleLedger.lean).
* Or Bob reaches an opening of size $t\ge4$ after $j$ earlier openings, with $e$ inner moves by Alice before it. Then $j$ is strictly smaller than the number of sizes at least four, and
  $$
  tj+\sum_{r\in M}(r-t)^+\le a+2e,\qquad
  a+|M|+e\le v+2j+2 .
  $$

The left side of the first inequality bounds the sum of **any** $j$ sizes. Each part of size $r$ opened by Alice contributes at most $r-2$ to the excess sum, exactly the amount available in the phase balance. This avoids choosing among tied parts. [Including phase zero](../../lean/TripleBounds.lean) gives the parity saving or the required prefix charge, and also handles play ending before Bob opens a part.

**Revision of 29 December 2026.** The formal proof now covers both theorems. The written proof clarifies the use of the whole pool in rule 2, the end of the first stage, the part left at the rush trigger and the count of equal sizes. The values are unchanged.

## References

- [J] L. Jayasinghe, *The game chromatic number of complete multipartite graphs with singletons and large parts*, [arXiv:2610.12508v1](https://arxiv.org/pdf/2610.12508v1#page=7).
- [OTZ] K. Turowski, P. Obszarski, H. Zięba, *The Game Chromatic Number of Complete Multipartite Graphs*, [arXiv:2304.12073v3](https://arxiv.org/pdf/2304.12073v3). See also the [earlier version](https://arxiv.org/pdf/2304.12073v2) on parts of size at least two.
- [FDFD] A. L. C. Furtado, S. Dantas, C. M. H. de Figueiredo, M. Del-Rio-Palma, *Coloring game on complete multipartite with singletons and equal sized parts*, Discrete Mathematics 349(12) (2026), 115291. [Full text](https://pesc.coppe.ufrj.br/~celina/ftp/j/j.disc.2026.115291.pdf).
