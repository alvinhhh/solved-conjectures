# An optimal opening rule for Bob on every complete multipartite graph

## 1. The question and the answer

In the colouring game Alice and Bob alternately colour one uncoloured vertex properly from a fixed palette. Alice starts. She wins if they finish the graph. Bob wins as soon as any uncoloured vertex has no legal colour, even if a different vertex can still be played. A part of a complete multipartite graph is **open** once it contains a coloured vertex. The **fixing move** opens the last part.

**Theorem.** On every complete multipartite graph, Bob's strategy $(B1')$ of Obszarski, Turowski and Zięba is optimal. Until the fixing move, Bob can use the following rule.

1. If Alice's last part still has an uncoloured vertex, play there.
2. Otherwise, among open parts with uncoloured vertices choose one with the fewest left, if any.
3. With no such part, open a largest part if its size is at least three. If all remaining sizes are one or two, open a smallest part.

Bob uses a fresh colour whenever possible. Otherwise he reuses any colour already present in the chosen part. All ties in these instructions are immaterial. Optimality means that if Bob can win with the given palette, these choices win for him.

This answers [Open problem 1 on page 10 of the 2023 version](https://arxiv.org/pdf/2304.12073v2#page=10), also a conjecture in [version 1](https://arxiv.org/pdf/2304.12073v1). The authors proposed the strategy and reported a search through twenty vertices. In [version 3](https://arxiv.org/pdf/2304.12073v3), Turowski, Obszarski and Zięba give a polynomial algorithm. Their Theorem 23 allows Bob to choose between the largest remaining sizes of the two parities. We show how to make this choice directly. The rule here is $(B1')$ of version 2, with its special provision for sizes one and two. The earlier $(B1)$ in Definition 4 of version 3 always opens a largest part when none is partially filled. [Jayasinghe, Section 5](https://arxiv.org/pdf/2610.12508v1#page=7) discusses the general question after establishing a special case. Open problem 2 in version 2 asks separately for a general formula for the game chromatic number.

## 2. The numerical game

We use the reduction of version 3, Theorem 17. Write $U$ for the multiset of unopened sizes and $p$ for the number of uncoloured vertices in open parts, called the pool. Write $U+r$ for adjoining one occurrence of $r$. An opening of size $r$ removes that occurrence and adds $r-1$ to $p$. A pool move requires $p>0$ and subtracts one. The game ends when $U$ is empty. Bob scores one for each of his pool moves and zero otherwise. Alice minimises his score. Let $A(U,p)$ and $B(U,p)$ be the remaining values with Alice and Bob to move respectively. Both are zero for empty $U$. All recurrences terminate since $p+\sum_{r\in U}r$ falls by one.

Indeed, in a play with unlimited colours each opening consumes a distinct colour. On a pool move Alice can reuse a local colour and Bob can introduce a new one. The choice does not alter the numerical continuation, since a colour cannot occur in two different parts. Thus the minimax count of colours through the fixing move is the number of parts plus Bob's score. This is the game chromatic number. With that many colours Alice can reach the fixing move, after which every remaining vertex can reuse a local colour. Conversely, if a Bob strategy forces more colours than the palette holds, the palette must run out while a part is unopened. Every vertex there is then blocked. In particular, this reasoning applies to the specific Bob strategy above.

We will repeatedly use the pool rule from version 3, Corollary 19,

$$
B(U,p)=1+A(U,p-1)\quad(U\ne\varnothing,\ p>0).
\tag{1}
$$

Here is the authors' coupling argument in this notation. Compare $(V+r,t)$ and $(V,t+r)$, marking the extra part in the first game and $r$ pool vertices in the second. Corresponding moves outside the marks have identical effects. The first move using a mark gives identical successor states, and contributes scores differing by at most one. If the second game finishes first without using marks, only the marked part remains in the first. Alice can finish immediately on her turn, so at most one further point is possible. Taking minima and maxima gives $|A(V+r,t)-A(V,t+r)|\le1$. At $t=p-1$ this says that opening $r$ cannot beat the pool move. This proves (1).

So Bob may always consume a pool vertex when one is available. Whenever we specify a sequence for Alice with these replies, (1) makes the resulting cost an upper bound against optimal Bob play. Also,

$$
A(U,p)\le |U|-1\qquad (U\ne\varnothing),
\tag{2}
$$

since Alice can open a part on every turn.

## 3. The exchange

We prove that if Bob faces an empty pool and a largest unopened size $a\ge3$, he can optimally open $a$. Induct on the number of unopened parts. The assertion is immediate for one part. Write the multiset as $W+a+b$, where $b$ is any alternative. Equal sizes give equality, so suppose $1\le b<a$. It suffices to prove

$$
A(W+b,a-1)\ \ge\ A(W+a,b-1).
\tag{3}
$$

Distinguish occurrences of equal sizes. On the left, take an optimal Alice strategy with Bob playing by (1) whenever possible and otherwise optimally. If Alice opens all remaining parts before Bob has to open, Bob scores at least $|W|$ points. This suffices by (2) on the right. Otherwise stop at the first Bob turn with zero pool and at least one unopened part.

Let $Q$ list the sizes Alice opened in this prefix, and $e$ her number of pool moves. Bob scored $|Q|+e-1$. The balance equation is

$$
2e=a+\sum_{r\in Q}(r-2).
\tag{4}
$$

To see the extra unit in (4), charge a prospective Bob pool reply to every Alice move, including the last. An opening of size $r$ then changes the balance by $r-2$ and an Alice pool move by $-2$. The initial balance is $a-1$ and the final formal balance is $-1$, because the last reply is absent.

**Scheduling observation.** Given a starting pool $c-1\ge0$, any list of these changes ending at $-1$ can be realised if at least one unopened part is kept in reserve. Put openings of size at least two first, then the strictly negative changes. Every proper prefix has nonnegative balance. The last step is a singleton from zero or a pool move from one. Every earlier Alice pool move starts with at least two vertices, and every earlier Alice move leaves a pool vertex for Bob. The same ordering works if the desired final balance is nonnegative, now including a Bob reply to every step. We will invoke this latter version even when the reserve would be empty, in which case Alice instead rushes by (2) at cost no larger than the number of planned steps.

If Alice opened the distinguished $b$ in $Q$, replace that occurrence by $a$ on the right. The change $a-b$ exactly offsets the smaller starting pool. Equation (4) and the scheduling observation give the same score and the same remaining multiset at Bob's next opening. This proves (3) in this case.

Suppose now $W=Q+V$ in multiset notation, with the distinguished $b$ still unopened. Bob could next open $b$ on the left, hence

$$
A(W+b,a-1)\ \ge\ |Q|+e-1+A(V,b-1).
\tag{5}
$$

We construct an Alice play on the right with cost at most the right side of (5).

### 3.1. Moving part of the prefix past Bob's opening

Set $d=a-b$. Suppose there is a submultiset $L$ of $Q$ and an integer $0\le f\le e$ with

$$
2f-\sum_{r\in L}(r-2)=d.
\tag{6}
$$

On the right Alice first plays $Q\setminus L$ and $e-f$ pool moves. Subtraction in (4) gives the required balance equation with $b$ in place of $a$. This prefix is nonempty since $b>0$. The part $a$ remains in reserve. Bob now faces $V+L+a$ with empty pool. This is a strictly smaller position for the induction, with at most $|W|+1$ unopened parts, and $a$ is still largest. Thus he may optimally open $a$.

Alice plays the saved $L$ and $f$ pool moves. Their total change is $-d$, leaving balance $b-1$ and multiset $V$. The combined cost before continuation is at most

$$
(|Q|-|L|+e-f-1)+(|L|+f)=|Q|+e-1.
$$

If $V$ is empty, the second portion can instead cost at most $\max(0,|L|-1)$ by rushing, including zero when Bob's opening already ended the game. This gives (3).

Let $x$ count the singletons in $Q$. Equation (4) gives $x+2e\ge a$.

- If $d$ is even or $x>0$, use $u=\max(d\bmod 2,d-2e)$ singletons as $L$. Then $u\le x$, $u\le d$ and $u$ has the parity of $d$, so $f=(d-u)/2$ works.
- If $x=0$, $d$ is odd and an odd $r$ occurs in $Q$, use $L=\{r\}$ and $f=(d+r-2)/2$. The other sizes are at least two, so $2e\ge a+r-2$ and $f\le e$.

### 3.2. The all-even prefix

It remains that all sizes in $Q$ are even, possibly with $Q$ empty. By (4), $a$ is even, so $a\ge4$. Under the same induction hypothesis, for any submultiset $V$ of $W$ and any $p\ge0$,

$$
A(V+a,p)\le A(V,p)+(a-2)/2.
\tag{7}
$$

If $V$ is empty Alice can finish at once. Otherwise imitate optimal Alice play on $V$ with Bob consuming pool vertices. Leave the extra $a$ untouched until the smaller game ends or Bob faces a zero pool with unopened parts. If the smaller game ends, Bob can score at most one extra point before Alice opens $a$. With zero pool Bob must open $a$ himself. Either way the extra cost is at most $(a-2)/2$.

In the other case let $Z\subseteq V$ be the nonempty remaining multiset in the smaller game. Its continuation is $B(Z,0)$. In the enlarged game the induction hypothesis applies to $Z+a$ because $|Z|+1\le |W|+1$. Bob may optimally open $a$. Starting with the odd pool $a-1$, Alice repeatedly takes a pool vertex. After exactly $(a-2)/2$ Bob replies, Alice takes the last vertex and Bob faces $(Z,0)$. This proves (7).

On the right of (3), Alice now opens $Q$ and takes $\sum_{r\in Q}(r-2)/2$ pool moves. The total change is zero, so the scheduling observation applies with $a$ in reserve. This costs $\sum_{r\in Q}r/2$ and leaves $V+a$ at pool $b-1$. By (7) and (4) her total cost is at most

$$
\sum_{r\in Q}r/2+(a-2)/2+A(V,b-1)
=|Q|+e-1+A(V,b-1).
$$

Together with (5) this finishes the induction.

## 4. When only singletons and pairs remain

Here is a direct calculation for the residual states, including arbitrary pool sizes. Write $x,y$ for the counts of ones and twos, $m=x+y$, $E=\max(y-1,0)$ and use brackets for indicators. For $m\ge1$ we have

$$
\begin{aligned}
A(x,y,p)&=\min\big\{m-1,\ \lfloor p/2\rfloor+[x+p\text{ even}]E\big\},\\
B(x,y,0)&=[x\text{ odd}]E.
\end{aligned}
\tag{8}
$$

In particular at zero pool Bob can optimally open a singleton whenever one exists.

Induct on $x+2y+p$, using (1). The cases $m=1$ of (8) are immediate. Suppose $m\ge2$, and consider only available options.

- **Bob at zero.** Opening a singleton gives $A(x-1,y,0)=[x\text{ odd}]E$ since $x\ge1$ implies $E\le m-2$. Opening a pair gives $\min\{m-2,[x\text{ odd}]\max(y-2,0)\}$, no larger. If $x=0$ this is zero and it is the only choice.
- **Alice at zero.** Opening a singleton gives $[x\text{ even}]E$. Opening a pair gives $1+A(x,y-1,0)$, at least this much, with equality if $x=0$.
- **Alice at one.** Taking the pool vertex gives $[x\text{ odd}]E$. Opening a singleton gives $1+A(x-1,y,0)$ and opening a pair gives $1+A(x,y-1,1)$. Each is at least the displayed value.
- **Alice at $p\ge2$.** Taking a pool vertex gives $1+A(x,y,p-2)$. Opening a singleton or a pair gives $1+A(x-1,y,p-1)$ or $1+A(x,y-1,p)$. The parity indicator is the same in all three expressions. Put $L=\lfloor p/2\rfloor+[x+p\text{ even}]E$. The first expression is $\min(m,L)$. Both openings cost at least $\min(m-1,L)$, as the floor or $E$ decreases by at most one, and every opening costs at most $m-1$. Thus the minimum is exactly $\min(m-1,L)$.

This proves (8). The calculation is included for the strategy at intermediate positions. The initial-position game chromatic numbers with only singletons and pairs are already known, as discussed in [Jayasinghe, Section 1.1](https://arxiv.org/pdf/2610.12508v1).

## 5. Conclusion

The first two rules of $(B1')$ each consume a pool vertex and achieve (1). All choices of a pool vertex have the same successor state and score. At an empty pool, Section 3 settles every position with some size at least three, and Section 4 settles the rest. These are optimal choices at every Bob turn before the fixing move. The palette argument of Section 2 transfers them to the original game. $\square$
