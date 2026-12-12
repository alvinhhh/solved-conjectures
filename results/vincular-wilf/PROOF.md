# A refined Wilf-equivalence for 14-2-3 and 2-14-3

[Result and references](README.md) · 11 December 2026 · Unrefereed

**Priority correction, 11 December 2026.** The counting equivalence already appears in an [earlier-dated proof](https://github.com/FlareZ123/sniper/commit/c28a317e416d7856b962e6ad658c6cfdd261452a). See the [correction and comparison of statistics](README.md) for the scope of this argument.

## Statement

Write $A_n$ for the permutations of $[n]$ avoiding $14$-$2$-$3$ and $P_n$ for those avoiding $2$-$14$-$3$. Thus, for each adjacent ascent $a,b$, the first condition forbids $a<c<d<b$ with $c,d$ appearing in that order after $b$. The second forbids $a<c<d<b$ with $c$ before $a$ and $d$ after $b$.

For $p\in A_n$ let $m(p)$ count positions to insert a new minimum, including both ends, preserving avoidance. For $p\in P_n$ let $r(p)$ count ranks in $[n+1]$ that can be appended on the right, increasing the old entries at least that rank by one, preserving avoidance.

**Theorem.** For every $n\ge 0$,
$$
\sum_{p\in A_n}u^{m(p)-1} = \sum_{p\in P_n}u^{r(p)-1}.
$$

At $u=1$ this proves [Baxter and Shattuck, Conjecture 22(2), §6, p. 19 of the preprint](https://arxiv.org/pdf/1309.7111#page=19), p. 43 in the [2015 journal version](https://doi.org/10.4310/JOC.2015.v6.n1.a2). Together with their Theorem 20, reversal of $41$-$2$-$3$, and [Bouvel, Guerrini, Rechnitzer and Rinaldi, Propositions 3 and 5 and Corollary 6](https://arxiv.org/pdf/1702.04529#page=6), it proves the four-way equivalence in [Beaton and Britt, Conjecture 6.1(1)](https://arxiv.org/pdf/2612.16039#page=18).

Here a dash permits a gap of any nonnegative size. In the four-way statement the two other patterns are **2-41-3** and **3-2-14**. The cited results connect the former to **2-14-3** and the latter to **14-2-3**. The new identity links these two pairs.

## 1. Inserting a minimum

Deleting the minimum from a member of $A_n$ preserves avoidance. Indeed, if a new adjacent ascent $a,b$ created by deletion witnessed a forbidden occurrence, the original consecutive pair $1,b$ would have witnessed one with the same two later letters.

Call a letter $b$ active when the subsequence of smaller letters to its right is decreasing, allowing length zero or one. Inserting a new minimum immediately before $b$ is legal exactly when $b$ is active. Only the new ascent to $b$ can create an occurrence. Inserting at the end is always legal. Thus $m-1$ counts active letters.

List the active letters from left to right, cutting just after each right-to-left minimum. Every such minimum is active, including the last letter of a nonempty permutation. Record the block sizes as a stack $(a_1,\ldots,a_f)$ with the top on the left. Its mass is the sum of its entries. The empty permutation gives the empty stack.

The rule for a step is as follows.

1. Pop any number of entries from the top, possibly zero or all. Let $k$ be their sum.
2. If a top entry $a$ remains, decrease it by any $d$ in $0,\ldots,a-1$.
3. Push $1+k$.

To see this, insert before the $(d+1)$st active letter of the first block left after the pops, or at the end if all blocks were popped. Old inactive letters stay inactive. Active letters to the right stay active. An active letter $x$ to the left loses activity exactly if some old letter $y<x$ lies to the right of the insertion. This happens for each of the $d$ preceding active letters in the chosen block, since its terminal minimum is still to the right. It cannot happen in any popped block. For a popped block, its terminal right-to-left minimum $v$ is the minimum of the suffix starting at $x$ (the first right-to-left minimum at or after $x$). Thus $v\le x$ and $v<y$ for any $y$ after the insertion. If $y<x$, then $v<y<x$, and the increasing pair $v,y$ would already contradict activity of $x$. The new minimum replaces all earlier right-to-left minima and terminates the new first block. This proves the rule, including insertion at the end.

Every sequence of choices starting at the empty stack reconstructs a unique permutation, since the block and offset specify the insertion position, and deletion gives the unique parent. Choices are counted with multiplicity throughout.

## 2. A recurrence with an auxiliary index

Use formal series in a central variable $z$ over the ring of row-finite integer matrices indexed by nonnegative integers. Each coefficient matrix has finite support in each row. Consequently all products below are associative and coefficientwise finite. Write $I$ for the identity, $U_{ij}=[j=i+1]$, $S=U^{\mathsf T}$, $D_{ij}=[j\le i]$, and $E_{ij}=[i=j=0]$. In particular
$$
US=I,\quad SU=I-E,\quad SD=DS=D-I,\quad UD=D+U.
$$

Whenever a step pops the entire stack, including when it starts empty, allow a decoration by an arbitrary nonnegative integer. It has no effect on the stack. Let $B_{ij}$ count histories from empty by length, with total decoration exactly $i$ and final mass $j$. At length $n$ the mass is at most $n$, since a step increases it by at most one. Each fixed total decoration has only finitely many allocations to the steps. Thus row zero counts the desired ordinary histories. Define
$$
Y=\sum_{q\ge0} S^q B U^q,\qquad
Y_{kt}=\sum_{s=0}^{k} B_{s,t-k+s},
$$
taking negative column indices as zero. This sum stops at $q=k$ on row $k$. We claim
$$
B=E+zD B Y U. \tag{1}
$$

In a nonempty history take the **last** step that pops the entire stack. Such a step exists because the first step starts empty. The prefix before it has decoration $r\le i$ and mass $k$, counted by $B_{rk}$. That step takes decoration $i-r$ and pushes $1+k$. This bottom entry is never popped again. Erase it from the remainder. The resulting suffix is an independent history from empty. Exactly when a suffix step pops the entire stack above the bottom, the original step can decrease the bottom entry. Record that decrease as the suffix decoration. Their total $s$ can be anything up to $k$. Conversely this total bound suffices at every step, since the decreases are nonnegative and the bottom must stay positive. These suffix decorations encode decreases and contribute nothing to $i$.

For suffix mass $l$ the final mass is $k+1-s+l$. Thus the suffix contributes $(YU)_{kj}$ at final mass $j$, and summing over $r\le i$ gives (1). The empty history contributes $E$. Since the right side beyond $E$ contains a factor $z$ and $Y$ is determined linearly by $B$, (1) determines every coefficient uniquely.

## 3. Walks for plane permutations

We recall the plane-permutation rule of [Bouvel et al., §3.2, Proposition 5](https://arxiv.org/pdf/1702.04529#page=6), shifting both coordinates down by one. The same step vectors occur in [Borga, §5.1.1, equations (5.2)–(5.3)](https://arxiv.org/pdf/2112.00159#page=31) for semi-Baxter permutations. For a nonempty $p\in P_n$ with last letter $t$, let $h+1$ count legal ranks above $t$, and $k+1$ those at most $t$. The two extreme ranks are legal. From the singleton at $(0,0)$ the steps are
$$
A_d:(h,k)\longmapsto(h-d,k+1)\quad(0\le d\le h),\qquad
C_d:(h,k)\longmapsto(h+1+d,k-d)\quad(0\le d\le k).
$$

Indeed a rank $x$ is forbidden precisely when some earlier $c$ and adjacent ascent $a,b$ after it satisfy $a<c<x\le b$. Write $L$ for the old legal ranks. Upon appending a legal $x$, the set of new sites allowed by the old ascents is
$$
\{y\in L:y\le x\}\ \cup\ \{y+1:y\in L,\ y\ge x\}.
$$
Indeed deleting the appended letter collapses its two neighboring sites to $x$ and preserves all old constraints.

If $x\le t$ there is no new ascent. Choosing the $(d+1)$st legal rank downwards from the largest legal rank at most $t$ leaves $k+1-d$ lower and $h+2+d$ upper sites. This gives $C_d$.

If $x>t$, the new ascent removes precisely the still legal sites in $t+2,\ldots,x$. When this range is nonempty the old value $t+1$ occurs before $t$ and witnesses every removal. The site $t+1$ was legal before the append and remains so. Indeed, an earlier witness with $c<t+1\le b$ would satisfy $c<t$ since $c$ precedes the ascent and the last letter is $t$. Also $b>t$, so the ascent ends before the last letter. The four letters in position order $c,a,b,t$ would satisfy $a<c<t<b$, contradicting avoidance. Choosing the $(d+1)$st legal rank above $t$ in increasing order therefore leaves $k+2$ lower and $h+1-d$ upper sites. This gives $A_d$.

Deleting the final letter preserves avoidance, so the walk counts exactly the permutations. The exponent $r-1$ is $h+k+1$.

Let $G_{ij}$ count all such walks starting at $(i,0)$, ending anywhere of total coordinate sum $j$, with weight $z$ per step. Row $i$ at degree $n$ has support in $j\le i+n$. Put
$$
W=GU,\qquad X=I+zW,\qquad H=I+zDW.
$$
Then
$$
G=XH. \tag{2}
$$

Split a walk at its last visit to $k=0$. Its prefix ending there is empty or consists of any walk followed by the unique $C$ step bringing $k$ to zero. This adds one to the total, giving $X$. Starting now at $(a,0)$, the remaining segment is empty or begins by moving to $(b,1)$ with $0\le b\le a$. It then stays at height at least one. Subtracting one from the second coordinate turns the rest into an unrestricted walk of the same type from $(b,0)$, since each step constraint is exactly nonnegativity of the destination coordinates. Restoring the unit and summing over $b$ gives $H$. This proves (2).

## 4. Identifying the two recurrences

We will show that $H=Y$. Put $F=H-SHU$. Telescoping row by row gives $H=\sum_{q\ge0} S^q F U^q$. It remains to show $F=E+zD F H U$.

First, $W=XHU=(I+zW)HU$. Thus $W$ commutes with $HU$, since
$$
W=HU(I-zHU)^{-1}=\sum_{j\ge0}z^j(HU)^{j+1}.
$$
By $UD=D+U$, we have $UH=U+(H-I)+zUW$. Consequently
$$
HUH=HU+H(H-I)+zHUW=W+H(H-I),
$$
using commutation in the last equality. Also $H-S(H-I)=X$ by $SD=D-I$. Hence
$$
FH=H^2-SHUH=(H-S(H-I))H-SW=G-SGU.
$$
Finally $DS=SD$ gives
$$
\begin{aligned}
F &= I-SU+z(DW-SDWU)\\
  &= E+zD(G-SGU)U\\
  &= E+zDFHU.
\end{aligned}
$$
By the uniqueness in (1), $F=B$ and $H=Y$.

Row zero of $B=H-SHU$ equals row zero of $H=I+zDGU$. The identity term counts the empty permutation. The other term counts a walk from $(0,0)$ with one extra power of $z$ for the singleton and one extra column for the shift from $h+k$ to $r-1$. Since the stack column counts $m-1$, this proves the theorem for every size and every exponent. $\square$

## Interpretation and checks

The subtraction defining $F$ has a direct meaning. The series $H$ counts the walks with no visit to height zero after time zero, including the empty walk. For $i>0$, translating the first coordinate of such a walk from $(i-1,0)$ up by one gives exactly the walks from $(i,0)$ staying strictly to the right of the vertical axis. The terminal sum also rises by one. Subtracting $SHU$ therefore retains just the walks touching the vertical axis, with time zero included. The same interpretation holds in row zero because the subtracted term vanishes there.

The [finite checks](verify.py) compare both definitions of avoidance, the two distributions and the auxiliary identity. The argument above holds coefficient by coefficient for every size.
