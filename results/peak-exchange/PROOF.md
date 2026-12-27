# Moving toward the next required candidate

[Question and result](README.md) · [Lean proof](../../lean/PeakExchange.lean) · [A necessary detour](DETOURS.md)

**Theorem.** Suppose $n\ge 1$ voters rank $m$ candidates strictly and the top $r$ candidates of each voter form an interval on one common axis for every $r$. For every $1\le k\le m$ a rank-PJR+ committee of size $k$ exists. Any two such committees can be joined by at most $2k^2(m-1)+k$ one-for-one exchanges through rank-PJR+ committees of size $k$.

Write $A_v(r)$ for voter $v$'s top $r$ candidates. A set $F$ satisfies rank-PJR+ if, at every rank $r$, each group $G$ of at least $\ell n/k$ voters with a common candidate outside $F$ in their top sets sees at least $\ell$ members of $F$ in the union of those sets. Here $1\le\ell\le k$ is an integer. We keep the same denominator $k$ when testing sets of fewer than $k$ candidates.

## 1. What to fix

A demand consists of a rank $r$, an interval $I$, an anchor $c\in I$ and a group $G$ with $c\in A_v(r)\subseteq I$ for each $v\in G$. It fails on $F$ when

$$
c\notin F,\qquad k|G|\ge n\bigl(|F\cap I|+1\bigr). \tag{1}
$$

Failure violates rank-PJR+ with $\ell=|F\cap I|+1$, which cannot exceed $k$ by (1). Conversely, the union for a violating group is an interval because all its top sets contain a common candidate. This union and any common omitted candidate give (1). Adding names to $F$ can only remove failures.

Starting with $F=\varnothing$, choose a failure of least rank $r$, fix its anchor $q$, and replace $F$ by $F\cup\{q\}$. Repeat while possible. The ranks never decrease. Both endpoints will use the same choices. This follows the idea of handling early demands first in the [ordered exchange argument for PSC of Dong and Peters](https://arxiv.org/pdf/2612.13647v1#page=4). Here removing a winner can *create* a common omitted candidate. The next sections show how to move safely despite this change.

Say that $U$ covers $T$ at rank $r$ if $A_v(r)\subseteq U$ for every $v\in T$. Here $U$ is any candidate set and $T$ any voter set. At each step we have the following bound, both before and after adding the anchor, at the rank of that step.

$$
k|T|+n|F\setminus U|\le nk
\qquad\text{whenever }U\text{ covers }T\text{ at rank }r. \tag{2}
$$

This holds initially. It remains true at any higher rank since the top sets are nested. For the insertion, keep $F$ for the old set and write $(r,I,q,G)$ for the chosen failure. If $q\in U$ the count outside $U$ does not change. Otherwise $G$ and $T$ are disjoint and $U\cup I$ covers $T\cup G$. Apply (2) before insertion to these unions. The additional term $k|G|$ pays for the newly fixed $q$ and every old fixed winner in $I\setminus U$, by (1). This proves (2) after insertion.

Taking $T=U=\varnothing$ shows that we fix at most $k$ candidates. When there is no failure, every size-$k$ completion is valid. Such a completion exists since $m\ge k$.

## 2. If every move fails

Fix a step with old set $F$, next anchor $q$ and rank $r_0$. Let $W$ be a valid size-$k$ committee with $F\subseteq W$ and $q\notin W$. For each movable winner $x\in W\setminus F$, let $y$ be the closest unselected name to $x$ in the direction of $q$, possibly $q$ itself. We show that some exchange of $x$ for its $y$ preserves rank-PJR+.

Suppose all fail. For each $x$ take a failing demand $(r,I,c,G)$ on the changed committee. It has $r\ge r_0$ because the changed committee still contains $F$. Its anchor is either $x$ or outside $W$. Also $x\in I$, since otherwise the omitted anchor was already missing and the number of winners in $I$ did not decrease. In all cases $k|G|\ge n|W\cap I|$.

Call the witness **strong** if $c=x$ and $k|G|\ge n(|W\cap I|+1)$. Every other witness is **ordinary**. For an ordinary witness $y\notin I$. Indeed, if $y\in I$ the winner count is unchanged and only the newly omitted $x$ can cause a failure, with the strong inequality. In particular an ordinary interval excludes $q$. Moreover its anchor is $x$ or is farther from $q$ on the same side. There is no vacant name strictly between $x$ and $y$, and the interval cannot extend across $y$.

Visit movable winners by increasing distance from $q$. At each still uncovered winner $x$, retain its witness and cover the closed segment $P_x$ from $x$ to its anchor $c_x$. Strong witnesses give singleton segments. A retained segment lies inside its own witness interval $I_x$. The segments are disjoint since each extends away from $q$, and any starting point within an earlier segment is skipped. Together the segments contain every movable winner. Only the original witness at the starting point of each segment is used.

## 3. What an interval can cover

Given a union $U$ of witness intervals, call a retained segment **broken** if its anchor belongs to $U$ but the segment is not contained in $U$. Let $b(U)$ be the number of broken segments.

Adding $I_x$ to $U$ covers the whole of $P_x$. A newly broken segment has its anchor in the added interval and its starting point outside that interval. Indeed, the old union did not contain the anchor, and if both endpoints were in the interval the whole segment would be covered. Two facts control $b$.

* An ordinary $I_x$ cannot newly break a segment. Suppose some other segment has its anchor in $I_x$ and its starting point outside $I_x$. The anchor must be vacant, since a selected anchor is its own starting point. On the right of $q$, the segment starts to the left of $I_x$ and ends strictly to the left of $x$ by disjointness from $P_x$. The endpoint lies strictly to the right of $y$ since $I_x$ contains $x$ and excludes $y$. This puts a vacancy strictly between $y$ and $x$. The case on the left follows by reversing the axis.
* Any $I_x$ can newly break at most one segment. A segment with anchor inside and starting point outside must enter the interval from the side facing $q$, since it extends away from $q$. If $q$ belongs to the interval this is impossible. Otherwise every such segment contains the same endpoint of $I_x$, and the segments are disjoint.

In particular an ordinary step with $P_x$ previously broken decreases $b$ by at least one.

## 4. Counting in reverse rank order

Process retained witnesses in **decreasing rank number**, breaking equal ranks arbitrarily. Initially $T$ and $U$ are empty. Skip a witness if $P_x\subseteq U$. Otherwise add its entire group to $T$ and its interval to $U$. Before each addition $U$ covers $T$ at the current rank by nesting. We maintain

$$
k|T|\ \ge\ n|W\cap U|+(n-1)b(U)+\mathbf{1}_{q\in U}. \tag{3}
$$

Here the unit in the final term is a single unit of the integer count. For a processed witness $(r,I,c,G)$ let $t=|W\cap(I\setminus U)|$ before the addition.

**Strong.** The singleton $P_x$ was not covered, so $c=x\notin U$ and $G\cap T$ is empty. The gain is at least $nt+n$. This covers $t$ new winners, at most one new broken segment, and the possible first inclusion of $q$.

**Ordinary with $c\notin U$.** Again $G\cap T$ is empty and the gain is at least $nt$. Neither $b$ nor the indicator can increase.

**Ordinary with $c\in U$.** The segment was broken, so $c$ cannot equal $x$ and must be outside $W$. Put $S=G\cap T$ and $j=|W\cap I\cap U|$. At this one rank $r$ every voter in $S$ has a top set containing $c$ and contained in $I\cap U$. Hence

$$
k|S|<n(j+1).
$$

Otherwise rank-PJR+ for $W$ would require $j+1$ winners in a union containing at most $j$. The contrary inequality $k|S|\ge n(j+1)$ together with $|S|\le n$ would give $j+1\le k$. This argument uses the entire overlap at once, even when $U$ has several components. By integrality the gain $k|G\setminus T|$ is at least $nt-(n-1)$. The decrease of $b$ pays the difference, and $q$ is outside $I$.

This proves (3). At the end, $U$ covers $T$ at rank $r_0$ and contains $W\setminus F$. Consequently $F\setminus U=W\setminus U$. Apply (2) **after** fixing $q$, then use (3) to obtain

$$
nk\ge k|T|+n|(F\cup\{q\})\setminus U|
\ge nk+\mathbf{1}_{q\in U}+n\mathbf{1}_{q\notin U}>nk.
$$

This contradiction proves the existence of a legal exchange.

## 5. Joining the two endpoints

Number the candidates consecutively on the axis. Until $q$ enters, every legal move of the specified kind decreases $\sum_{x\in W}|x-q|$ by a positive integer. The sum is at most $k(m-1)$. Thus from each endpoint we can install $q$ without losing any previously fixed member. Repeat for at most $k$ fixed names. The two completions can now be joined directly in at most $k$ swaps because they both contain the sufficient fixed set. Reverse the second endpoint's path. This gives the stated bound.

The proof gives a polynomial-time algorithm when the axis is given. For each rank, interval and anchor it suffices to take the largest possible group, consisting of all voters with that anchor in the top set and that top set contained in the interval. There are at most $m$ relevant ranks and $O(m^3)$ interval-anchor choices per rank. This tests (1) directly for the fixed set or for each of at most $k$ trial exchanges. No search over paths is needed.
