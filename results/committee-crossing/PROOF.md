# Exchange connectivity for local stability on strict single-crossing profiles

[Question and verification](README.md) · [Dong and Peters, Section 7](https://arxiv.org/pdf/2612.13647v1#page=21)

**Theorem.** Suppose $n\ge1$ voters have strict single-crossing preferences on a set $C$ of $m$ candidates. Let $q\ge1$ be an integer, $1\le k\le m$, and $\lfloor n/q\rfloor\le k$. A set is called $q$-stable if no candidate is preferred to every member of the set by at least $q$ voters. The graph of $q$-stable $k$-committees under single exchanges is nonempty and connected, with diameter at most $4k$.

Taking $q=\lceil n/k\rceil$ answers the single-crossing local-stability question in Dong–Peters, §7, for the linear orders of §2 and the threshold of §6. The alternative strict size threshold also follows by taking $q=\lfloor n/k\rfloor+1$.

## 1. Order, windows and the target

Fix the single-crossing voter order $1,\ldots,n$. Order the candidates by voter 1, writing $a<b$ when voter 1 prefers $a$ to $b$. For $a<b$ the voters preferring $a$ to $b$ form a prefix, and those preferring $b$ to $a$ form a suffix. This includes pairs that never cross. Write $T_D(i)$ for voter $i$'s best candidate in a nonempty set $D$, and $T(i)=T_C(i)$ for the unrestricted favourite.

A candidate beats a set at voter $i$ if $i$ strictly prefers it to every member of that set. Beating the empty set is vacuous. The voters where a given candidate beats a set form an interval, by intersection of prefixes and suffixes. Thus a violation is equivalent to beating the set throughout a window of $q$ consecutive voters. A member cannot itself beat the set. Any superset of a stable set is stable, with $q$ kept fixed throughout.

Put
$$
h=\lfloor n/q\rfloor,\qquad K=\{T(jq):1\le j\le h\}.
$$
Every $q$-window contains a multiple of $q$, so $K$ is stable and $|K|\le k$. Hence stable $k$-committees exist. We will take any one of them to a committee containing $K$.

For now allow stable sets of size at most $k$, with a step adding, deleting or exchanging one member. Section 5 lifts the construction to exactly $k$ members. There are two phases. First we reserve temporary candidates one by one, each of which rules out an entire range of challengers. Then we replace them by unrestricted favourites in the opposite order.

## 2. The invariant

Decompose the current set as $B\cup W$. The candidates in $B$ are temporarily fixed. Write
$$
A=\{c\in C:c<b\text{ for every }b\in B\},\qquad r=k-|B|.
$$
Thus $A=C$ when $B$ is empty. For each $c\in A$ the voters where $c$ beats $B$ form a prefix. Let $N=N(B)$ be the maximum length of these prefixes, taking $N=0$ if $A$ is empty.

We maintain three conditions.

1. $W\subseteq A$, $|W|\le r$, and $B\cup W$ is stable.
2. No $c\notin A$ beats $B$ throughout a $q$-window.
3. $N<(r+1)q$.

Initially $B=\varnothing$, $W$ is the given committee, $r=k$ and $N=n$, so the conditions hold. When $N<q$, $B$ alone is stable by condition 2 and the definition of $N$. Delete all of $W$ one member at a time and end this phase. This case always applies when $r=0$.

Otherwise $N\ge q$. In particular $W$ cannot be empty, since some $c\in A$ beats $B$ throughout $[1,q]$. While the greatest member of $W$ in candidate order is no voter's best in $B\cup W$, delete it. This preserves every voter's best selected candidate and thus preserves stability. The process cannot empty $W$.

## 3. Reserving one candidate

Let $v=\max W$ after these deletions, $P=W\setminus\{v\}$, and let $a$ be the first voter at which $v$ is best in $B\cup W$. Every member of $P$ is earlier than $v$, so $v$ beats all of $P$ from $a$ onward.

Consider the auxiliary choice
$$
u=T_{\{d\in A:d\ge v\}}(a).
$$
The set $B\cup P\cup\{u\}$ is stable. Indeed, before $a$ the previous best is retained, and from $a$ onward $u$ is at least as good as $v$, since $u\ge v$ and it wins or equals $v$ at $a$.

**Protection against later challengers.** No $c\in A$ with $c>u$ beats $B\cup\{u\}$ throughout a $q$-window. To see this, $u$ beats $c$ at $a$ by its definition and therefore at all earlier voters. Such a window would have to start after $a$. There $u$ beats all of $P$, so the window would also block the stable auxiliary set.

Now take
$$
x_r=\min\{rq,N\},\qquad z_r=T_{\{d\in C:d\le u\}}(x_r).
$$
Abbreviate $x=x_r$ and $z=z_r$. The domain of this last choice is contained in $A$. Every $q$-window on which a candidate in $A$ beats $B$ lies in $[1,N]$, hence starts at or before $N-q+1\le x$. Indeed, $N<(r+1)q$ implies $N-q+1\le rq$, and $N-q+1\le N$.

By the choice of $z$ and single crossing,

- $z$ beats every $d$ with $z<d\le u$ throughout $[1,x]$,
- $z$ beats every $d<z$ from $x$ onward.

Let $U=\{w\in P:w<z\}$. We claim that $B\cup\{z\}\cup U$ is stable and that $B\cup\{z\}$ alone stops every challenger at or after $z$.

- Challengers outside $A$ are already stopped by $B$.
- For $z\le c\le u$, a relevant window starts at a voter where $c$ cannot beat $z$.
- Suppose $c\in A$ with $c>u$ beats $B\cup\{z\}$ throughout a window starting at $s$. Since $s\le x$, at $s$ we have $z$ at least as good as $u$. Thus $c$ beats $u$ at $s$ and, since $c>u$, throughout the window. This contradicts protection against later challengers.
- If $c<z$ beats $z$ throughout a window, the window lies strictly before $x$. There $z$ is at least as good as $u$ and all members of $P\setminus U$, since these candidates lie between $z$ and $u$ inclusive. Thus a block against $B\cup\{z\}\cup U$ would also block the stable auxiliary set.

This proves the claim. **There is no need to install $u$.** If $z\notin W$, exchange $v$ directly for $z$. If $z\in W$, keep it. Delete unwanted members one at a time to leave $B\cup\{z\}\cup U$. Every intermediate set contains that stable set, so all steps are stable. In particular, even when $z>v$, the definition of $U$ excludes $v$ so that this direct exchange is valid.

Set $B'=B\cup\{z\}$, $W'=U$. The new open candidates are precisely those before $z$. All of them lose to $z$ from $x$ onward, so
$$
N(B')<x\le rq.
$$
Also $|U|\le |W|-1\le r-1$, and the claim gives condition 2 for $B'$. Thus the invariant holds with budget $r-1$. This completes the descent step, using at most one exchange and any needed deletions.

## 4. Installing the unrestricted favourites

Suppose the descent ends with remaining budget $d$. After the terminal deletions our set consists of the distinct reserved candidates $z_{d+1},\ldots,z_k$. The key property of each $z_j$ is that it beats every earlier candidate from $x_j$ onward, with $x_j\le jq$.

Regard the set as a list with positions $1,\ldots,k$, the first $d$ empty and the remaining positions occupied by the corresponding $z_j$. A list represents the set of its distinct nonempty entries. Changing one position adds at most one candidate and removes at most one.

For $j=1,\ldots,h$ in increasing order, set position $j$ to $T(jq)$. Every window starting at or before $jq$ contains some $iq$ with $1\le i\le j$ and hence is protected by an installed favourite. On a window starting after $jq$ there is no loss if position $j$ was empty. Otherwise $z_j$ beats every earlier candidate at $jq$, so $T(jq)$ is either $z_j$ itself or a later candidate that beats $z_j$ at $jq$. In either case the new entry is at least as good as the old one throughout the window. This proves stability after each step.

All first $h$ entries now represent $K$. Delete entries beyond $h$ as desired. No installed favourite is lost when another copy is removed. This phase introduces at most $|K|$ candidates, since each newly installed favourite is retained for the rest of the phase.

## 5. Exactly $k$ members and the diameter

For each successive stable set $S$ of size at most $k$, maintain a stable $k$-superset $H$. Initially this is the given committee. If the next set $S'$ is already contained in $H$, keep $H$. Otherwise $S'\setminus H$ contains exactly one candidate, and some member of $H$ lies outside $S'$ because $|S'|\le k$. Exchange that member for the missing candidate. The result is stable since it contains $S'$. This also handles coincident list entries and inactive padding.

The descent introduces at most $k$ candidates, and the installation phase at most $|K|$. Thus any stable committee reaches a $k$-superset of $K$ in at most $k+|K|$ exchanges. Any two such supersets are joined in at most $k-|K|$ exchanges by retaining $K$ and exchanging the differences. Reversing the second path gives a bound of
$$
2(k+|K|)+k-|K|=3k+|K|\le4k.
$$
This proves the theorem. ∎

## Scope and endpoint checks

- Every comparison uses actual voter positions, so simultaneous pair crossings at one gap, identical consecutive rankings, and pairs that never cross are allowed. Indifference within a voter's ranking is outside the strict hypothesis.
- An active member is needed only at the choice of $v$. No assumption requires all members to be active, and no favourite has to be kept throughout the path.
- Equality in $N-q+1\le x$ is harmless because the comparison holds at $x$ itself. The reduction $N(B')<x$ is strict for the same reason. Both $q=1$ and $q>n$ are covered, with an empty target in the latter case.
