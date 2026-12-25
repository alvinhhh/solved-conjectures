# When a minority can veto without deciding

## Question

[Yoshimura, §3.2](https://arxiv.org/pdf/2611.18282v1#page=10) asks how to characterize the anonymous, unanimous and winner-monotone tops-only voting rules whose RAT-degree attains the upper bound $\lceil n/2\rceil$.

There are $n\ge2$ voters and a finite set $X$ of at least three alternatives. A tops-only rule is a map $f:X^n\to X$. A preference is any weak order on $X$ with a unique top, so indifference below the top is allowed. Winner monotonicity says that if $f(t)=x$, then $x$ still wins after any voter changes their ballot to $x$. Unanimity says $f(x,\ldots,x)=x$.

A voter with preference $R$ and top $p$ knows a list $s$ of $k$ other ballots. A report $q$ is a **safe manipulation given $s$** if $f(q,s,u)\mathrel R f(p,s,u)$ for every list $u$ of the remaining $n-k-1$ ballots, with strict preference for at least one $u$. The RAT-degree $d_{\mathrm{RAT}}(f)$, introduced by [Hartman et al.](https://arxiv.org/abs/2502.18805), is the least $k\in\{0,\ldots,n-1\}$ for which some voter, preference and list of $k$ ballots allow a safe manipulation. It is $n$ if there is none.

## Answer

For a list $s$ of $k\le n-1$ ballots, let
$$
 E(s)=\{f(s,v):v\in X^{n-k}\}
$$
be the set of alternatives that can still win. Call $s$ **open** if $E(s)=X$, **decided** if $|E(s)|=1$, and **partial** otherwise. A partial list rules out some alternative without settling the outcome.

**Theorem.** Let $f$ be anonymous and winner monotone. A voter who knows a list $s$ of at most $n-1$ other ballots has a safe manipulation, for some preference, if and only if $s$ is partial. Hence $d_{\mathrm{RAT}}(f)$ is the least size of a partial list, or $n$ if no list of at most $n-1$ ballots is partial.

**Corollary.** Let $f$ be anonymous, unanimous and winner monotone. Then $d_{\mathrm{RAT}}(f)=\lceil n/2\rceil$ if and only if every list of fewer than $n/2$ ballots is open or decided.

In words, the bound is attained exactly when fewer than half the voters can never veto an alternative without also deciding the election.

## What the source already proves

Nearly all of the argument is in the source's appendix. The [proof of its Theorem 1](https://arxiv.org/pdf/2611.18282v1#page=19) introduces the set $E(s)$ and shows, for $k=\lceil n/2\rceil$, that a partial list gives a safe manipulation. The preference and the reasoning used below for partial lists are the ones given there. That proof also notes that when $E(s)=X$, each alternative wins if all remaining voters report it. The [proof of its Theorem 4](https://arxiv.org/pdf/2611.18282v1#page=21) changes ballots one at a time to show that every misreport can be harmful under the majority criterion.

Two observations complete the characterization. The first argument works for every $k\le n-1$. The second uses the majority criterion only to obtain the two endpoints of the chain, and an open list supplies both. The source states neither the resulting formula nor the equivalence.

## Proof of the theorem

By anonymity only the multiset of ballots matters. Write $x^j$ for $j$ ballots for $x$. We use one fact throughout.
$$
 x\in E(s)\quad\Longleftrightarrow\quad f(s,x^{n-k})=x. \tag{1}
$$
If $f(s,v)=x$, change the ballots of $v$ to $x$ one at a time and apply winner monotonicity. The converse is immediate.

Fix a list $s$ of $k\le n-1$ ballots and put $m=n-k\ge1$.

**Decided lists.** The voter's report never changes the outcome, so no report is profitable.

**Open lists.** Let the voter have top $p$ and consider a report $q\ne p$. By (1), $f(s,p^m)=p$ and $f(s,q^m)=q$. Change the $m$ ballots from $p$ to $q$ one at a time and stop at the first outcome other than $p$. Let $u$ be the other $m-1$ ballots at that step. By anonymity the voter can be taken as the one who switches, so
$$
 f(p,s,u)=p,\qquad f(q,s,u)\ne p.
$$
The top is unique, so reporting $q$ is strictly harmful at $u$. No report is safe other than the truth.

**Partial lists.** Choose $p\notin E(s)$. There are a report $q$ and a list $u$ of $m-1$ ballots with
$$
 x=f(p,s,u)\ne f(q,s,u)=y.
$$
Otherwise $f(z,s,u)$ would not depend on $z$ for any $u$. By anonymity, changing any one ballot outside $s$ would then preserve the outcome, and $s$ would be decided.

Both $x$ and $y$ lie in $E(s)$, so neither equals $p$. Give the voter the preference with $p$ on top, $y$ strictly second and all other alternatives indifferent below $y$. We check that $y$ is a safe manipulation.

* Winner monotonicity gives $f(y,s,u)=y$. The outcome at $u$ improves strictly from $x$ to $y$.
* For any list $u'$ of $m-1$ ballots, the truthful outcome $f(p,s,u')$ is not $p$. If it is $y$, winner monotonicity gives $f(y,s,u')=y$. Otherwise it is in the bottom class, and every outcome is at least as good.

This proves the equivalence. The formula for the degree follows from its definition. ∎

## Proof of the corollary

The integers less than $n/2$ are those at most $\lceil n/2\rceil-1$. By the theorem, the stated condition is equivalent to $d_{\mathrm{RAT}}(f)\ge\lceil n/2\rceil$. The opposite inequality is [Theorem 1 of the source](https://arxiv.org/pdf/2611.18282v1#page=8), which completes the proof. ∎

For completeness, here is a proof of that upper bound in the present terms. Suppose no list of at most $\lceil n/2\rceil$ ballots is partial. Then such a list is open as soon as two alternatives can still win.

**Even case, $n=2h$.** If all lists of $h$ ballots are open, then (1) applied to $p^h$ and to $q^h$ gives $f(p^h,q^h)=q$ and $f(p^h,q^h)=p$ for distinct $p,q$. This is impossible. Otherwise some list $s$ of $h$ ballots is decided with outcome $x$, so $x\in E(t)$ for every list $t$ of $h$ ballots. Take distinct $z,w\ne x$. By unanimity $z\in E(z^h)$ and $w\in E(w^h)$, so both lists are open. Again $f(z^h,w^h)$ must equal both $w$ and $z$.

**Odd case, $n=2h+1$.** Here $h\ge1$, and lists of $h$ or $h+1$ ballots are open or decided.

Suppose some list of $h$ ballots is decided with outcome $x$. Then $x\in E(t)$ for every list $t$ of $h+1$ ballots. Take distinct $z,w\ne x$. By unanimity $z^{h+1}$ is open, so $f(z^{h+1},w^h)=w$. The list $t=(w^h,z)$ therefore has both $x$ and $w$ in $E(t)$, and it is open. By (1), $f(w^h,z,z^h)=z$. This contradicts the previous equality.

Suppose instead that every list of $h$ ballots is open. Take distinct $w,q,z$ and let $t=(w^h,z)$. Since $w^h$ is open, $f(w^h,z^{h+1})=z$ and $z\in E(t)$. Since $(z,w^{h-1})$ is open, $f(z,w^{h-1},w^{h+1})=w$ and $w\in E(t)$. Thus $t$ is open and $f(w^h,z,q^h)=q$. Exchanging $w$ and $q$ gives $f(q^h,z,w^h)=w$ for the same multiset of ballots, a contradiction. ∎

## The source's examples

If every strict majority gets its choice, then for $k<n/2$ the remaining $n-k$ voters can elect any alternative. Every list of fewer than $n/2$ ballots is open, which recovers the source's Theorem 4.

[Example 2 of the source](https://arxiv.org/pdf/2611.18282v1#page=10) has three voters. Alternative $b$ wins if anyone reports it, $a$ wins with at least two ballots if nobody reports $b$, and $c$ wins otherwise. The list $(b)$ is decided. The lists $(a)$ and $(c)$ are open, as is the empty list. The rule attains the bound even though one ballot for $b$ overrides a majority for $a$.

The unanimity rule with status quo $z$ in the source's Example 1 elects $z$ unless all voters agree. For $q\ne z$ the list $(q)$ has $E(q)=\{q,z\}$ and is partial. The empty list is open, so the degree is one, as computed there.

## Scope

The theorem and corollary are for the source's full preference domain, which consists of all weak orders with a unique top. The proof for partial lists uses this domain, since it places all alternatives other than the voter's first two choices in one indifference class. The theorem does not need unanimity.

The [optional checker](verify.py) compares the definition of a safe manipulation with the theorem on every anonymous winner-monotone rule for two, three or four voters with three alternatives, and for two voters with four. The proof does not depend on it.
