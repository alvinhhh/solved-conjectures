# Least eventual periods for interval connected subtraction

[Main result](README.md) · [Proof](#proof) · [Lean theorem](../../lean/IntervalPeriods.lean) · [Finite checks](verify-interval.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

Fix $N\ge1$ and write $p=N+1$. Let $B$ be any finite nonempty connected simple undirected graph, let $r$ be any vertex of $B$, and let $B[k]$ add exactly $k$ new vertices in a path, joined by a single edge from $r$ to the first new vertex. In particular, $B[0]=B$. A move removes a nonempty connected induced set of between 1 and $N$ vertices and leaves a connected induced graph or the empty graph. In normal play the player with no legal move loses.

**Theorem.** The sequence $w(k)=G_{I_N}(B[k])$, for $k\ge0$, has least eventual period exactly $p$. If $n=|B|$, then

$$
w(k+p)=w(k)\qquad\text{for every } k\ge b(N,n),\qquad
b(N,n)=\begin{cases}
0,&n\le2,\\
N+(n-2)N(N+1),&n\ge3.
\end{cases}
$$

Minimality is against every positive eventual shift, each with its own possible starting index. Equality is of the full Grundy numbers. The formula for $b$ is a sufficient bound, uniform over all bases of order $n$ and all roots. It need not be the least starting index. No sharp uniform bound or classification of arbitrary finite deletion sets is asserted.

For a path on $s$ vertices, including $s=0$, the value is $s\bmod p$. Thus the rooted row has the same least period as the classical interval subtraction game. If any positive shift works from a particular index $a$, then $p$ already works from $a$. See [the proof](#5-periods-and-starting-indices) and `IntervalGame.attached_from`.

## Relation to the question

Dailly's [2018 thesis, §5.7 item 3, printed p. 141](https://daillya.github.io/Manuscrit.pdf#page=150) asks for eventual periodicity at an existing leaf of a subdivided star when global reduction is unavailable. Taking $B=S$ and $r=u$ gives precisely this row, for every such star and leaf. If the marked arm already has length $h\ge1$, a row indexed by total arm length $H$ gives $w(k)=H(h+k)$. Arm lengths count edges, equivalently vertices away from the center.

The [thesis conclusion, printed p. 163](https://daillya.github.io/Manuscrit.pdf#page=172) also asks how small a preperiod one can prove. The bound here is sufficient. The [global reduction theorem](../star-reduction/PROOF.md) determines when every arm may be reduced from the outset. The [counterexample for arbitrary move sets](PROOF.md) shows why the interval hypothesis matters.

## Earlier work and overlap

Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*, INTEGERS 19 (2019), G03, Theorem 1](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=6), already prove qualitative eventual periodicity for every finite deletion set at a fixed rooted graph. Their three types of long-path moves underlie the decomposition used here. Their Lemma 4 recalls the interval path formula. Here both the period and a starting index are explicit for every root. The interval argument below proves its own move equivalence and mex recurrence, without taking the earlier periodicity theorem as an assumption.

The public [Atlas Lean PR 32882](https://github.com/facebookresearch/atlas-lean/pull/32882), with [source at commit 2d334235a1ed7ad31548d496588654d6fdf65672](https://github.com/facebookresearch/atlas-lean/blob/2d334235a1ed7ad31548d496588654d6fdf65672/MathlibExt/GameTheory/ConnectedSubtractionTail.lean), formalizes that qualitative finite-set result. Its `ultimately_periodic` concludes the existence of an unspecified positive period and threshold.

**Literature check, 12 December 2026 UTC.** The primary thesis, journal article, public qualitative formalization, [Dailly's bibliography](https://daillya.github.io/publicationsen.html), and indexed English and French searches were checked against two earlier source reviews. No earlier matching general exact-period and bound theorem was located. Search coverage is incomplete. Related work on heap splitting, seeded heap subtraction, Arc-Kayles and star reconstruction uses different games or questions.

## Formal statement and reproduction

The public statement is `interval_result` in [IntervalPeriods.lean](../../lean/IntervalPeriods.lean). Its move-set hypothesis is the extensional equality $d\in D\leftrightarrow1\le d\le N$. The proof derives the recurrence and periodicity from the move rule. Its conclusion uses only definitions from [Periods.lean](../../lean/Periods.lean). `Periods.Connected` propagates every predicate closed under edges inside the selected set. For a symmetric graph this is ordinary induced connectivity, with the empty set allowed. `Periods.Move` requires a positive permitted deletion and connectivity of both induced sides. `Periods.grundy_mex` derives the game recursion from strictly decreasing cardinality.

`Periods.Attaches` requires exactly $k$ distinct fresh vertices, consecutive adjacency, disjointness from the base, and the specified single cross-edge. No relation between the chosen labels at different lengths is assumed. [IntervalGame.lean](../../lean/IntervalGame.lean) constructs the extension on $V\oplus\mathbb N$, so the assertion applies even when the original base uses a finite ambient type. Its `Embeds.value` transports every legal follower in both directions and hence the Grundy value. `canonical_least`, `simple_join` and `realization` supply a nonvacuous canonical family. The theorem `attached_value` transfers the result to every supplied attachment family.

With the [pinned dependencies](../../lean/README.md) installed, run these commands from the repository root.

```sh
(cd lean && lake env python3 -B check.py IntervalPeriods)
python3 -B results/attachment-periods/verify-interval.py
```

The three modules include the original game definitions and 25 audited declarations. The proof uses Lean 4.35.0 and only `propext`, `Classical.choice` and `Quot.sound`. The independent finite check enumerates connected labeled graphs through order four, every root and $1\le N\le4$. It compares the actual follower sets with the recurrence, including the boundary $k=N$. AI systems developed and formalized the argument and checked it independently.

## Proof

Fix $N\ge1$ and put $p=N+1$. All graphs below are finite, simple and undirected. A legal move deletes a nonempty connected induced set of at most $N$ vertices and leaves a connected induced graph or the empty graph. The value of a position is the mex, the least missing nonnegative integer, of its option values. The empty graph has value zero.

Let $B$ be connected, let $r\in B$, and let $B[k]$ be $B$ with new vertices $x_0,\ldots,x_{k-1}$ in order, with the sole cross-edge $rx_0$ when $k>0$. Write $n=|B|$ and $w(k)=G(B[k])$.

## 1. Paths and separation

A connected nonempty induced subset of a path is an interval because a missing interior vertex separates its two sides. If both the deleted and surviving subsets are connected, the nonempty survivor is again a path of order $s-d$, where $1\le d\le\min(s,N)$. Every such order is attained by trimming an end, including the empty survivor when $d=s$.

Induction on $s$ gives

$$G(P_s)=s\bmod p.$$

Indeed none of the option orders has the current residue, since $1\le d<p$. If $a<s\bmod p$, deleting $d=(s\bmod p)-a$ reaches residue $a$ and is legal. This verifies both mex conditions. The order-zero case has no options.

For $0\le i<j\le i+N$, trimming the last $j-i$ new vertices is a legal move from $B[j]$ to $B[i]$. Both sides are connected and the survivor contains $r$. Consequently

$$w(i)\ne w(j)\qquad(0<j-i\le N).\tag{1}$$

This holds at the beginning of the row as well as in the tail. In particular every positive eventual period is at least $p$. The formal lemmas are `path_value`, `trim_move` and `separated`.

## 2. All followers of a long attachment

Consider a partition of $B[k]$ into a deleted set and its survivor, with both induced sides connected. The only connection between the old graph and the new path is $rx_0$. The side not containing $r$, when nonempty, must lie entirely in the base or entirely in the new path. In the latter case it is a suffix since otherwise the root side would have a gap and would be disconnected. In the former case the root side contains the whole new path. Whenever a side contains old vertices and the new path, the old vertices on that side are connected within $B$ because an excursion into the pendant path can return to the old graph only at $r$.

For $k\ge N$, this gives precisely the following legal followers, up to relabeling.

1. $B[k-d]$ for $1\le d\le N$, by deleting a terminal segment of the new path.
2. $C[k]$ where $r\in C$ and $B\to C$ is a legal move on the base itself.
3. $P_{k-i}$ where $i\ge0$ and $n+i\le N$, by deleting the entire base and the first $i$ new vertices.

To justify exclusion of other cases, a deletion containing $r$ and the whole new path has size at least $k+1>N$. A whole-board deletion costs $n+k>N$. Thus when $r$ is deleted, the nonempty survivor is a suffix and every old vertex has been deleted. When $r$ survives, a deletion wholly in $B$ is legal exactly under the condition in item 2. A connected old survivor is not sufficient unless its deleted complement also satisfies the rule.

Conversely, all three listed moves are legal. In item 3 the deleted graph is connected because $B$ is connected and the prefix attaches at $r$. Moreover $i\le N-n\le N-1<k$, so the remaining suffix is nonempty. The case $i=0$ is included, notably when $n=N$. At $k=N$ item 1 includes deletion of the whole new path. The classification is not asserted for $k<N$. The argument applies to cyclic bases since it does not require a unique cut edge inside the base.

Let $w_C(k)=G(C[k])$ for each legal base follower retaining $r$, and put

$$
X(k)=\{w_C(k):r\in C,\ B\to C\text{ legal}\}
\ \cup\ \{(k-i)\bmod p:i\ge0,\ n+i\le N\}.
$$

The exact mex recurrence is therefore

$$w(k)=\operatorname{mex}\bigl(\{w(k-d):1\le d\le N\}\cup X(k)\bigr),\qquad k\ge N.\tag{2}$$

`root_piece` proves the cut description, `moves` proves both directions including the boundary cases, and `options` derives (2) from the graph's mex theorem. Relabeling is legitimate because `Embeds.move` matches every legal induced follower in both directions. Strict induction on the position's cardinality then proves `Embeds.value`.

## 3. A bound for a row with repeating external options

Suppose (1) holds and that for some $K\ge N$, recurrence (2) and

$$X(k+p)=X(k)\qquad(k\ge K)\tag{3}$$

hold. We prove

$$w(k+p)=w(k)\qquad(k\ge K+pN).\tag{4}$$

First, for $k\ge K$ the value $w(k)$ is absent from $X(k)$ and hence from $X(k+p)$. It is also absent from the lag values at $k+p$, whose indices are $k+1,\ldots,k+N$, by (1). Thus it is missing from the option values at $k+p$, and mex gives

$$w(k+p)\le w(k).\tag{5}$$

Call $k$ a drop if the inequality is strict. Suppose $k\ge K+N$ is a drop and let $y=w(k+p)<w(k)$. Mex at $k$ forces $y$ to be an option value there. It cannot belong to $X(k)$, since (3) would then make it an option at $k+p$, contradicting mex there. Therefore $w(i)=y$ for some $k-N\le i<k$. In particular $i\ge K$, so (5) gives $w(i+p)\le y$. Equality would contradict (1) for the indices $i+p$ and $k+p$. Hence

$$w(i+p)<w(k+p)=w(i),$$

and $i$ is another drop with a strictly smaller shifted value.

Starting with a drop at $k\ge K+pN$, repeat this predecessor step $p$ times. Each step moves back by at most $N$. Before the last step the current index is still at least $K+N$, and the final index is at least $K$. Thus the argument is valid for all $p$ steps and gives $p+1$ indices. Their shifted values strictly decrease as the indices move backward.

Two of these indices, say $a<b$, have the same residue modulo $p$. Iterating (5) from $a+p$ to $b+p$ gives $w(b+p)\le w(a+p)$, whereas the backward chain gives $w(a+p)<w(b+p)$. This contradiction proves (4). No bound on the magnitudes of the Grundy numbers enters the argument. `StableOptions.weak`, `previous`, `residues` and `periodic` formalize these steps.

## 4. Induction on the base

If $n\le2$, a nonempty connected simple graph is a singleton or an edge. At either possible root its extension is a path on $n+k$ vertices. Hence $w(k)=(n+k)\bmod p$ and the shift $p$ works from zero.

For $n\ge3$, induct on the base's order and take

$$K=N+(n-3)Np.$$

Every legal base follower $C$ retaining $r$ is nonempty, connected and has smaller order. If $|C|\le2$, its row repeats from zero. Otherwise its inductive bound is

$$N+(|C|-2)Np\le N+(n-3)Np=K.$$

The second part of $X(k)$ has a fixed index range and repeats modulo $p$. For $k\ge K\ge N$ no truncated subtraction occurs. Therefore (3) holds, and (4) proves repetition from

$$K+pN=N+(n-2)N(N+1).$$

Together with (1), this proves the exact least eventual period and the claimed sufficient starting index. `row_period` performs the base induction. The theorem `least_of_period` combines it with separation. `attached_period`, `attached_least` and the public `interval_result` transport it to every attachment family satisfying the graph definition.

There is no implicit assumption that a fixed finite label type can hold infinitely many new vertices. The canonical construction uses $V\oplus\mathbb N$ with old vertices on the left and a new ray on the right. Its graph is simple and realizes every length. Arbitrary supplied listings give induced embeddings of each finite board, so they need not be consistent between lengths. These facts are proved in `simple_join`, `realization`, `canonical_least` and `attached_value`.

## 5. Periods and starting indices

Suppose a positive shift $t$ works for every index at least $a$. Choose a sufficiently large multiple $qt$ so that both $k+qt$ and $k+p+qt$ lie in the proved $p$-tail. For any $k\ge a$, repeated $t$-equalities and then the tail equality give

$$w(k+p)=w(k+p+qt)=w(k+qt)=w(k).$$

Thus $p$ works from the same $a$, as formalized in `attached_from`. In particular allowing a larger pure period cannot conceal a failure of $p$ at the beginning. This argument does not make every row purely periodic.

One can also see directly that every positive eventual period is a multiple of $p$. Write $t=qp+s$ with $0\le s<p$. Far enough in both tails, the $t$-equality and repeated $p$-equalities imply $w(k+s)=w(k)$. If $s>0$ this contradicts (1). All positive multiples of $p$ are eventual periods. This divisibility observation is a written corollary.

For a fixed instance, let $b=b(N,n)$. Every failed $p$-comparison has index less than $b$. Its least possible starting index, even allowing any positive period, is therefore zero if there are no failures, and otherwise

$$1+\max\{k<b:w(k+p)\ne w(k)\}.$$

This gives a finite way to determine an instance's exact preperiod by computing values through $b+p-1$ when $b>0$. It does not show that $b$ is attained by any graph or is the best bound over graphs of a given order. No sharpness claim for the graph bound follows from the abstract numerical argument.

The specialization to a subdivided star rooted at an existing leaf uses that star as the entire fixed base. Extending its marked arm of existing length $h$ yields the row $H(h+k)$ in center-based arm coordinates. This keeps the starting index and the root in the original question unchanged. The result supplies exact eventual behavior and an effective bound alongside the separate global reduction question.
